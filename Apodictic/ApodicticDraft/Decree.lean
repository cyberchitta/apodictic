import Apodictic.PriceControl
import ApodicticDraft.ClearedPaired

/-!
# Decree — from the schedules to who goes without

Sprint 6, links C5–C7 of the price-control chain: the decree, the
realised state under it, and "created". Draft library: nothing here is
a claim about action, and no theorem takes one. Every premise that can
fail is a named condition in the statement that uses it.

Rothbard: "At the control price, the market is no longer cleared, and
the quantity demanded exceeds the quantity supplied by amount AB. In
this way, an artificially created shortage of the good has been
created" (*MES* p. 893). And of the floor: "a minimum price creates an
artificial unsold surplus, AB" (p. 894).

## The vocabulary

- `UnitMarket`: buyers and units on offer, each buyer wanting one unit,
  each unit sold once. The library's `Market` is the case where both
  are agents (`Market.toUnit`). Units need not be people: for labor
  they are hours (`ApodicticDraft.Wage`).
- `Outcome`: a realised state — which buyers traded, the unit each got,
  the price each paid.
- `GoesWithout`, `Unsold`: a buyer willing at a price who did not buy;
  a unit whose seller was willing at a price and did not sell.

## What is proved

- `goesWithout_of_ceiling` (C6): under an enforced ceiling below a
  clearing price, with someone between, some buyer willing at the
  ceiling goes without. Carries the sellers' voluntariness, not the
  buyers', and NOT "the short side trades in full" (GAP-10): that
  condition is needed for the size of the shortage, not for its
  existence.
- `unsold_of_floor` (the mirror): under an enforced, fully covering
  floor above a clearing price, some unit offered at the floor is
  unsold. Carries the buyers' voluntariness.
- `created_shortage`, `created_surplus` (C7, "created" read as "absent
  without the decree"): the same, and the same buyer (unit) did not go
  without (was not unsold) in the market without the decree, when that
  market cleared and its short side traded in full (GAP-6).
- `displaced_of_ceiling`, `displaced_of_floor`: the strong reading of
  "created" — someone who traded without the decree does not trade
  under it. Needs the between-trader on ONE side: a seller who
  withdraws under a ceiling, an employer who withdraws under a floor.
  The toy `Toy.vertical` has a vertical supply, an enforced ceiling, a
  buyer who goes without, and nobody displaced.
- `exists_stood_of_clears`: a clearing price and a condition weaker
  than homogeneous units (`HomogeneousAmongWilling`) give a realised
  state in which everyone willing trades. Homogeneity enters the chain
  here, as what makes GAP-6 attainable, and only in the weak form.

Logical background: `[DecidableEq]` on buyers and units, to tell who
traded from who did not; `[Inhabited]` on units for the existence
theorem, because a realised state assigns every buyer a partner unit.
-/

namespace ApodicticDraft
namespace Decree

open Apodictic

/-- A market in units at one time: buyers, each wanting one unit, and
units on offer, each sold at most once. Limit prices are data:
`topPrice buyer unit` is the most `buyer` would pay for `unit`,
`floorPrice unit` the least its seller would take. -/
structure UnitMarket (praxis : ActionFrame) (now : praxis.Time) (Buyer Unit Price : Type) where
  /-- The buyers, each wanting one unit. -/
  buyers : Finset Buyer
  /-- The units on offer. -/
  units : Finset Unit
  /-- The most a buyer would pay for a unit. Given as data. -/
  topPrice : Buyer → Unit → Price
  /-- The least the unit's seller would take for it. Given as data. -/
  floorPrice : Unit → Price

namespace UnitMarket

variable {praxis : ActionFrame} {now : praxis.Time} {Buyer Unit Price : Type}
  [Preorder Price] [DecidableRel (α := Price) (· ≤ ·)]
  (market : UnitMarket praxis now Buyer Unit Price)

/-- At `p`, the buyer would buy some unit on offer. As the library's
`Market.WillingToBuy`: the unit's seller need not be willing at `p`. -/
def WillingToBuy (p : Price) (buyer : Buyer) : Prop :=
  ∃ unit ∈ market.units, p ≤ market.topPrice buyer unit

/-- At `p`, the unit's seller would sell it. -/
def WillingToSell (p : Price) (unit : Unit) : Prop :=
  market.floorPrice unit ≤ p

instance (p : Price) : DecidablePred (market.WillingToBuy p) := fun buyer =>
  inferInstanceAs (Decidable (∃ unit ∈ market.units, p ≤ market.topPrice buyer unit))

instance (p : Price) : DecidablePred (market.WillingToSell p) := fun unit =>
  inferInstanceAs (Decidable (market.floorPrice unit ≤ p))

/-- Quantity demanded at `p`. -/
def demanded (p : Price) : ℕ :=
  (market.buyers.filter (market.WillingToBuy p)).card

/-- Quantity supplied at `p`. -/
def supplied (p : Price) : ℕ :=
  (market.units.filter (market.WillingToSell p)).card

/-- **Clears** — a condition on the situation: at `p`, the counts are
equal. As the library's `Market.Clears`. -/
def Clears (p : Price) : Prop :=
  market.demanded p = market.supplied p

/-- **A buyer between** — a condition on the situation: some buyer is
willing at `low` and not at `high`. -/
def BuyerBetween (low high : Price) : Prop :=
  ∃ buyer ∈ market.buyers, market.WillingToBuy low buyer ∧ ¬ market.WillingToBuy high buyer

/-- **A unit between** — a condition on the situation: some unit's
seller is willing at `high` and not at `low`. -/
def SellerBetween (low high : Price) : Prop :=
  ∃ unit ∈ market.units, market.WillingToSell high unit ∧ ¬ market.WillingToSell low unit

/-- **Someone between** — either side. As the library's
`Market.Between`. -/
def Between (low high : Price) : Prop :=
  market.BuyerBetween low high ∨ market.SellerBetween low high

/-- **Homogeneous among the willing** — a condition on the situation,
weaker than homogeneous units. Every buyer willing at `p` would pay `p`
for every unit whose seller is willing at `p`. -/
def HomogeneousAmongWilling (p : Price) : Prop :=
  ∀ buyer ∈ market.buyers, market.WillingToBuy p buyer →
    ∀ unit ∈ market.units, market.WillingToSell p unit → p ≤ market.topPrice buyer unit

/-- **Homogeneous units** — a condition on the situation. As the
library's `Market.Homogeneous`. -/
def Homogeneous : Prop :=
  ∀ buyer ∈ market.buyers, ∀ unit ∈ market.units, ∀ other ∈ market.units,
    market.topPrice buyer unit = market.topPrice buyer other

omit [DecidableRel (α := Price) (· ≤ ·)] in
theorem willingToBuy_of_le {p q : Price} (hpq : p ≤ q) {buyer : Buyer}
    (h : market.WillingToBuy q buyer) : market.WillingToBuy p buyer := by
  obtain ⟨unit, hunit, hq⟩ := h
  exact ⟨unit, hunit, le_trans hpq hq⟩

omit [DecidableRel (α := Price) (· ≤ ·)] in
theorem willingToSell_of_le {p q : Price} (hpq : p ≤ q) {unit : Unit}
    (h : market.WillingToSell p unit) : market.WillingToSell q unit :=
  le_trans h hpq

theorem demanded_antitone {p q : Price} (hpq : p ≤ q) :
    market.demanded q ≤ market.demanded p := by
  apply Finset.card_le_card
  intro buyer hbuyer
  rw [Finset.mem_filter] at hbuyer ⊢
  exact ⟨hbuyer.1, market.willingToBuy_of_le hpq hbuyer.2⟩

theorem supplied_monotone {p q : Price} (hpq : p ≤ q) :
    market.supplied p ≤ market.supplied q := by
  apply Finset.card_le_card
  intro unit hunit
  rw [Finset.mem_filter] at hunit ⊢
  exact ⟨hunit.1, market.willingToSell_of_le hpq hunit.2⟩

theorem demanded_lt {low high : Price} (hle : low ≤ high)
    (between : market.BuyerBetween low high) :
    market.demanded high < market.demanded low := by
  obtain ⟨buyer, hbuyer, hlow, hhigh⟩ := between
  apply Finset.card_lt_card
  constructor
  · intro other hother
    rw [Finset.mem_filter] at hother ⊢
    exact ⟨hother.1, market.willingToBuy_of_le hle hother.2⟩
  · intro hsub
    exact hhigh (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨hbuyer, hlow⟩))).2

theorem supplied_lt {low high : Price} (hle : low ≤ high)
    (between : market.SellerBetween low high) :
    market.supplied low < market.supplied high := by
  obtain ⟨unit, hunit, hhigh, hlow⟩ := between
  apply Finset.card_lt_card
  constructor
  · intro other hother
    rw [Finset.mem_filter] at hother ⊢
    exact ⟨hother.1, market.willingToSell_of_le hle hother.2⟩
  · intro hsub
    exact hlow (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨hunit, hhigh⟩))).2

/-- The static inequality, strict (as the library's
`Market.supplied_lt_demanded`). -/
theorem supplied_lt_demanded {p clearing : Price} (clears : market.Clears clearing)
    (below : p ≤ clearing) (between : market.Between p clearing) :
    market.supplied p < market.demanded p := by
  cases between with
  | inl hbuyer =>
    calc market.supplied p ≤ market.supplied clearing := market.supplied_monotone below
      _ = market.demanded clearing := clears.symm
      _ < market.demanded p := market.demanded_lt below hbuyer
  | inr hseller =>
    calc market.supplied p < market.supplied clearing := market.supplied_lt below hseller
      _ = market.demanded clearing := clears.symm
      _ ≤ market.demanded p := market.demanded_antitone below

/-- The mirror, strict (as the library's `Market.demanded_lt_supplied`). -/
theorem demanded_lt_supplied {p clearing : Price} (clears : market.Clears clearing)
    (above : clearing ≤ p) (between : market.Between clearing p) :
    market.demanded p < market.supplied p := by
  cases between with
  | inl hbuyer =>
    calc market.demanded p < market.demanded clearing := market.demanded_lt above hbuyer
      _ = market.supplied clearing := clears
      _ ≤ market.supplied p := market.supplied_monotone above
  | inr hseller =>
    calc market.demanded p ≤ market.demanded clearing := market.demanded_antitone above
      _ = market.supplied clearing := clears
      _ < market.supplied p := market.supplied_lt above hseller

omit [DecidableRel (α := Price) (· ≤ ·)] in
/-- Homogeneous units give homogeneity among the willing. -/
theorem homogeneousAmongWilling_of_homogeneous (homogeneous : market.Homogeneous)
    (p : Price) : market.HomogeneousAmongWilling p := by
  intro buyer hbuyer willing unit hunit _
  obtain ⟨some, someIn, pays⟩ := willing
  rw [homogeneous buyer hbuyer unit hunit some someIn]
  exact pays

end UnitMarket

/-- The library's market of agents, read as a market in units: each
seller's unit is the seller. -/
def _root_.Apodictic.Market.toUnit {praxis : ActionFrame} {now : praxis.Time} {Price : Type}
    (market : Market praxis now Price) :
    UnitMarket praxis now praxis.Agent praxis.Agent Price where
  buyers := market.buyers
  units := market.sellers
  topPrice := market.topPrice
  floorPrice := market.floorPrice

section Bridge

variable {praxis : ActionFrame} {now : praxis.Time} {Price : Type}
  [Preorder Price] [DecidableRel (α := Price) (· ≤ ·)]
  (market : Market praxis now Price)

/-- The library's clearing condition is this one, read in units. -/
theorem clears_toUnit {p : Price} (clears : market.Clears p) : market.toUnit.Clears p :=
  clears

omit [DecidableRel (α := Price) (· ≤ ·)] in
/-- The library's between condition is this one, read in units. -/
theorem between_toUnit {p q : Price} (between : market.Between p q) :
    market.toUnit.Between p q :=
  between

end Bridge

/-- A realised state of a market: which buyers traded, the unit each
got, and the price each paid. Each traded buyer is a buyer of the
market, each partner a unit on offer, and no unit goes to two buyers.

It does not say that any trade was voluntary, at one price, or within
any decree: those are conditions (`SellersVoluntary`,
`BuyersVoluntary`, `CeilingEnforced`, `FloorEnforced`). -/
structure Outcome {praxis : ActionFrame} {now : praxis.Time} {Buyer Unit Price : Type}
    (market : UnitMarket praxis now Buyer Unit Price) where
  /-- The buyers who bought. -/
  traded : Finset Buyer
  /-- The unit each buyer got. Read only on `traded`. -/
  partner : Buyer → Unit
  /-- The price each buyer paid. Read only on `traded`. -/
  price : Buyer → Price
  /-- Only buyers of the market trade. -/
  traded_buyers : ∀ buyer ∈ traded, buyer ∈ market.buyers
  /-- Only units on offer are sold. -/
  partner_units : ∀ buyer ∈ traded, partner buyer ∈ market.units
  /-- No unit is sold twice. -/
  partner_inj : Set.InjOn partner ↑traded

namespace Outcome

variable {praxis : ActionFrame} {now : praxis.Time} {Buyer Unit Price : Type}
  [Preorder Price] [DecidableRel (α := Price) (· ≤ ·)]
  {market : UnitMarket praxis now Buyer Unit Price}
  (out : Outcome market)

/-- The units sold: those some traded buyer got. (A filter rather than
an image: membership in `Finset.image` is classical in mathlib.) -/
def sold [DecidableEq Unit] : Finset Unit :=
  market.units.filter (fun unit => ∃ buyer ∈ out.traded, out.partner buyer = unit)

/-- At `p`, the buyer is willing and did not buy. -/
def GoesWithout (p : Price) (buyer : Buyer) : Prop :=
  buyer ∈ market.buyers ∧ market.WillingToBuy p buyer ∧ buyer ∉ out.traded

/-- At `p`, the unit's seller is willing and the unit was not sold. -/
def Unsold [DecidableEq Unit] (p : Price) (unit : Unit) : Prop :=
  unit ∈ market.units ∧ market.WillingToSell p unit ∧ unit ∉ out.sold

/-- **Sellers trade voluntarily** — a condition on the realised state.
No unit was sold below its seller's limit. -/
def SellersVoluntary : Prop :=
  ∀ buyer ∈ out.traded, market.floorPrice (out.partner buyer) ≤ out.price buyer

/-- **Buyers trade voluntarily** — a condition on the realised state.
No buyer paid above his limit for the unit he got. -/
def BuyersVoluntary : Prop :=
  ∀ buyer ∈ out.traded, out.price buyer ≤ market.topPrice buyer (out.partner buyer)

/-- **An enforced ceiling** — a condition on the realised state. No
trade took place above `c`. It does not say there was no trade above
`c` somewhere else (a black market outside this state). -/
def CeilingEnforced (c : Price) : Prop :=
  ∀ buyer ∈ out.traded, out.price buyer ≤ c

/-- **An enforced floor** — a condition on the realised state. No trade
with a buyer the decree covers took place below `w`. -/
def FloorEnforced (covered : Buyer → Prop) (w : Price) : Prop :=
  ∀ buyer ∈ out.traded, covered buyer → w ≤ out.price buyer

/-- **The short side trades in full** — a condition on the realised
state. If at `p` no more is demanded than supplied, every buyer
willing at `p` bought; if no more is supplied than demanded, every unit
whose seller is willing at `p` was sold.

It does not say that the trades took place at `p`, or that the two
sides could be matched: in a market of unlike units the condition can
be unattainable (`ClearedPaired.Toy.oneGoodUnit`). -/
def ShortSideTrades [DecidableEq Unit] (p : Price) : Prop :=
  (market.demanded p ≤ market.supplied p →
      ∀ buyer ∈ market.buyers, market.WillingToBuy p buyer → buyer ∈ out.traded) ∧
  (market.supplied p ≤ market.demanded p →
      ∀ unit ∈ market.units, market.WillingToSell p unit → unit ∈ out.sold)

end Outcome

/-- **The decree covers every buyer** — a condition on the situation.
No buyer of the market is outside the decree's reach (PC-14 (a): no
uncovered sector). -/
def Covers {praxis : ActionFrame} {now : praxis.Time} {Buyer Unit Price : Type}
    (market : UnitMarket praxis now Buyer Unit Price) (covered : Buyer → Prop) : Prop :=
  ∀ buyer ∈ market.buyers, covered buyer

/-- **The decree moves nobody's limits** — a condition on the
situation (GAP-4). The market under the decree has the same buyers,
units and limit prices as the market without it. -/
def Unmoved {praxis : ActionFrame} {now : praxis.Time} {Buyer Unit Price : Type}
    (free decreed : UnitMarket praxis now Buyer Unit Price) : Prop :=
  free = decreed

section Counting

/-- Of two finite sets, the larger has an element the smaller lacks.
Constructive: membership is decidable. -/
theorem exists_mem_not_mem_of_card_lt {α : Type} [DecidableEq α] {s t : Finset α}
    (h : t.card < s.card) : ∃ x ∈ s, x ∉ t :=
  if hex : ∃ x ∈ s, x ∉ t then hex
  else by
    have sub : s ⊆ t := by
      intro x hx
      exact if hxt : x ∈ t then hxt else absurd ⟨x, hx, hxt⟩ hex
    exact absurd (Finset.card_le_card sub) (Nat.not_le.mpr h)

/-- A one-to-one correspondence between two finite sets makes them the
same size. As `ClearedPaired.card_eq_of_bijOn`, between two types. -/
theorem card_eq_of_bijOn {α β : Type} {s : Finset α} {t : Finset β} {f : α → β}
    (bij : Set.BijOn f ↑s ↑t) : s.card = t.card := by
  rcases s with ⟨sMulti, sNodup⟩
  rcases t with ⟨tMulti, tNodup⟩
  induction sMulti using Quot.ind with
  | mk sList =>
  induction tMulti using Quot.ind with
  | mk tList =>
  have sNodup' : sList.Nodup := sNodup
  have tNodup' : tList.Nodup := tNodup
  have imageNodup : (sList.map f).Nodup :=
    List.Nodup.map_on (fun x hx y hy h => bij.injOn hx hy h) sNodup'
  have sameMembers : ∀ y, y ∈ sList.map f ↔ y ∈ tList := by
    intro y
    constructor
    · intro hy
      obtain ⟨x, hx, fx⟩ := List.mem_map.mp hy
      rw [← fx]
      exact bij.mapsTo hx
    · intro hy
      obtain ⟨x, hx, fx⟩ := bij.surjOn hy
      exact List.mem_map.mpr ⟨x, hx, fx⟩
  have perm : (sList.map f).Perm tList :=
    (List.perm_ext_iff_of_nodup imageNodup tNodup').mpr sameMembers
  have lengths : (sList.map f).length = tList.length := perm.length_eq
  rw [List.length_map] at lengths
  exact lengths

variable {praxis : ActionFrame} {now : praxis.Time} {Buyer Unit Price : Type}
  [Preorder Price] [DecidableRel (α := Price) (· ≤ ·)]
  {market : UnitMarket praxis now Buyer Unit Price}

omit [Preorder Price] [DecidableRel (α := Price) (· ≤ ·)] in
/-- As many units were sold as buyers bought. -/
theorem Outcome.card_sold [DecidableEq Unit] (out : Outcome market) :
    out.sold.card = out.traded.card := by
  have bij : Set.BijOn out.partner ↑out.traded ↑out.sold := by
    refine ⟨?_, out.partner_inj, ?_⟩
    · intro buyer hbuyer
      exact Finset.mem_filter.mpr ⟨out.partner_units buyer hbuyer, buyer, hbuyer, rfl⟩
    · intro unit hunit
      obtain ⟨buyer, hbuyer, hpartner⟩ := (Finset.mem_filter.mp hunit).2
      exact ⟨buyer, hbuyer, hpartner⟩
  exact (card_eq_of_bijOn bij).symm

/-- Under an enforced ceiling, with sellers trading voluntarily, no more
units are sold than are supplied at the ceiling. -/
theorem Outcome.card_traded_le_supplied [DecidableEq Unit] (out : Outcome market) {c : Price}
    (enforced : out.CeilingEnforced c) (voluntary : out.SellersVoluntary) :
    out.traded.card ≤ market.supplied c := by
  rw [← out.card_sold]
  apply Finset.card_le_card
  intro unit hunit
  obtain ⟨buyer, hbuyer, hpartner⟩ := (Finset.mem_filter.mp hunit).2
  rw [← hpartner]
  exact Finset.mem_filter.mpr ⟨out.partner_units buyer hbuyer,
    le_trans (voluntary buyer hbuyer) (enforced buyer hbuyer)⟩

/-- Under an enforced floor covering every buyer, with buyers trading
voluntarily, no more buyers buy than demand at the floor. -/
theorem Outcome.card_traded_le_demanded (out : Outcome market) {covered : Buyer → Prop}
    {w : Price} (covers : Covers market covered) (enforced : out.FloorEnforced covered w)
    (voluntary : out.BuyersVoluntary) :
    out.traded.card ≤ market.demanded w := by
  apply Finset.card_le_card
  intro buyer hbuyer
  have isBuyer := out.traded_buyers buyer hbuyer
  exact Finset.mem_filter.mpr ⟨isBuyer, out.partner buyer, out.partner_units buyer hbuyer,
    le_trans (enforced buyer hbuyer (covers buyer isBuyer)) (voluntary buyer hbuyer)⟩

/-- In a cleared market whose short side trades in full, every buyer
willing at the clearing price bought. -/
theorem Outcome.demanded_le_card_traded [DecidableEq Unit] (out : Outcome market)
    {p : Price} (clears : market.Clears p) (stood : out.ShortSideTrades p) :
    market.demanded p ≤ out.traded.card := by
  apply Finset.card_le_card
  intro buyer hbuyer
  obtain ⟨isBuyer, willing⟩ := Finset.mem_filter.mp hbuyer
  exact stood.1 (le_of_eq clears) buyer isBuyer willing

/-- In a cleared market whose short side trades in full, every unit
offered at the clearing price was sold. -/
theorem Outcome.supplied_le_card_sold [DecidableEq Unit] (out : Outcome market)
    {p : Price} (clears : market.Clears p) (stood : out.ShortSideTrades p) :
    market.supplied p ≤ out.sold.card := by
  apply Finset.card_le_card
  intro unit hunit
  obtain ⟨isUnit, willing⟩ := Finset.mem_filter.mp hunit
  exact stood.2 (le_of_eq clears.symm) unit isUnit willing

end Counting

section Theorems

variable {praxis : ActionFrame} {now : praxis.Time} {Buyer Unit Price : Type}
  [Preorder Price] [DecidableRel (α := Price) (· ≤ ·)]

/-- **C6, the realised shortage.** Under an enforced ceiling at or
below a clearing price, with sellers trading voluntarily and someone
between the two prices, some buyer willing at the ceiling goes
without. -/
theorem goesWithout_of_ceiling [DecidableEq Buyer] [DecidableEq Unit]
    {market : UnitMarket praxis now Buyer Unit Price} (out : Outcome market)
    {c clearing : Price} (clears : market.Clears clearing) (below : c ≤ clearing)
    (between : market.Between c clearing) (enforced : out.CeilingEnforced c)
    (voluntary : out.SellersVoluntary) :
    ∃ buyer, out.GoesWithout c buyer := by
  have fewer : out.traded.card < (market.buyers.filter (market.WillingToBuy c)).card :=
    lt_of_le_of_lt (out.card_traded_le_supplied enforced voluntary)
      (market.supplied_lt_demanded clears below between)
  obtain ⟨buyer, hbuyer, notTraded⟩ := exists_mem_not_mem_of_card_lt fewer
  obtain ⟨isBuyer, willing⟩ := Finset.mem_filter.mp hbuyer
  exact ⟨buyer, isBuyer, willing, notTraded⟩

/-- **C6, the mirror: the realised surplus.** Under an enforced floor at
or above a clearing price, covering every buyer, with buyers trading
voluntarily and someone between the two prices, some unit offered at
the floor is unsold. -/
theorem unsold_of_floor [DecidableEq Unit]
    {market : UnitMarket praxis now Buyer Unit Price} (out : Outcome market)
    {w clearing : Price} {covered : Buyer → Prop} (clears : market.Clears clearing)
    (above : clearing ≤ w) (between : market.Between clearing w)
    (covers : Covers market covered) (enforced : out.FloorEnforced covered w)
    (voluntary : out.BuyersVoluntary) :
    ∃ unit, out.Unsold w unit := by
  have fewer : out.sold.card < (market.units.filter (market.WillingToSell w)).card := by
    rw [out.card_sold]
    exact lt_of_le_of_lt (out.card_traded_le_demanded covers enforced voluntary)
      (market.demanded_lt_supplied clears above between)
  obtain ⟨unit, hunit, notSold⟩ := exists_mem_not_mem_of_card_lt fewer
  obtain ⟨isUnit, willing⟩ := Finset.mem_filter.mp hunit
  exact ⟨unit, isUnit, willing, notSold⟩

/-- Without the decree, in a cleared market whose short side trades in
full, nobody willing at the clearing price goes without. -/
theorem not_goesWithout_of_stood [DecidableEq Unit]
    {market : UnitMarket praxis now Buyer Unit Price} (out : Outcome market)
    {p : Price} (clears : market.Clears p) (stood : out.ShortSideTrades p) (buyer : Buyer) :
    ¬ out.GoesWithout p buyer := by
  intro ⟨isBuyer, willing, notTraded⟩
  exact notTraded (stood.1 (le_of_eq clears) buyer isBuyer willing)

/-- Without the decree, in a cleared market whose short side trades in
full, no unit offered at the clearing price is unsold. -/
theorem not_unsold_of_stood [DecidableEq Unit]
    {market : UnitMarket praxis now Buyer Unit Price} (out : Outcome market)
    {p : Price} (clears : market.Clears p) (stood : out.ShortSideTrades p) (unit : Unit) :
    ¬ out.Unsold p unit := by
  intro ⟨isUnit, willing, notSold⟩
  exact notSold (stood.2 (le_of_eq clears.symm) unit isUnit willing)

/-- **C7, "created", read as "absent without the decree".** Under the
decree some buyer goes without at the ceiling who did not go without
at the clearing price in the market without the decree.

The buyer found may be one willing at the ceiling and not at the
clearing price: he did not buy without the decree either.
"Created" in this reading is a change in who counts as going
without, not in who buys (`displaced_of_ceiling` is the other). -/
theorem created_shortage [DecidableEq Buyer] [DecidableEq Unit]
    {free decreed : UnitMarket praxis now Buyer Unit Price}
    (freeOut : Outcome free) (decreedOut : Outcome decreed) {c clearing : Price}
    (unmoved : Unmoved free decreed) (clears : free.Clears clearing)
    (stood : freeOut.ShortSideTrades clearing) (below : c ≤ clearing)
    (between : free.Between c clearing) (enforced : decreedOut.CeilingEnforced c)
    (voluntary : decreedOut.SellersVoluntary) :
    ∃ buyer, decreedOut.GoesWithout c buyer ∧ ¬ freeOut.GoesWithout clearing buyer := by
  subst unmoved
  obtain ⟨buyer, without⟩ := goesWithout_of_ceiling decreedOut clears below between enforced voluntary
  exact ⟨buyer, without, not_goesWithout_of_stood freeOut clears stood buyer⟩

/-- **C7 for the floor, "created".** Under the decree some unit offered
at the floor is unsold that was not unsold at the clearing price in the
market without the decree. -/
theorem created_surplus [DecidableEq Unit]
    {free decreed : UnitMarket praxis now Buyer Unit Price}
    (freeOut : Outcome free) (decreedOut : Outcome decreed) {w clearing : Price}
    {covered : Buyer → Prop} (unmoved : Unmoved free decreed) (clears : free.Clears clearing)
    (stood : freeOut.ShortSideTrades clearing) (above : clearing ≤ w)
    (between : free.Between clearing w) (covers : Covers decreed covered)
    (enforced : decreedOut.FloorEnforced covered w) (voluntary : decreedOut.BuyersVoluntary) :
    ∃ unit, decreedOut.Unsold w unit ∧ ¬ freeOut.Unsold clearing unit := by
  subst unmoved
  obtain ⟨unit, unsold⟩ := unsold_of_floor decreedOut clears above between covers enforced voluntary
  exact ⟨unit, unsold, not_unsold_of_stood freeOut clears stood unit⟩

/-- **"Created", the strong reading: someone is displaced.** Under an
enforced ceiling, if some seller willing at the clearing price is not
willing at the ceiling, some buyer who bought without the decree does
not buy under it. -/
theorem displaced_of_ceiling [DecidableEq Buyer] [DecidableEq Unit]
    {free decreed : UnitMarket praxis now Buyer Unit Price}
    (freeOut : Outcome free) (decreedOut : Outcome decreed) {c clearing : Price}
    (unmoved : Unmoved free decreed) (clears : free.Clears clearing)
    (stood : freeOut.ShortSideTrades clearing) (below : c ≤ clearing)
    (withdraws : free.SellerBetween c clearing) (enforced : decreedOut.CeilingEnforced c)
    (voluntary : decreedOut.SellersVoluntary) :
    ∃ buyer ∈ freeOut.traded, buyer ∉ decreedOut.traded := by
  subst unmoved
  apply exists_mem_not_mem_of_card_lt
  calc decreedOut.traded.card ≤ free.supplied c :=
        decreedOut.card_traded_le_supplied enforced voluntary
    _ < free.supplied clearing := free.supplied_lt below withdraws
    _ = free.demanded clearing := clears.symm
    _ ≤ freeOut.traded.card := freeOut.demanded_le_card_traded clears stood

/-- **The floor, strong reading: someone is displaced.** Under an
enforced floor covering every buyer, if some buyer willing at the
clearing price is not willing at the floor, some unit sold without the
decree is not sold under it. -/
theorem displaced_of_floor [DecidableEq Unit]
    {free decreed : UnitMarket praxis now Buyer Unit Price}
    (freeOut : Outcome free) (decreedOut : Outcome decreed) {w clearing : Price}
    {covered : Buyer → Prop} (unmoved : Unmoved free decreed) (clears : free.Clears clearing)
    (stood : freeOut.ShortSideTrades clearing) (above : clearing ≤ w)
    (withdraws : free.BuyerBetween clearing w) (covers : Covers decreed covered)
    (enforced : decreedOut.FloorEnforced covered w) (voluntary : decreedOut.BuyersVoluntary) :
    ∃ unit ∈ freeOut.sold, unit ∉ decreedOut.sold := by
  subst unmoved
  apply exists_mem_not_mem_of_card_lt
  calc decreedOut.sold.card = decreedOut.traded.card := decreedOut.card_sold
    _ ≤ free.demanded w := decreedOut.card_traded_le_demanded covers enforced voluntary
    _ < free.demanded clearing := free.demanded_lt above withdraws
    _ = free.supplied clearing := clears
    _ ≤ freeOut.sold.card := freeOut.supplied_le_card_sold clears stood

end Theorems

section Stood

/-- Two duplicate-free lists of equal length, of two types, can be put
in one-to-one correspondence. As
`ClearedPaired.list_exists_bij_of_length_eq`, between two types; the
function needs a default value off the list. -/
theorem list_exists_bij {α β : Type} [DecidableEq α] [Inhabited β] (l : List α) :
    ∀ m : List β, l.Nodup → m.Nodup → l.length = m.length →
      ∃ f : α → β, (∀ x ∈ l, f x ∈ m) ∧
        (∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) ∧ (∀ y ∈ m, ∃ x ∈ l, f x = y) := by
  induction l with
  | nil =>
    intro m _ _ hlen
    cases m with
    | nil =>
      refine ⟨fun _ => default, ?_, ?_, ?_⟩
      · intro x hx
        exact absurd hx List.not_mem_nil
      · intro x hx
        exact absurd hx List.not_mem_nil
      · intro y hy
        exact absurd hy List.not_mem_nil
    | cons b _ => exact absurd hlen (Nat.succ_ne_zero _).symm
  | cons a rest ih =>
    intro m hl hm hlen
    cases m with
    | nil => exact absurd hlen (Nat.succ_ne_zero _)
    | cons b others =>
      have hl' := List.nodup_cons.mp hl
      have hm' := List.nodup_cons.mp hm
      have hlen' : rest.length = others.length := Nat.succ.inj hlen
      obtain ⟨g, gMaps, gInj, gSurj⟩ := ih others hl'.2 hm'.2 hlen'
      have inRest : ∀ x ∈ a :: rest, x ≠ a → x ∈ rest := by
        intro x hx xa
        rcases List.mem_cons.mp hx with h | h
        · exact absurd h xa
        · exact h
      refine ⟨fun x => if x = a then b else g x, ?_, ?_, ?_⟩
      · intro x hx
        by_cases xa : x = a
        · show (if x = a then b else g x) ∈ b :: others
          rw [if_pos xa]
          exact List.mem_cons_self
        · show (if x = a then b else g x) ∈ b :: others
          rw [if_neg xa]
          exact List.mem_cons_of_mem b (gMaps x (inRest x hx xa))
      · intro x hx y hy hxy
        have hxy' : (if x = a then b else g x) = (if y = a then b else g y) := hxy
        by_cases xa : x = a
        · by_cases ya : y = a
          · rw [xa, ya]
          · rw [if_pos xa, if_neg ya] at hxy'
            have inOthers : g y ∈ others := gMaps y (inRest y hy ya)
            rw [← hxy'] at inOthers
            exact absurd inOthers hm'.1
        · by_cases ya : y = a
          · rw [if_neg xa, if_pos ya] at hxy'
            have inOthers : g x ∈ others := gMaps x (inRest x hx xa)
            rw [hxy'] at inOthers
            exact absurd inOthers hm'.1
          · rw [if_neg xa, if_neg ya] at hxy'
            exact gInj x (inRest x hx xa) y (inRest y hy ya) hxy'
      · intro y hy
        rcases List.mem_cons.mp hy with yb | yOthers
        · refine ⟨a, List.mem_cons_self, ?_⟩
          show (if a = a then b else g a) = y
          rw [if_pos rfl, yb]
        · obtain ⟨x, xRest, gx⟩ := gSurj y yOthers
          have xa : x ≠ a := fun h => hl'.1 (h ▸ xRest)
          refine ⟨x, List.mem_cons_of_mem a xRest, ?_⟩
          show (if x = a then b else g x) = y
          rw [if_neg xa]
          exact gx

/-- Two finite sets of equal size, of two types, can be put in
one-to-one correspondence. -/
theorem exists_bijOn_of_card_eq {α β : Type} [DecidableEq α] [Inhabited β]
    {s : Finset α} {t : Finset β} (hcard : s.card = t.card) :
    ∃ f : α → β, Set.BijOn f ↑s ↑t := by
  rcases s with ⟨sMulti, sNodup⟩
  rcases t with ⟨tMulti, tNodup⟩
  induction sMulti using Quot.ind with
  | mk sList =>
  induction tMulti using Quot.ind with
  | mk tList =>
  obtain ⟨f, maps, inj, surj⟩ := list_exists_bij sList tList sNodup tNodup hcard
  exact ⟨f, fun x hx => maps x hx, fun x hx y hy h => inj x hx y hy h,
    fun y hy => surj y hy⟩

variable {praxis : ActionFrame} {now : praxis.Time} {Buyer Unit Price : Type}
  [Preorder Price] [DecidableRel (α := Price) (· ≤ ·)]

/-- **Where homogeneity enters.** At a clearing price, if every buyer
willing at it would pay it for every unit offered at it, there is a
realised state at that price, voluntary on both sides, in which the
short side trades in full: everyone willing trades. Homogeneous units
give the condition (`homogeneousAmongWilling_of_homogeneous`); it is
weaker. -/
theorem exists_stood_of_clears [DecidableEq Buyer] [DecidableEq Unit] [Inhabited Unit]
    (market : UnitMarket praxis now Buyer Unit Price) {p : Price}
    (clears : market.Clears p) (alike : market.HomogeneousAmongWilling p) :
    ∃ out : Outcome market, out.ShortSideTrades p ∧ out.BuyersVoluntary ∧
      out.SellersVoluntary ∧ ∀ buyer ∈ out.traded, out.price buyer = p := by
  obtain ⟨partner, bij⟩ := exists_bijOn_of_card_eq clears
  let out : Outcome market :=
    { traded := market.buyers.filter (market.WillingToBuy p)
      partner := partner
      price := fun _ => p
      traded_buyers := fun buyer hbuyer => (Finset.mem_filter.mp hbuyer).1
      partner_units := fun buyer hbuyer =>
        (Finset.mem_filter.mp (bij.mapsTo (Finset.mem_coe.mpr hbuyer))).1
      partner_inj := bij.injOn }
  refine ⟨out, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro _ buyer isBuyer willing
    exact Finset.mem_filter.mpr ⟨isBuyer, willing⟩
  · intro _ unit isUnit willing
    obtain ⟨buyer, hbuyer, hpartner⟩ :=
      bij.surjOn (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨isUnit, willing⟩))
    exact Finset.mem_filter.mpr ⟨isUnit, buyer, hbuyer, hpartner⟩
  · intro buyer hbuyer
    obtain ⟨isBuyer, willing⟩ := Finset.mem_filter.mp hbuyer
    obtain ⟨isUnit, sells⟩ :=
      Finset.mem_filter.mp (bij.mapsTo (Finset.mem_coe.mpr hbuyer))
    exact alike buyer isBuyer willing (partner buyer) isUnit sells
  · intro buyer hbuyer
    exact (Finset.mem_filter.mp (bij.mapsTo (Finset.mem_coe.mpr hbuyer))).2
  · intro _ _
    rfl

end Stood

/-- A realised state is one-to-one if a finite check says so. For the
toys. -/
theorem injOn_of_check {α β : Type} {s : Finset α} {f : α → β}
    (h : ∀ x ∈ s, ∀ y ∈ s, f x = f y → x = y) : Set.InjOn f ↑s :=
  fun x hx y hy hxy => h x hx y hy hxy

namespace Toy

open Model.PriceControl Trader

/-- A vertical supply: one unit, its seller taking 1. Buyer A would pay
10, buyer B 5. The market clears at 10. -/
def vertical : UnitMarket frame () Trader Trader ℕ where
  buyers := {buyerA, buyerB}
  units := {sellerA}
  topPrice buyer _ := match buyer with
    | buyerA => 10
    | _ => 5
  floorPrice _ := 1

/-- Without the decree: A buys the unit at 10. -/
def verticalFree : Outcome vertical where
  traded := {buyerA}
  partner _ := sellerA
  price _ := 10
  traded_buyers := by decide
  partner_units := by decide
  partner_inj := injOn_of_check (by decide)

/-- Under a ceiling of 5: A still buys the unit, at 5. -/
def verticalCapped : Outcome vertical where
  traded := {buyerA}
  partner _ := sellerA
  price _ := 5
  traded_buyers := by decide
  partner_units := by decide
  partner_inj := injOn_of_check (by decide)

/-- Every condition of `created_shortage` holds of the vertical toy. -/
theorem vertical_conditions :
    vertical.Clears 10 ∧ verticalFree.ShortSideTrades 10 ∧ vertical.Between 5 10 ∧
      verticalCapped.CeilingEnforced 5 ∧ verticalCapped.SellersVoluntary := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold UnitMarket.Clears; decide
  · unfold Outcome.ShortSideTrades; decide
  · exact Or.inl ⟨buyerB, by decide, by decide, by decide⟩
  · unfold Outcome.CeilingEnforced; decide
  · unfold Outcome.SellersVoluntary; decide

/-- B goes without at the ceiling: the shortage is there. -/
theorem vertical_goesWithout : verticalCapped.GoesWithout 5 buyerB := by
  unfold Outcome.GoesWithout; decide

/-- Nobody who bought without the decree goes without under it. And no
seller withdraws: the strong reading's extra condition is what fails. -/
theorem vertical_nobody_displaced :
    ¬ ∃ buyer ∈ verticalFree.traded, buyer ∉ verticalCapped.traded := by decide

theorem vertical_no_withdrawal : ¬ vertical.SellerBetween 5 10 := by
  unfold UnitMarket.SellerBetween; decide

/-- A seller who withdraws: units taking 1 and 8, both buyers paying up
to 10. The market clears at 10. -/
def withdrawal : UnitMarket frame () Trader Trader ℕ where
  buyers := {buyerA, buyerB}
  units := {sellerA, sellerB}
  topPrice _ _ := 10
  floorPrice unit := match unit with
    | sellerA => 1
    | _ => 8

/-- Without the decree: A buys seller A's unit, B seller B's, at 10. -/
def withdrawalFree : Outcome withdrawal where
  traded := {buyerA, buyerB}
  partner buyer := match buyer with
    | buyerA => sellerA
    | _ => sellerB
  price _ := 10
  traded_buyers := by decide
  partner_units := by decide
  partner_inj := injOn_of_check (by decide)

/-- Under a ceiling of 5: only seller A sells, to A. -/
def withdrawalCapped : Outcome withdrawal where
  traded := {buyerA}
  partner _ := sellerA
  price _ := 5
  traded_buyers := by decide
  partner_units := by decide
  partner_inj := injOn_of_check (by decide)

/-- Every condition of `displaced_of_ceiling` holds of the withdrawal
toy, and B is displaced. -/
theorem withdrawal_conditions :
    withdrawal.Clears 10 ∧ withdrawalFree.ShortSideTrades 10 ∧
      withdrawal.SellerBetween 5 10 ∧ withdrawalCapped.CeilingEnforced 5 ∧
      withdrawalCapped.SellersVoluntary ∧
      buyerB ∈ withdrawalFree.traded ∧ buyerB ∉ withdrawalCapped.traded := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold UnitMarket.Clears; decide
  · unfold Outcome.ShortSideTrades; decide
  · exact ⟨sellerB, by decide, by decide, by decide⟩
  · unfold Outcome.CeilingEnforced; decide
  · unfold Outcome.SellersVoluntary; decide
  · decide
  · decide

end Toy

#print axioms card_eq_of_bijOn
#print axioms exists_mem_not_mem_of_card_lt
#print axioms Outcome.card_sold
#print axioms goesWithout_of_ceiling
#print axioms unsold_of_floor
#print axioms created_shortage
#print axioms created_surplus
#print axioms displaced_of_ceiling
#print axioms displaced_of_floor
#print axioms exists_stood_of_clears
#print axioms Toy.vertical_conditions
#print axioms Toy.vertical_nobody_displaced
#print axioms Toy.withdrawal_conditions

end Decree
end ApodicticDraft

#lint only unusedArguments
