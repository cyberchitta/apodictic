import Apodictic.Consistency

/-!
# Cleared, read as "all who are willing can exchange"

Rothbard describes the cleared market three ways (*MES* pp. 116–117)
and never shows them equivalent. The library encodes one: equal counts
of the willing (`Market.Clears`). This module encodes another, "all
those buyers and sellers who are willing to make exchanges can do so"
(p. 117), as `AllCanExchange`, and compares the two.

## What is proved

- `clears_of_allCanExchange`: if all the willing can be paired off, the
  counts are equal. No homogeneity.
- `allCanExchange_of_clears`: equal counts and `Homogeneous` units give
  a pairing of all the willing.
- `Toy.oneGoodUnit`: two buyers who would each pay only for seller A's
  unit, both sellers willing. The counts are equal at 5, and no pairing
  serves both buyers. So without homogeneity, equal counts do not give
  the pairing.

Building the pairing needs equality of traders to be decidable
(`[DecidableEq praxis.Agent]`): logical background, to tell one trader
from another when a partner is assigned. Counting the paired does not
need it. Nothing here is a claim about action.
-/

namespace ApodicticDraft
namespace ClearedPaired

open Apodictic

variable {praxis : ActionFrame} {now : praxis.Time} {Price : Type}
  [Preorder Price] [DecidableRel (α := Price) (· ≤ ·)]

/-- **All who are willing can exchange** — a reading of the cleared
market, a condition on the situation. At `p`, there is a pairing of the
buyers willing at `p` with the sellers willing at `p`: each willing
buyer gets one willing seller (`partner`), no two buyers get the same
seller, every willing seller gets a buyer, and each buyer would pay `p`
for the unit of the seller paired with him.

Rothbard: "all those buyers and sellers who are willing to make
exchanges can do so" (*MES* p. 117).

It says: everyone willing at `p`, on both sides, trades, one unit per
seller and one purchase per buyer, at the uniform price `p`, with every
buyer paying no more than his limit for the very unit he gets.

It does not say: that the pairing is unique, or that the traders find
it (no process of matching is modelled); that each seller gets a buyer
he prefers; that no one unwilling at `p` would trade; that it is the
only price at which this holds. A buyer counts as willing by
`WillingToBuy`, which asks for SOME unit on offer he would pay `p` for,
not necessarily a unit of a willing seller. Nothing stops `partner`
pairing a trader with himself where an agent is both a buyer and a
seller. -/
def AllCanExchange (market : Market praxis now Price) (p : Price) : Prop :=
  ∃ partner : praxis.Agent → praxis.Agent,
    Set.BijOn partner
      ↑(market.buyers.filter (market.WillingToBuy p))
      ↑(market.sellers.filter (market.WillingToSell p)) ∧
    ∀ buyer ∈ market.buyers.filter (market.WillingToBuy p),
      p ≤ market.topPrice buyer (partner buyer)

/-- Two duplicate-free lists of equal length can be put in one-to-one
correspondence: pair them off head to head. Constructive, given
decidable equality, which the pairing function needs to tell the head
from the rest. -/
theorem list_exists_bij_of_length_eq {α : Type} [DecidableEq α] (l : List α) :
    ∀ m : List α, l.Nodup → m.Nodup → l.length = m.length →
      ∃ f : α → α, (∀ x ∈ l, f x ∈ m) ∧
        (∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) ∧ (∀ y ∈ m, ∃ x ∈ l, f x = y) := by
  induction l with
  | nil =>
    intro m _ _ hlen
    cases m with
    | nil =>
      refine ⟨id, ?_, ?_, ?_⟩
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

/-- Two finite sets of equal size can be put in one-to-one
correspondence. Constructive, given decidable equality. -/
theorem exists_bijOn_of_card_eq {α : Type} [DecidableEq α] {s t : Finset α}
    (hcard : s.card = t.card) : ∃ f : α → α, Set.BijOn f ↑s ↑t := by
  rcases s with ⟨sMulti, sNodup⟩
  rcases t with ⟨tMulti, tNodup⟩
  induction sMulti using Quot.ind with
  | mk sList =>
  induction tMulti using Quot.ind with
  | mk tList =>
  obtain ⟨f, maps, inj, surj⟩ :=
    list_exists_bij_of_length_eq sList tList sNodup tNodup hcard
  exact ⟨f, fun x hx => maps x hx, fun x hx y hy h => inj x hx y hy h,
    fun y hy => surj y hy⟩

/-- A one-to-one correspondence between two finite sets makes them the
same size. No decidable equality: the image of the one list is a
rearrangement of the other. -/
theorem card_eq_of_bijOn {α : Type} {s t : Finset α} {f : α → α}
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

/-- **(b) gives (a).** If all who are willing at `p` can be paired off,
the market clears at `p` in the counting sense. No homogeneity. -/
theorem clears_of_allCanExchange
    (market : Market praxis now Price) (p : Price)
    (paired : AllCanExchange market p) : market.Clears p := by
  obtain ⟨_, bij, _⟩ := paired
  exact card_eq_of_bijOn bij

/-- **(a) and homogeneity give (b).** If the counts of the willing are
equal at `p` and every buyer would pay the same for any unit, all who
are willing at `p` can be paired off. -/
theorem allCanExchange_of_clears [DecidableEq praxis.Agent]
    (market : Market praxis now Price) (p : Price)
    (homogeneous : market.Homogeneous) (clears : market.Clears p) :
    AllCanExchange market p := by
  obtain ⟨partner, bij⟩ := exists_bijOn_of_card_eq clears
  refine ⟨partner, bij, ?_⟩
  intro buyer hbuyer
  obtain ⟨isBuyer, willing⟩ := Finset.mem_filter.mp hbuyer
  obtain ⟨some, someIn, pays⟩ := willing
  have partnerIn : partner buyer ∈ market.sellers.filter (market.WillingToSell p) :=
    bij.mapsTo hbuyer
  have partnerSeller : partner buyer ∈ market.sellers := (Finset.mem_filter.mp partnerIn).1
  rw [← homogeneous buyer isBuyer some someIn (partner buyer) partnerSeller]
  exact pays

namespace Toy

open Model.PriceControl Trader

/-- Two buyers, two sellers. Each buyer would pay up to 10 for seller
A's unit and nothing for seller B's; each seller would take 1. -/
def oneGoodUnit : Market frame () ℕ where
  buyers := {buyerA, buyerB}
  sellers := {sellerA, sellerB}
  topPrice _ seller := match seller with
    | sellerA => 10
    | _ => 0
  floorPrice _ := 1

theorem oneGoodUnit_not_homogeneous : ¬ oneGoodUnit.Homogeneous := by
  intro h
  have equal := h buyerA (by decide) sellerA (by decide) sellerB (by decide)
  exact absurd equal (by decide)

/-- At 5 both buyers are willing (for seller A's unit) and both sellers
are willing: 2 = 2. -/
theorem oneGoodUnit_clears : oneGoodUnit.Clears 5 := by
  unfold Market.Clears; decide

/-- At 5 the willing cannot all exchange: both buyers would have to be
paired with seller A. -/
theorem oneGoodUnit_not_allCanExchange : ¬ AllCanExchange oneGoodUnit 5 := by
  rintro ⟨partner, bij, pays⟩
  have buyerAIn : buyerA ∈ oneGoodUnit.buyers.filter (oneGoodUnit.WillingToBuy 5) := by
    decide
  have buyerBIn : buyerB ∈ oneGoodUnit.buyers.filter (oneGoodUnit.WillingToBuy 5) := by
    decide
  have toA : ∀ buyer ∈ oneGoodUnit.buyers.filter (oneGoodUnit.WillingToBuy 5),
      partner buyer = sellerA := by
    intro buyer hbuyer
    have mapped : partner buyer ∈ oneGoodUnit.sellers.filter (oneGoodUnit.WillingToSell 5) :=
      bij.mapsTo hbuyer
    have isSeller : partner buyer ∈ ({sellerA, sellerB} : Finset Trader) :=
      (Finset.mem_filter.mp mapped).1
    have paysFor : 5 ≤ oneGoodUnit.topPrice buyer (partner buyer) := pays buyer hbuyer
    rcases Finset.mem_insert.mp isSeller with h | h
    · exact h
    · have hB : partner buyer = sellerB := Finset.mem_singleton.mp h
      rw [hB] at paysFor
      have zero : (5 : ℕ) ≤ 0 := paysFor
      omega
  have same : partner buyerA = partner buyerB := by
    rw [toA buyerA buyerAIn, toA buyerB buyerBIn]
  have equal : buyerA = buyerB := bij.injOn buyerAIn buyerBIn same
  exact Trader.noConfusion equal

end Toy

#print axioms list_exists_bij_of_length_eq
#print axioms exists_bijOn_of_card_eq
#print axioms card_eq_of_bijOn
#print axioms clears_of_allCanExchange
#print axioms allCanExchange_of_clears
#print axioms Toy.oneGoodUnit_not_homogeneous
#print axioms Toy.oneGoodUnit_clears
#print axioms Toy.oneGoodUnit_not_allCanExchange

end ClearedPaired
end ApodicticDraft

#lint only unusedArguments
