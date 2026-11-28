import Mathlib.Data.Finset.Card
import Apodictic.Action

/-!
# Market — the vocabulary of a market of many buyers and sellers

Definitions ONLY: this file asserts nothing. No claim about action is
used here or by the theorems on it. The situational conditions are
here, as definitions a theorem takes as named hypotheses.

## What is added

- `Market praxis now Price`: finitely many buyers and sellers, at one
  time, each seller offering one unit, each agent with limit prices
  given as data. A buyer's limit is per unit: `topPrice buyer seller`
  is the most the buyer would pay for that seller's unit. A seller's
  limit is `floorPrice seller`, the least he would take for his unit.
- The schedules: `demanded p` counts the buyers willing to buy at `p`,
  `supplied p` the sellers willing to sell at `p`.
- `Clears p`: the two counts are equal at `p`.
- `Homogeneous`: every buyer's limit is the same for every unit.
- `Between p clearing`: someone is willing at one of the two prices
  and not at the other.

## Shape claims (audit)

- One unit per seller, one purchase per buyer. Rothbard's own setup
  (*MES* pp. 112–113). Read of labor, it says one unit of service is
  one worker: the place where hours and heads come apart.
- Limit prices are data. They do not move with the price called. Where
  they come from — an agent's ranking of a good against money — is not
  modelled; `Prefers` is not used.
- The schedules are evaluated at one price for every unit. That is a
  hypothetical uniform price, not a claim that the market stands at one
  price.
- Prices are compared by a preorder, decidably. Nothing says any two
  prices are comparable. Decidability is what lets the willing be
  counted; for amounts of money it is the ordinary comparison of sizes.
- A buyer is willing at `p` if there is SOME unit on offer he would pay
  `p` for. With per-unit limits that is one of several readings; under
  `Homogeneous` they coincide (`willingToBuy_iff_of_homogeneous`).
- The time `now` is a parameter no definition uses. It fixes which
  moment the limit prices describe.
-/

namespace Apodictic

/-- A market for one good, at one time: buyers and sellers with limit
prices. Each seller offers one unit; each buyer wants one. The data are
the agents' as of `now`. -/
structure Market (praxis : ActionFrame) (now : praxis.Time) (Price : Type) where
  /-- The buyers in the market. -/
  buyers : Finset praxis.Agent
  /-- The sellers in the market, each offering one unit. -/
  sellers : Finset praxis.Agent
  /-- `topPrice buyer seller`: the most `buyer` would pay for the unit
  `seller` offers. Given as data. -/
  topPrice : praxis.Agent → praxis.Agent → Price
  /-- `floorPrice seller`: the least `seller` would take for his unit.
  Given as data. -/
  floorPrice : praxis.Agent → Price

namespace Market

variable {praxis : ActionFrame} {now : praxis.Time} {Price : Type}
  [Preorder Price] [DecidableRel (α := Price) (· ≤ ·)]
  (market : Market praxis now Price)

/-- At price `p`, the buyer would buy some unit on offer. -/
def WillingToBuy (p : Price) (buyer : praxis.Agent) : Prop :=
  ∃ seller ∈ market.sellers, p ≤ market.topPrice buyer seller

/-- At price `p`, the seller would sell his unit. -/
def WillingToSell (p : Price) (seller : praxis.Agent) : Prop :=
  market.floorPrice seller ≤ p

instance (p : Price) : DecidablePred (market.WillingToBuy p) := fun buyer =>
  inferInstanceAs (Decidable (∃ seller ∈ market.sellers, p ≤ market.topPrice buyer seller))

instance (p : Price) : DecidablePred (market.WillingToSell p) := fun seller =>
  inferInstanceAs (Decidable (market.floorPrice seller ≤ p))

/-- Quantity demanded at `p`: the number of buyers willing to buy at `p`. -/
def demanded (p : Price) : ℕ :=
  (market.buyers.filter (market.WillingToBuy p)).card

/-- Quantity supplied at `p`: the number of sellers willing to sell at `p`. -/
def supplied (p : Price) : ℕ :=
  (market.sellers.filter (market.WillingToSell p)).card

/-- **Clears** — a condition on the situation. At `p`, the quantity
demanded equals the quantity supplied.

Rothbard: "the price of the good will find a resting point where the
quantity demanded is equal to the quantity supplied" (*MES* p. 116).
He describes the cleared market two other ways. "At this price and at
this price only, the market is cleared, i.e., there is no incentive for
buyers to bid prices up further or for sellers to bid prices down"
(p. 116). And its "specific feature" is that "all those buyers and
sellers who are willing to make exchanges can do so" (p. 117). Those
two are not this condition, and are not shown to follow from it. -/
def Clears (p : Price) : Prop :=
  market.demanded p = market.supplied p

/-- **Homogeneous units** — a condition on the situation. Every buyer
would pay the same for any unit on offer.

Rothbard stipulates it: the horses are "considered by all parties as
homogeneous units of the same good" (*MES* p. 112). Stated here of
limit prices, which are data. It is not the library's
`AllocationPlan.Homogeneous`, which speaks of the ends units serve, not
of prices. -/
def Homogeneous : Prop :=
  ∀ buyer ∈ market.buyers, ∀ seller ∈ market.sellers, ∀ other ∈ market.sellers,
    market.topPrice buyer seller = market.topPrice buyer other

/-- **Someone between** — a condition on the situation. Some buyer is
willing at `p` and not at `clearing`, or some seller is willing at
`clearing` and not at `p`. -/
def Between (p clearing : Price) : Prop :=
  (∃ buyer ∈ market.buyers,
      market.WillingToBuy p buyer ∧ ¬ market.WillingToBuy clearing buyer) ∨
  (∃ seller ∈ market.sellers,
      market.WillingToSell clearing seller ∧ ¬ market.WillingToSell p seller)

end Market

end Apodictic
