import ApodicticDraft.Decree

/-!
# Wage — the minimum wage, by hours and by persons

Sprint 6, links C8–C9 of the price-control chain. Labor of one grade is
a `UnitMarket` whose units are hours of work and whose buyers are
employers' places for an hour (`slots`). Each hour belongs to a worker
(`worker`). Draft library: nothing here is a claim about action.

Rothbard: "When a minimum wage law is effective, i.e., where it imposes
a wage above the market value of a grade of labor (above the laborer’s
discounted marginal value product), the supply of labor services
exceeds the demand, and the “unsold surplus” of labor services means
involuntary mass unemployment" (*MES* p. 897). And of monopsony: "As
long as there is no monopsony, competing employers will tend to drive
up wage rates until they equal their DMVPs" (p. 718).

## Two routes

- **Hours** (*MES* p. 897, the mirror read of labor): under an enforced
  minimum above a clearing wage, some hour offered at the minimum is
  unsold (`Decree.unsold_of_floor`). Persons appear only with one more
  condition, `OneJobEach`: then some worker willing at the minimum has
  no work (`unemployed_of_floor`). The two parts of the route part on
  exactly that condition. `Toy.seattle`: every condition of the hours
  theorem holds, an hour goes unsold, and its worker keeps his job.
- **Persons** (Rothbard's per-worker route, DMVP per worker): an hour
  that every employer values below the minimum is not bought
  (`not_sold_of_below`). With competition (`CompetedUp`: the free wage
  had been bid up to every employer's valuation) and one job each, the
  worker who had that job loses it, and is willing at the minimum
  (`lost_job`). No clearing price, no count.

`Toy.monopsony` (the wage below the employer's valuation: the minimum
is above the wage and the job stays), `Toy.uncovered` (an employer the
decree does not reach takes the worker), and `Toy.tiredHour` (a
worker's second hour, worth less, is lost; he keeps his job) each fail
one condition of `lost_job` and keep the conclusion from following.

"Involuntary" is the worker's state (AMB-7, ruled): willing at the
minimum and not hired.
-/

namespace ApodicticDraft
namespace Wage

open Apodictic Decree

variable {praxis : ActionFrame} {now : praxis.Time} {Slot Hour Price : Type}
  [Preorder Price] [DecidableRel (α := Price) (· ≤ ·)]

/-- The worker has some hour sold. -/
def Employed [DecidableEq Hour] {market : UnitMarket praxis now Slot Hour Price}
    (worker : Hour → praxis.Agent) (out : Outcome market) (person : praxis.Agent) : Prop :=
  ∃ hour ∈ out.sold, worker hour = person

/-- **One job each** — a condition on the situation. No worker offers
more than one unit of labor: a worker is hired whole or not at all. -/
def OneJobEach (market : UnitMarket praxis now Slot Hour Price)
    (worker : Hour → praxis.Agent) : Prop :=
  ∀ hour ∈ market.units, ∀ other ∈ market.units, worker hour = worker other → hour = other

/-- **Employers compete** — a condition on the realised state (PC-10
(a)). The wage the slot paid for its hour is at least what every
employer's slot would pay for that hour: competing employers have bid
it up to the hour's value.

It does not say how the wage got there, or that it would get there in
any other market: Rothbard's argument that the condition always holds
(*MES* pp. 717–718) is not audited here. -/
def CompetedUp {market : UnitMarket praxis now Slot Hour Price} (out : Outcome market)
    (slot : Slot) : Prop :=
  ∀ other ∈ market.buyers, market.topPrice other (out.partner slot) ≤ out.price slot

/-- **The hours route, to persons.** Under an enforced minimum at or
above a clearing wage, covering every employer, with employers hiring
voluntarily, someone between the two wages, and one job each, some
worker willing at the minimum has no work. -/
theorem unemployed_of_floor [DecidableEq Hour]
    {market : UnitMarket praxis now Slot Hour Price} (worker : Hour → praxis.Agent)
    (out : Outcome market) {w clearing : Price} {covered : Slot → Prop}
    (clears : market.Clears clearing) (above : clearing ≤ w)
    (between : market.Between clearing w) (covers : Covers market covered)
    (enforced : out.FloorEnforced covered w) (voluntary : out.BuyersVoluntary)
    (oneJob : OneJobEach market worker) :
    ∃ hour, out.Unsold w hour ∧ ¬ Employed worker out (worker hour) := by
  obtain ⟨hour, isUnit, willing, notSold⟩ :=
    unsold_of_floor out clears above between covers enforced voluntary
  refine ⟨hour, ⟨isUnit, willing, notSold⟩, ?_⟩
  intro ⟨other, otherSold, same⟩
  have otherUnit : other ∈ market.units := (Finset.mem_filter.mp otherSold).1
  have equal : other = hour := oneJob other otherUnit hour isUnit same
  rw [equal] at otherSold
  exact notSold otherSold

omit [DecidableRel (α := Price) (· ≤ ·)] in
/-- **The persons route, one hour.** Under an enforced minimum covering
every employer, with employers hiring voluntarily, an hour that every
employer values below the minimum is not bought. -/
theorem not_sold_of_below [DecidableEq Hour]
    {market : UnitMarket praxis now Slot Hour Price} (out : Outcome market)
    {w : Price} {covered : Slot → Prop} (covers : Covers market covered)
    (enforced : out.FloorEnforced covered w) (voluntary : out.BuyersVoluntary)
    {hour : Hour} (below : ∀ slot ∈ market.buyers, ¬ w ≤ market.topPrice slot hour) :
    hour ∉ out.sold := by
  intro sold
  obtain ⟨slot, traded, partner⟩ := (Finset.mem_filter.mp sold).2
  have isBuyer := out.traded_buyers slot traded
  have pays : w ≤ market.topPrice slot (out.partner slot) :=
    le_trans (enforced slot traded (covers slot isBuyer)) (voluntary slot traded)
  rw [partner] at pays
  exact below slot isBuyer pays

omit [DecidableRel (α := Price) (· ≤ ·)] in
/-- **The persons route: a job lost.** Without the decree a worker's
hour was bought, at a wage employers had competed up to its value.
Under a minimum above that wage, enforced on every employer, with
employers hiring voluntarily, the limits unmoved, and one job each, the
worker has no work, though he was employed before and is willing at the
minimum. -/
theorem lost_job [DecidableEq Hour] {free decreed : UnitMarket praxis now Slot Hour Price}
    (worker : Hour → praxis.Agent) (freeOut : Outcome free) (decreedOut : Outcome decreed)
    {w : Price} {covered : Slot → Prop} {slot : Slot}
    (unmoved : Unmoved free decreed) (hired : slot ∈ freeOut.traded)
    (competed : CompetedUp freeOut slot) (above : freeOut.price slot < w)
    (sellersVoluntary : freeOut.SellersVoluntary) (covers : Covers decreed covered)
    (enforced : decreedOut.FloorEnforced covered w)
    (buyersVoluntary : decreedOut.BuyersVoluntary) (oneJob : OneJobEach decreed worker) :
    Employed worker freeOut (worker (freeOut.partner slot)) ∧
      ¬ Employed worker decreedOut (worker (freeOut.partner slot)) ∧
      decreed.WillingToSell w (freeOut.partner slot) := by
  subst unmoved
  have isUnit : freeOut.partner slot ∈ free.units := freeOut.partner_units slot hired
  refine ⟨⟨freeOut.partner slot, Finset.mem_filter.mpr ⟨isUnit, slot, hired, rfl⟩, rfl⟩, ?_, ?_⟩
  · intro ⟨other, otherSold, same⟩
    have otherUnit : other ∈ free.units := (Finset.mem_filter.mp otherSold).1
    have equal : other = freeOut.partner slot := oneJob other otherUnit _ isUnit same
    have below : ∀ other ∈ free.buyers, ¬ w ≤ free.topPrice other (freeOut.partner slot) := by
      intro other isBuyer pays
      exact (lt_iff_le_not_ge.mp above).2 (le_trans pays (competed other isBuyer))
    rw [equal] at otherSold
    exact not_sold_of_below decreedOut covers enforced buyersVoluntary below otherSold
  · exact le_trans (sellersVoluntary slot hired) (lt_iff_le_not_ge.mp above).1

namespace Toy

open Model.PriceControl Trader

/-- Every slot is covered. -/
def everyone : Trader → Prop := fun _ => True

instance : DecidablePred everyone := fun _ => instDecidableTrue

/-- Labor of one grade: slot A would pay 15 for an hour, slot B 9; two
hours on offer, each taking 1. -/
def grade : UnitMarket frame () Trader Trader ℕ where
  buyers := {buyerA, buyerB}
  units := {sellerA, sellerB}
  topPrice slot _ := match slot with
    | buyerA => 15
    | _ => 9
  floorPrice _ := 1

/-- Under a minimum of 12: only slot A hires, the hour `sellerA`. -/
def gradeFloored : Outcome grade where
  traded := {buyerA}
  partner _ := sellerA
  price _ := 12
  traded_buyers := by decide
  partner_units := by decide
  partner_inj := injOn_of_check (by decide)

/-- Each hour its own worker. -/
def twoWorkers : Trader → Trader := id

/-- Both hours one worker's. -/
def oneWorker : Trader → Trader := fun _ => sellerA

/-- The conditions of `Decree.unsold_of_floor` hold of the grade at 12
(clearing at 9). -/
theorem grade_conditions :
    grade.Clears 9 ∧ grade.Between 9 12 ∧ Covers grade everyone ∧
      gradeFloored.FloorEnforced everyone 12 ∧ gradeFloored.BuyersVoluntary := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold UnitMarket.Clears; decide
  · exact Or.inl ⟨buyerB, by decide, by decide, by decide⟩
  · unfold Covers; decide
  · unfold Outcome.FloorEnforced; decide
  · unfold Outcome.BuyersVoluntary; decide

/-- With one hour per worker, one job each holds, and the worker of the
unsold hour has no work: `unemployed_of_floor` is not vacuous. -/
theorem grade_twoWorkers :
    OneJobEach grade twoWorkers ∧ gradeFloored.Unsold 12 sellerB ∧
      ¬ Employed twoWorkers gradeFloored sellerB := by
  refine ⟨?_, ?_, ?_⟩
  · unfold OneJobEach; decide
  · unfold Outcome.Unsold; decide
  · unfold Employed; decide

/-- **Seattle's pattern.** The same market, both hours one worker's.
An hour goes unsold, as the hours theorem says, and the worker keeps
his job. What fails is one job each. -/
theorem seattle :
    gradeFloored.Unsold 12 sellerB ∧ Employed oneWorker gradeFloored sellerA ∧
      ¬ OneJobEach grade oneWorker := by
  refine ⟨?_, ?_, ?_⟩
  · unfold Outcome.Unsold; decide
  · unfold Employed; decide
  · unfold OneJobEach; decide

/-- One worker, one hour, one slot that values it at 9. -/
def single (value : ℕ) : UnitMarket frame () Trader Trader ℕ where
  buyers := {buyerA}
  units := {sellerA}
  topPrice _ _ := value
  floorPrice _ := 1

/-- The hour bought at `wage`. -/
def singleHired (value wage : ℕ) : Outcome (single value) where
  traded := {buyerA}
  partner _ := sellerA
  price _ := wage
  traded_buyers := fun _ hbuyer => hbuyer
  partner_units := fun _ _ => Finset.mem_singleton_self sellerA
  partner_inj := injOn_of_check (by decide)

/-- Nobody hired. -/
def singleIdle (value : ℕ) : Outcome (single value) where
  traded := ∅
  partner _ := sellerA
  price _ := 0
  traded_buyers := fun buyer hbuyer => absurd hbuyer (Finset.notMem_empty buyer)
  partner_units := fun buyer hbuyer => absurd hbuyer (Finset.notMem_empty buyer)
  partner_inj := injOn_of_check (by decide)

/-- Every condition of `lost_job` holds: the hour valued at 9, bought
at 9, a minimum of 12, nobody hired under it. `lost_job` is not
vacuous. -/
theorem single_conditions :
    buyerA ∈ (singleHired 9 9).traded ∧ CompetedUp (singleHired 9 9) buyerA ∧
      (singleHired 9 9).price buyerA < 12 ∧ (singleHired 9 9).SellersVoluntary ∧
      Covers (single 9) everyone ∧ (singleIdle 9).FloorEnforced everyone 12 ∧
      (singleIdle 9).BuyersVoluntary ∧ OneJobEach (single 9) oneWorker := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · unfold CompetedUp; decide
  · decide
  · unfold Outcome.SellersVoluntary; decide
  · unfold Covers; decide
  · unfold Outcome.FloorEnforced; decide
  · unfold Outcome.BuyersVoluntary; decide
  · unfold OneJobEach; decide

/-- **Monopsony.** The hour is worth 10 to the one employer, who pays 5.
A minimum of 8 is above the wage, and the employer still hires, at 8.
Every condition of `lost_job` holds but `CompetedUp`. -/
theorem monopsony :
    ¬ CompetedUp (singleHired 10 5) buyerA ∧ (singleHired 10 5).price buyerA < 8 ∧
      (singleHired 10 8).FloorEnforced everyone 8 ∧ (singleHired 10 8).BuyersVoluntary ∧
      Employed oneWorker (singleHired 10 8) sellerA := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold CompetedUp; decide
  · decide
  · unfold Outcome.FloorEnforced; decide
  · unfold Outcome.BuyersVoluntary; decide
  · unfold Employed; decide

/-- Two slots that value the one hour at 9; the decree covers slot A
only. -/
def twoSlots : UnitMarket frame () Trader Trader ℕ where
  buyers := {buyerA, buyerB}
  units := {sellerA}
  topPrice _ _ := 9
  floorPrice _ := 1

/-- Slot A hires at 9, without the decree. -/
def twoSlotsFree : Outcome twoSlots where
  traded := {buyerA}
  partner _ := sellerA
  price _ := 9
  traded_buyers := by decide
  partner_units := by decide
  partner_inj := injOn_of_check (by decide)

/-- Under the decree slot B, uncovered, hires at 9. -/
def twoSlotsDecreed : Outcome twoSlots where
  traded := {buyerB}
  partner _ := sellerA
  price _ := 9
  traded_buyers := by decide
  partner_units := by decide
  partner_inj := injOn_of_check (by decide)

/-- **An uncovered sector.** Every condition of `lost_job` holds but
`Covers`, and the worker is employed under the decree. -/
theorem uncovered :
    CompetedUp twoSlotsFree buyerA ∧ twoSlotsFree.price buyerA < 12 ∧
      twoSlotsFree.SellersVoluntary ∧
      twoSlotsDecreed.FloorEnforced (fun slot => slot = buyerA) 12 ∧
      twoSlotsDecreed.BuyersVoluntary ∧ OneJobEach twoSlots oneWorker ∧
      ¬ Covers twoSlots (fun slot => slot = buyerA) ∧
      Employed oneWorker twoSlotsDecreed sellerA := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold CompetedUp; decide
  · decide
  · unfold Outcome.SellersVoluntary; decide
  · unfold Outcome.FloorEnforced; decide
  · unfold Outcome.BuyersVoluntary; decide
  · unfold OneJobEach; decide
  · unfold Covers; decide
  · unfold Employed; decide

/-- A worker's two hours: every slot values the first at 15 and the
second at 9. -/
def tired : UnitMarket frame () Trader Trader ℕ where
  buyers := {buyerA, buyerB}
  units := {sellerA, sellerB}
  topPrice _ hour := match hour with
    | sellerA => 15
    | _ => 9
  floorPrice _ := 1

/-- Without the decree: the first hour at 15, the second at 9. -/
def tiredFree : Outcome tired where
  traded := {buyerA, buyerB}
  partner slot := match slot with
    | buyerA => sellerA
    | _ => sellerB
  price slot := match slot with
    | buyerA => 15
    | _ => 9
  traded_buyers := by decide
  partner_units := by decide
  partner_inj := injOn_of_check (by decide)

/-- Under a minimum of 12: the first hour only, at 15. -/
def tiredFloored : Outcome tired where
  traded := {buyerA}
  partner _ := sellerA
  price _ := 15
  traded_buyers := by decide
  partner_units := by decide
  partner_inj := injOn_of_check (by decide)

/-- **The tired hour.** Every condition of `lost_job` holds for the
second hour but one job each. The hour is lost, as `not_sold_of_below`
says, and the worker keeps his job. -/
theorem tiredHour :
    CompetedUp tiredFree buyerB ∧ tiredFree.price buyerB < 12 ∧ tiredFree.SellersVoluntary ∧
      Covers tired everyone ∧ tiredFloored.FloorEnforced everyone 12 ∧
      tiredFloored.BuyersVoluntary ∧ ¬ OneJobEach tired oneWorker ∧
      sellerB ∉ tiredFloored.sold ∧ Employed oneWorker tiredFloored sellerA := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold CompetedUp; decide
  · decide
  · unfold Outcome.SellersVoluntary; decide
  · unfold Covers; decide
  · unfold Outcome.FloorEnforced; decide
  · unfold Outcome.BuyersVoluntary; decide
  · unfold OneJobEach; decide
  · decide
  · unfold Employed; decide

/-- In the tired-hour market the counts do not see the lost hour: both
slots are willing at 12 (for the first hour), so as many are demanded
as supplied, and the hours theorem's `Between` fails. -/
theorem tired_counts : tired.demanded 12 = tired.supplied 12 ∧ ¬ tired.Between 9 12 := by
  refine ⟨?_, ?_⟩
  · decide
  · unfold UnitMarket.Between UnitMarket.BuyerBetween UnitMarket.SellerBetween; decide

end Toy

#print axioms unemployed_of_floor
#print axioms not_sold_of_below
#print axioms lost_job
#print axioms Toy.grade_conditions
#print axioms Toy.grade_twoWorkers
#print axioms Toy.seattle
#print axioms Toy.single_conditions
#print axioms Toy.monopsony
#print axioms Toy.uncovered
#print axioms Toy.tiredHour
#print axioms Toy.tired_counts

end Wage
end ApodicticDraft

#lint only unusedArguments
