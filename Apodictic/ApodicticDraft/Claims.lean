import ApodicticDraft.Money

/-!
# Claims — the draft library's unruled claims about action

The draft counterpart of `Apodictic.Praxeology`: every claim a draft
theorem carries that is not in the trusted library is here, and nowhere
else. A ruling moves a claim into `Apodictic.Praxeology`, or leaves it
here as a rejected encoding.

- `MoreMoneyPreferred` (T1). Unruled as worded: the owner ruled the
  claim's scope (money only, both amounts free to hold); the Lean
  wording waits for approval.
- `MoreMoneyPreferredWhereDiffers` (T1). Unruled: a weaker rival to
  `MoreMoneyPreferred` that ranks only purchases that differ.
- `MorePreferredWhereDiffers` (T1). Unruled: the same without the
  restriction to money. Ruled out: kept as a rejected rival.
-/

namespace ApodicticDraft

open Apodictic

/-- **More money is preferred** — of two sums of money, the one being
part of the other and both free to hold, the agent prefers what the
larger would buy to what the smaller would buy.

Asserted of one plan for one stock, and only of sums whose every unit
is money and which cost nothing to hold. Subjunctive, like the plans
it is asserted of: it speaks of sums the agent may not hold.

Source: Rothbard, *MES* p. 379: "[T]o both present money and future
money there applies the general rule that more of a good will have
greater utility than less of it." Mises, *Human Action*, ch. VII, §1:
"what satisfies more is preferred to what gives smaller satisfaction".

Status: explicit-in-tradition as doctrine; the narrow form is
our-reconstruction. Rothbard states a general rule, of every good.
A known case refutes the general rule: a holding taxed at more than
its whole value, and at small scale any storage or custody cost, makes
more of a good worse than less. So the claim is cut to money and to
sums free to hold, and costly holding is the condition `FreeToHold`,
not an exception the claim absorbs.

Does not say:

1. Anything of goods that are not money. Satiation and the cost of
   holding refute it there; this claim is silent.
2. Anything of sums that cost something to hold.
3. How much more is preferred, or by how much: no rate.
4. Anything of two sums neither of which is part of the other. That two
   sums of the same size would buy the same is the condition
   `AllocationPlan.Homogeneous`, not part of this claim.
5. That the agent's preferences chain: transitivity is the condition
   `ActionFrame.TransitiveOn`, on one chain.
6. Anything about acts. It ranks what sums would buy; the bridge to a
   trade is `DemonstratedPreference`. -/
structure MoreMoneyPreferred {praxis : MoneyFrame} {agent : praxis.Agent}
    {now : praxis.Time} {stock : Stock praxis.toActionFrame agent now}
    (plan : AllocationPlan stock) : Prop where
  /-- The larger of two sums, one part of the other. -/
  more : ∀ fewer more : Finset praxis.Means, fewer ⊂ more →
    more ⊆ stock.units → (∀ unit ∈ more, praxis.Money unit) →
    praxis.FreeToHold agent now fewer → praxis.FreeToHold agent now more →
      praxis.Prefers agent now ↑(plan.wouldServe more) ↑(plan.wouldServe fewer)

/-- **More money is preferred, where it would buy something else** —
of two sums of money, the one part of the other and both free to hold,
and the larger buying other ends than the smaller, the agent prefers
what the larger would buy to what the smaller would buy.

The weak form of `MoreMoneyPreferred`: that claim ranks the two
purchases even where they are the same, and so, with
`AsymmetricPreference`, asserts that every extra unit of free money
buys something else. This one ranks only purchases that differ; that
they differ is the condition `BuysMoreThanItsParts`, on the
theorem that needs it. Asserted of one plan for one stock.

Source: Rothbard, *MES* p. 379: "[T]o both present money and future
money there applies the general rule that more of a good will have
greater utility than less of it." Mises, *Human Action*, ch. VII, §1:
"what satisfies more is preferred to what gives smaller satisfaction".

Status: explicit-in-tradition as doctrine; the narrow form is
our-reconstruction, as for `MoreMoneyPreferred`, and so is the cut
between this claim and the condition of differing purchases.

Does not say:

1. That an extra unit of money always buys something else: that is the
   condition, not the claim.
2. That a larger purchase is a superset of the smaller: only that the
   two differ.
3. Anything of goods that are not money, or of sums that cost
   something to hold.
4. How much more is preferred: no rate.
5. Anything of two sums neither of which is part of the other.
6. Anything about acts. -/
structure MoreMoneyPreferredWhereDiffers {praxis : MoneyFrame}
    {agent : praxis.Agent} {now : praxis.Time}
    {stock : Stock praxis.toActionFrame agent now}
    (plan : AllocationPlan stock) : Prop where
  /-- The larger of two sums, one part of the other, where they would
  buy different ends. -/
  more : ∀ fewer more : Finset praxis.Means, fewer ⊂ more →
    more ⊆ stock.units → (∀ unit ∈ more, praxis.Money unit) →
    praxis.FreeToHold agent now fewer → praxis.FreeToHold agent now more →
    plan.wouldServe more ≠ plan.wouldServe fewer →
      praxis.Prefers agent now ↑(plan.wouldServe more) ↑(plan.wouldServe fewer)

/-- **More is preferred, where it would serve something else** — of two
sums of any good, the one part of the other and both free to hold, and
the larger serving other ends than the smaller, the agent prefers what
the larger would serve to what the smaller would serve.

`MoreMoneyPreferredWhereDiffers` without "money". The restriction to
money was made because satiation and the cost of holding refute the
general rule for other goods; both are now named conditions
(`BuysMoreThanItsParts`, `MoneyFrame.FreeToHold`), so this
rival asks what the restriction still does. Asserted of one plan for
one stock.

Source: Rothbard, *MES* p. 379: "[T]o both present money and future
money there applies the general rule that more of a good will have
greater utility than less of it." Mises, *Human Action*, ch. VII, §1:
"what satisfies more is preferred to what gives smaller satisfaction".

Status: explicit-in-tradition as doctrine: this is Rothbard's general
rule, of every good, with its two known failures cut out as conditions.
The cut is our-reconstruction.

Does not say:

1. That an extra unit always serves something else: that is a
   condition.
2. Anything of sums that cost something to hold.
3. That the larger serves a superset of the smaller's ends: only that
   the two differ.
4. How much more is preferred: no rate.
5. Anything of two sums neither of which is part of the other.
6. Anything about acts. -/
structure MorePreferredWhereDiffers {praxis : MoneyFrame}
    {agent : praxis.Agent} {now : praxis.Time}
    {stock : Stock praxis.toActionFrame agent now}
    (plan : AllocationPlan stock) : Prop where
  /-- The larger of two sums, one part of the other, where they would
  serve different ends. -/
  more : ∀ fewer more : Finset praxis.Means, fewer ⊂ more →
    more ⊆ stock.units →
    praxis.FreeToHold agent now fewer → praxis.FreeToHold agent now more →
    plan.wouldServe more ≠ plan.wouldServe fewer →
      praxis.Prefers agent now ↑(plan.wouldServe more) ↑(plan.wouldServe fewer)

end ApodicticDraft
