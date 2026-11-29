import Apodictic.Allocation
import Apodictic.Exchange
import Apodictic.Dated
import Apodictic.Medium
import Apodictic.Money

/-!
# Praxeology — the COMPLETE set of praxeological claims

Every substantive claim the theorems rest on lives in this file and
nowhere else. Nothing assertion-like — no claim folded into a
structure field of the vocabulary, no premise smuggled into a proof —
may live in any other module. The file is meant to be auditable at a
glance.

Each claim carries a docstring with three fields:

- `Source:` citation to Mises / Rothbard, or "tacit"
- `Status:` explicit-in-tradition / suppressed-premise /
  our-reconstruction
- `Does not say:` the nearby stronger claims it deliberately omits

Docstrings are pedigree, not history. What was tried before and what
refuted it is in `_notes/`.

## Architecture: assertions are structures, not axioms

There are NO `axiom` declarations in this library. A praxeological
claim is a `structure` over an arbitrary frame, and a theorem that
needs it takes it as a named hypothesis. Two consequences, both
deliberate:

- **`#print axioms` on any theorem here prints only Lean's own
  background** (`propext`, `Quot.sound`). That is itself the report:
  we have added nothing to Lean's logic. The praxeological
  claims are read off the theorem's SIGNATURE instead.
- **The manifest is enforced by the unused-argument linter**, not by
  the proof term. `#lint only unusedArguments` fails the build on any
  hypothesis that did no work, so a listed claim is a used one.
  It is silenceable (`_`-prefix, `@[nolint unusedArguments]`) — so
  not silencing it is a standing policy, and any write-up must say
  so.

A claim about a given frame and a given plan quantifies over nothing
that can be constructed to refute it, and consistency is exhibited by
building an instance (`Apodictic.Consistency`).

## Policy: claims enter at point of first use

No claim lives here unless some theorem's signature carries it.
Doctrinally central claims that no theorem yet needs — the
existence claim (humans act) among them — are parked with their pedigree in
`_notes/2026-09-04-parked-axioms.md` and re-enter with the theorem
that forces them.

## What is NOT here

Situational applicability conditions are not praxeological claims: they are
named hypotheses stated where they apply, so that a theorem is silent
rather than false where they fail. `IndependentUses`
(`Apodictic.Action`) and `AllocationPlan.Homogeneous`
(`Apodictic.Allocation`) are of that kind. Decidable identity of ends
travels as the instance argument `[DecidableEq praxis.End]`; it is a data
condition on the frame, not a praxeological claim.
-/

namespace Apodictic

/-- **Swap dominance** — the agent's plan beats every one-swap
alternative to it.

Take any sub-stock of the units on hand. Take the ends the agent
would serve with it. Now make one swap. Drop a `served` end. Put in
its place an `unserved` one: an end the good could have served but the
plan left out. The claim is that the agent prefers the bundle he would
have served to the swapped bundle.

It is asserted of one given plan. It is subjunctive throughout. It
speaks of sub-stocks the agent may not hold, and of swaps he does not
make.

Source: Rothbard, *MES*, ch. 1, §5.B, pp. 24–27 (Mises Institute
ed.): "action uses scarce means to satisfy the most urgent of the
not yet satisfied wants" (p. 24). The counterfactual framing is
Rothbard's own ("suppose ... faced with the necessity of giving up
one horse"; "he gives up the least urgent of the wants which the
larger stock would have satisfied", p. 25). It is backed by the
reallocation argument (p. 27: "follows from the defined
interchangeability of units and from disregard of past events").
Mises, *Human Action*, ch. VII.1.

Status: explicit-in-tradition as doctrine. Two things are
our-reconstruction: the one-swap form, and the pulling apart of the
two halves below.

Rothbard's premise fuses two claims in one sentence. One is that
ACTION employs the means. The other is that the wants served are "the
most urgent of the not yet satisfied wants" (*MES* p. 24). This claim
keeps the ordering half. It states it subjunctively, over what the
agent WOULD serve. The subjunctive is Rothbard's own. His derivation
compares a stock of six with a stock of five. It asks which want "the
larger stock would have satisfied" (p. 25). No single actual
allocation delivers that comparison. The action half is left out of
this claim. Nothing here derives it. Nothing here bridges an act to a
preference.

A tension remains, and it is Rothbard's own. It is not that this claim
reaches sub-stocks the agent does not hold. That reach is his (see
*Anything about units not on hand*, below). It is that the claim
attributes a STANDING disposition. The plan is one object, at one
time. It assigns served ends to every sub-stock at once, and this
claim ranks what it serves at each above every one-swap alternative.
Plan and claim together are a value scale formulated in advance of the
choices it covers. It is the
thing Rothbard says is not needed. He holds that praxeology "may deal
with utilities only as deduced from the concrete actions of human
beings" (*MES* p. 882 n. 8). Inside this very chapter he writes that
"value scales do not exist in a void apart from the concrete choices of
action". He introduces those words with "It must be reiterated". He
adds that "there is no need for him to formulate hypothetical value
scales" (*MES* p. 33). His actor needs no scale in advance. The scale
is revealed choice by concrete choice as he goes. This claim gives him
one up front.

Yet on that same page he makes one exception: the law is the one thing
about a man's choices that can be predicted with certainty. He does it
in a subordinate clause, without argument. Choices cannot be
predicted "except that they will follow the law of marginal utility,
which was deduced from the axiom of action". So the one thing that
may be said in advance about the choices is that they follow the law.
That leaves the exemption as the only room his page gives the
standing plan this claim is asserted of. He does not say it licenses
one. And that plan is the premise the law is derived from. If the
exemption is its warrant, the warrant for the premise is the
conclusion.

The circle is in the WARRANT, not in the proof. Nothing in the Lean
is circular. `marginal_utility` derives the law from this claim. This
claim is asserted, never proved. What is circular is the only licence
his page leaves room for.

It is asserted of ONE plan, not of every plan of that shape. That is
not a hedge. Given one plan, a rival can be defined wherever, at some
set of the units he holds, the plan serves one end and leaves unserved
another the good can serve: the same plan with those two swapped
there. Given asymmetry, such a rival
breaks any claim about every plan of that shape. Asserted of the
single plan a theorem is handed, it breaks nothing. Whether that rival
could also be swap-dominant is then a theorem
(`Apodictic.no_rival_swap_dominant`), and it cannot. It is not a
premise.

Within the region it reaches (bullet 4 below), this claim departs
from Rothbard in INDEXING. It speaks
of arbitrary sub-stocks where he speaks of sizes. The gap between the
two is interchangeability. He assumes it throughout. This claim does
not: interchangeability is the hypothesis `Homogeneous`. Stated
without that assumption, the claim distinguishes cases he never had to
tell apart.

Does not say:

1. Anything about actual action. No bridge from action to
   preference is part of this claim.
2. Anything about alternatives that differ by more than one swap.
3. Anything about independence of uses. That is the theorems'
   hypothesis `IndependentUses`.
4. Anything about units not on hand. The plan speaks only of
   sub-stocks of the units on hand (`subStock ⊆ stock.units`).
   Rothbard's own law reaches stocks the agent does not hold, in both
   directions from the one he holds. He builds the law upward over
   stocks the actor lacks: the second unit, then the third "added to
   a stock of two units" (*MES* pp. 23–24). He also takes it downward, six horses to
   five (p. 25). Holding none of a good is no obstacle either: "If the
   actor has no units of some goods in his possession, this does not
   affect the principle" (p. 32). The hypothetical scales he refuses
   on the next page are a different thing. They are scales for a
   wholly different multi-good endowment, (3X, 4Y, 2Z) against
   (6X, 8Y, 5Z). Inside the actual stock he permits "adding and
   subtracting" units of it (p. 33). The line between those scales
   and adding to or subtracting from the actual stock is anchored to
   the stock the agent has. It is not drawn at some distance from it.
   This claim reaches only downward. His single-unit steps (first
   horse, then second, then third), taken downward from a stock, reach
   every sub-stock of it, and quantifying over all of
   `subStock ⊆ stock.units` covers each of them. The upward step he
   also permits, adding a unit to the stock, it leaves out.
5. Anything about interchangeability of units. That two sub-stocks
   of the same size would serve the same ends is the hypothesis
   `Homogeneous`. It is no part of this claim.
6. That such a plan exists. That it is unique
   (`Apodictic.no_rival_swap_dominant` rules out only a rival one swap
   away). -/
structure SwapDominant {praxis : ActionFrame} {agent : praxis.Agent}
    {time : praxis.Time} {stock : Stock praxis agent time}
    (plan : AllocationPlan stock) : Prop where
  /-- The one-swap dominance itself. -/
  swap : ∀ subStock ⊆ stock.units, ∀ served ∈ plan.wouldServe subStock,
    ∀ unserved ∈ stock.serves, unserved ∉ plan.wouldServe subStock →
      praxis.Prefers agent time (↑(plan.wouldServe subStock))
        (insert unserved
          ((↑(plan.wouldServe subStock) : Set praxis.End) \ {served}))

/-- **Served in order of urgency** — nothing serviceable and more
urgent is passed over for something less urgent.

Say the good can serve an end. Say that end is more urgent than
something the agent WOULD serve. Then he would serve it too. Like
`SwapDominant`, it is subjunctive throughout. It is asserted of one
given plan.

This is the premise of MISES's route to the law
(`Apodictic.Mises.ladder_from_order`). `SwapDominant` is the premise
of Rothbard's. The two are not equivalent:

- Rothbard's premises entail this one, given asymmetry
  (`Apodictic.Contrast.rothbard_entails_servedInOrder`).
- This one does not entail his
  (`Apodictic.Model.servedInOrder_not_entail_swapDominant`).

As reconstructed here, Mises's route asks less of the allocation than
Rothbard's premises taken together: they entail it, given asymmetry,
and it does not entail them. It asks more of the value scale: any two
ends the good can serve are ranked (`Stock.ComparableServiceable`),
which Rothbard's route never needs.

Source: Mises, *Human Action*, ch. VII, §1: "If the supply available
increases from n–1 units to n units, the increment can be employed
only for the removal of a want which is less urgent or less painful
than the least urgent or least painful among all those wants which
could be removed by means of the supply n–1". Then the bridge
sentence the derivation turns on: "It is nothing else than the
reverse of the statement that what satisfies more is preferred to
what gives smaller satisfaction." Compare Mises ch. IV, §2. There the
agreement of action with the value scale holds by interpretation. It
constrains nothing: "Every action is
always in perfect agreement with the scale of values or wants because
these scales are nothing but an instrument for the interpretation of a
man's acting." Rothbard states the doctrine in the same family:
"action uses scarce means to satisfy the most urgent of the not yet
satisfied wants" (*MES* p. 24).

Status: our-reconstruction. Mises argues for the law by a dilemma
about whether action terminates: either there are intermediate stages
before the state in which no further action is possible, or there are
not. He does not argue from a stated ordering premise. This claim is
what that argument needs to get from the dilemma to the law, and does
not supply. The dilemma is machine-checked NOT to deliver it
(`Apodictic.Model.recurs_does_not_deliver_ladder`). Mises also refutes
the second horn, that there could be only one action. That refutation
does not go through on the bare claim that there is action
(`Apodictic.Mises.ActionOccurs`;
`Apodictic.Model.existence_does_not_refute_second_horn`).

The warrant problem is not Rothbard's alone. Mises has it too. He
restricts value scales exactly as Rothbard does: "These scales have no
independent existence apart from the actual behavior of individuals"
(ch. IV, §2). Then, in ch. VII, §1, he holds the openly counterfactual
definition licit: "We do not transcend the sphere of praxeological
reasoning in establishing the following definition". He gives a
reason: "In order to attain this knowledge we do not need any
physiological or psychological experience, knowledge, or reasoning. It
follows necessarily from our assumptions that people act (choose) and
that in the first case acting man has n units of a homogeneous supply
and in the second case n–1 units." The reason takes the n–1 case as
an assumption. It does not say what act would show the choice he would
make there. And it is given for the definition, not for this claim.
The only warrant Rothbard's page leaves room for is circular. Mises
assumes the counterfactual case. Neither warrants his counterfactual premise.

Does not say:

1. Anything about bundles. That the served bundle beats each one-swap
   rival is `SwapDominant`. That is a different claim, of a different
   shape.
2. That the ends a good can serve are comparable. That is the
   situational condition `Stock.ComparableServiceable`. The route that
   uses this claim needs it separately.
3. Anything about actual action. No bridge from an act to a
   preference is part of this claim.
4. Anything about units not on hand. It speaks of
   `subStock ⊆ stock.units`, the same region `SwapDominant` speaks of. -/
structure ServedInOrder {praxis : ActionFrame} {agent : praxis.Agent}
    {time : praxis.Time} {stock : Stock praxis agent time}
    (plan : AllocationPlan stock) : Prop where
  /-- The ordering itself. -/
  inOrder : ∀ subStock ⊆ stock.units, ∀ served ∈ plan.wouldServe subStock,
    ∀ better ∈ stock.serves,
      praxis.PrefersEnd agent time better served →
        better ∈ plan.wouldServe subStock

/-- **Asymmetry of preference** — if one bundle is preferred to
another, the other is not preferred to the first.

This is the "strict" reading of `Prefers`.
`Apodictic.Contrast.rothbard_entails_servedInOrder` argues by
contradiction from a preference running both ways. Without asymmetry
there is no contradiction to draw. `Apodictic.no_rival_swap_dominant`
spends it the same way. So do the loan theorems
`Apodictic.PureInterest.no_loan_at_zero_rate` and
`Apodictic.PureInterest.no_loan_at_nonpositive_rate`.
`Apodictic.PureInterest.struck_rate_positive` uses it only by passing
it to `Apodictic.PureInterest.no_loan_at_nonpositive_rate`, which its
proof applies. `Apodictic.PureInterest.buysMore_of_unrestricted` uses
it to rule out a bundle preferred to itself.

Source: Mises, *Human Action*, ch. II, §2: "The idea that A could at
the same time be non-A or that to prefer A to B could at the same time
be to prefer B to A is simply inconceivable and absurd to a human
mind." Rothbard's value scales are built from acts of choice, and one
act cannot demonstrate a preference in both directions. But that is an
argument from the bridge (demonstrated preference), not a statement of
his. And the bridge as stated here (`DemonstratedPreference`, of one
trade) yields a preference in one direction only. Nozick's
reconstruction (1977) treats it explicitly. That is a critic's
formalization, not the tradition's own words.

Status: explicit-in-tradition. Mises states it as a law of thought, of
preference at one time.

Does not say: not transitivity. Not totality. Not comparability of
any particular pair. It is asserted of one agent at one time. It is
asserted of the bundle-level relation. The end-level case follows from
it, since `PrefersEnd` is `Prefers` on singletons. -/
structure AsymmetricPreference (praxis : ActionFrame) (agent : praxis.Agent)
    (time : praxis.Time) : Prop where
  /-- The asymmetry itself. -/
  asym : ∀ X Y : Set praxis.End,
    praxis.Prefers agent time X Y → ¬ praxis.Prefers agent time Y X

/-- **Acts in order of urgency** — nothing serviceable and more
urgent is passed over for something less urgent, in what the agent
ACTUALLY does with the stock he holds.

Say the agent serves an end. Say he prefers to it another end he
believes the good can serve. Then he serves that end too. This is the
actual-action twin of `ServedInOrder`. That claim is subjunctive: it
is asserted of a plan over sub-stocks the agent may not hold. This one
is asserted of one allocation of one stock at one time. The TEMPORAL
reading of the law (`Apodictic.Temporal`) spends it in place of a
standing plan.

Source: Rothbard, *MES*, ch. 1, §5.B, p. 24, in the passage that
narrates the acquisition of horses one by one: "The first horse will
fulfill the most urgent wants that a horse can serve; this follows
from the universal fact that action uses scarce means to satisfy the
most urgent of the not yet satisfied wants". Mises, *Human Action*,
ch. IV, §2, states the same agreement and gives its ground: "Every
action is always in perfect agreement with the scale of values or
wants because these scales are nothing but an instrument for the
interpretation of a man's acting."

Status: our-reconstruction. The words are Rothbard's. The claim is
not quite his. Both authors deny that a value scale exists apart from
the action it is read from. Mises: "The scale of value manifests
itself only in real acting; it can be discerned only from the
observation of real acting. It is therefore impermissible to contrast
it with real acting and to use it as a yardstick for the appraisal of
real actions" (ch. V, §4). Rothbard: "praxeology may deal with
utilities only as deduced from the concrete actions of human beings"
(p. 882). On their account the sentence holds of every act by
interpretation. No act could contradict it. Here `PrefersEnd` is a
ranking kept distinct from the allocation. So the claim constrains the
act. Take an act that serves a lesser end while passing over a
preferred end he believes the good can serve. That act refutes it.
Only the ordering half of Rothbard's sentence is taken. Its "scarce
means" half is not.

Does not say:

1. Anything about sub-stocks the agent does not hold, or about any
   other time. In particular, nothing about how this allocation
   relates to one made at another time with a different stock. That
   relation, if any, is a theorem's to state and pay for.
2. That action reveals preference. This claim runs from the ranking to
   the act. The bridge from an act to a preference
   (`DemonstratedPreference`) is stated of trades only. Allocations
   are not trades. A bridge that read the ranking off the act would
   make this claim hold by construction. That is the authors' reading
   above.
3. That the ends a good can serve are comparable
   (`Stock.ComparableServiceable`). Nor anything about the order
   between two ends both served.
4. That the scale at this time bears on the scale at any other
   (constancy). Mises denies it: "value judgments are not immutable"
   (ch. V, §4). The library does not assert it as a claim. As a
   condition it appears once, for one pair of holdings in one trade
   (`Trade.RankingHolds`). Where the temporal reading would need it,
   the library instead builds a frame in which the ladder fails on the
   later scale (`Apodictic.Model.later_judged_ladder_fails`).
5. How much is served. Not that every unit is used. Not that as many
   ends are served as the stock allows. An agent who serves nothing
   satisfies it.
6. Anything about ends the agent does not believe the good can serve.
   Passing those over is a matter of belief, not of this claim. -/
structure ActsInOrder {praxis : ActionFrame} {agent : praxis.Agent}
    {time : praxis.Time} {stock : Stock praxis agent time}
    (allocation : Allocation stock) : Prop where
  /-- The ordering itself. -/
  inOrder : ∀ served ∈ allocation.served, ∀ better ∈ stock.serves,
    praxis.PrefersEnd agent time better served →
      better ∈ allocation.served


/-- **Demonstrated preference, in exchange** — the agent of a trade
prefers the holding he chose to what refusing would have left him
with. He prefers it at the time of trading. The holding he chose is
the set of ends its goods serve, by his beliefs at that time.

This is the bridge from what an agent DOES to the ranking `Prefers`.
The vocabulary otherwise keeps the two apart. It is asserted of the
trade handed to a theorem, not of every trade.

Source: Rothbard, *MES*, p. 307: "Any action demonstrates choice based
on preference: preference for one alternative over others." p. 85, of
exchange: "both people make it because they expect that it will
benefit them; otherwise they would not have agreed to the exchange."
p. 260: "We deduce the existence of a specific value scale on the
basis of the real act". *MES* p. 882, n. 8 reports that Rothbard
named the doctrine "demonstrated preference" elsewhere: in "Toward a
Reconstruction of Utility and Welfare Economics" (1956), pp. 224 ff.

Status: explicit-in-tradition as doctrine; our-reconstruction as a
claim. For Rothbard the scale is DEDUCED from the act (p. 260). So the
sentence cannot fail: it defines what the scale says. Here `Prefers`
exists apart from the act. So the claim constrains it. A trade made
against the agent's own ranking at that moment refutes it. A slip can
be such a trade. So can a compulsion he would disown.

Does not say:

1. That the agent is better off afterwards. The comparison is made
   with his beliefs and his scale AT THE TRADE. It does not touch what
   the holding does for him later, or how he ranks it later
   (`Trade.BeliefsHold`, `Trade.RankingHolds`).
2. Anything about the two goods alone. It ranks whole holdings. The
   descent to "Y over X" is a theorem's to pay for
   (`Trade.SeparableFromRest`, `Trade.KeptServesOtherEnds`).
3. That the trade was voluntary. Under a threat the claim still holds:
   the victim prefers handing over to what refusing would cost. It
   then demonstrates nothing about the goods. `Trade.Voluntary` is what
   makes `refusal` the old holding.
4. Anything about other acts, other agents, or other times. It does
   not say that every act demonstrates preference. -/
structure DemonstratedPreference {praxis : ActionFrame}
    (trade : Trade praxis) : Prop where
  /-- The chosen holding over the refused alternative, at the trade. -/
  demonstrates : praxis.Prefers trade.agent trade.time
    (trade.after trade.time) trade.refusal

/-- **Time preference** — of two ends that are the same satisfaction,
the agent, at the time `now`, prefers the one attained sooner. This holds
provided the sooner one is not already past.

Source: Rothbard, *MES*, ch. 1, p. 15: "A fundamental and constant
truth about human action is that man prefers his end to be achieved in
the shortest possible time. Given the specific satisfaction, the
sooner it arrives, the better." / "This is the universal fact of time
preference." Mises, *Human Action*, ch. XVIII, §2: "Satisfaction of a
want in the nearer future is, other things being equal, preferred to
that in the farther distant future." / "Time preference is a
categorial requisite of human action."

Status: explicit-in-tradition as doctrine; our-reconstruction as a
claim. Rothbard fixes "the same satisfaction" by the satisfaction it
gives. Ice in summer and ice in winter "are not the same, but
different goods" (*MES* pp. 15–16, n. 15). Read that way, the sentence's
negative half, that the later is not preferred to the sooner, cannot fail: whatever is preferred later was a different good. Mises
sets ice aside on another ground, as "the case of perishable goods".
Winter ice is "a good that loses its specific usefulness even if not
consumed". Summer ice is "another good which requires a different
process of production" (*Human Action*, ch. XVIII, §2). Neither is a
fact about the ranking. Here
`SameSatisfaction` is supplied apart from `Prefers`. So the claim
constrains the ranking. An agent who prefers the same satisfaction
later refutes it. Rothbard's reading is built as the
rejected encoding (`Apodictic.TimePreference.valuation_reading_is_free`).
Carried by `Apodictic.TimePreference.less_durable_preferred` and by
the interest theorems in `Apodictic.PureInterest`.

Does not say:

1. Anything about ends that are not the same satisfaction. "Other
   things being equal" is carried whole by `SameSatisfaction`. A
   perishable good gives a pair that is not the same satisfaction. So
   do two enjoyments that cannot be had together (Mises's Carmen and
   Hamlet). So does unequal certainty of getting it. The claim is
   silent on each.
2. Anything about bundles. Preferring a sooner bundle needs
   `DatedFrame.LiftsOverRest`. Where, and only where, anticipation is
   shown apart from the choice it explains, it gives a bundle. Each
   end has one date (`attained`). So looking forward to a pleasure,
   from now until it comes, is an end of its own, and the later option
   is the looking forward with the pleasure. That is the literature's own account:
   savouring is "positive utility derived from anticipation of future
   consumption" (Loewenstein, *Economic Journal* 1987, p. 667).
   Anticipation inferred from the choice to wait is the valuation
   reading again.
3. Anything about ends already past at `now`.
4. That `Before` is transitive, irreflexive or total. The claim uses
   "sooner" only as a label on the pair.
5. How MUCH sooner is better. No rate, no discounting.
6. That the preference shows in any act. That bridge is
   `DemonstratedTimePreference`, of one act. -/
structure TimePreference (praxis : DatedFrame) (agent : praxis.Agent)
    (now : praxis.Time) : Prop where
  /-- The sooner of two same satisfactions is preferred. -/
  sooner : ∀ soon late : praxis.End,
    praxis.SameSatisfaction agent soon late →
    praxis.Before (praxis.attained soon) (praxis.attained late) →
    ¬ praxis.Before (praxis.attained soon) now →
    praxis.PrefersEnd agent now soon late

/-- **Demonstrated time preference** — an act that takes a
satisfaction and forgoes the same satisfaction later shows that
the agent prefers the sooner, at the time of acting.

This is the bridge from an act to the ranking, for acts across dates.
`DemonstratedPreference` is that bridge for trades. It is asserted of
the act handed to a theorem, not of every act.

Source: Mises, *Human Action*, ch. XVIII, §2: "He who consumes a
nonperishable good instead of postponing consumption for an indefinite
later moment thereby reveals a higher valuation of present
satisfaction". Rothbard, *MES*, p. 307: "Any action demonstrates choice
based on preference: preference for one alternative over others."

Status: explicit-in-tradition. Mises states it, in the same paragraph
as his regress. It is carried by
`Apodictic.TimePreference.consumption_reveals`. Mises's regress
(`Apodictic.TimePreference.regress`) does not carry it: the regress
needs only `NoConsumingWithoutPreference`, which this claim gives.

Does not say:

1. Anything about acts that forgo something other than the same
   satisfaction later. "Nonperishable" is carried by
   `SameSatisfaction`.
2. That the chosen satisfaction is present, rather than merely sooner.
3. Anything about other acts or other times. -/
structure DemonstratedTimePreference {praxis : DatedFrame}
    (act : Action praxis.toActionFrame) : Prop where
  /-- The act ranks what it took above the same satisfaction later. -/
  demonstrates : ∀ later ∈ act.forgone,
    praxis.SameSatisfaction act.agent act.chosen later →
    praxis.Before (praxis.attained act.chosen) (praxis.attained later) →
    praxis.PrefersEnd act.agent act.time act.chosen later

/-- **No consuming without a preference** — an act that takes a
satisfaction and forgoes the same satisfaction later is not the act of
an agent who, at the time of acting, lacks a preference for the sooner.

The weak form of `DemonstratedTimePreference`: that claim says the act
shows the preference; this one says only that the act refutes its
absence. Asserted of the act handed to a theorem, not of every act.

Source: Mises, *Human Action*, ch. XVIII, §2: "If he were not to prefer
satisfaction in a nearer period of the future to that in a remoter
period, he would never consume and so satisfy wants." Rothbard, *MES*,
p. 51: "If man, other things being equal, did not prefer satisfaction
in the present to satisfaction in the future, he would never consume".

Status: explicit-in-tradition. Both authors word the regress's first
step this way round, from the absence of the preference to not
consuming. Stated of one act at its own date is our-reconstruction:
both sentences say "never", of a whole course of conduct.

Does not say:

1. That the agent prefers the sooner. Getting the preference from the
   refutation of its absence needs excluded middle for that preference,
   which the library does not assume.
2. Anything about acts that forgo something other than the same
   satisfaction later.
3. That the chosen satisfaction is present, rather than merely sooner.
4. Anything about other acts or other times. "Never" is not in it: that
   a man without the preference would consume at no date is what the
   regress is for. -/
structure NoConsumingWithoutPreference {praxis : DatedFrame}
    (act : Action praxis.toActionFrame) : Prop where
  /-- The act refutes "no preference for what it took over the same
  satisfaction later". -/
  refutes : ∀ later ∈ act.forgone,
    praxis.SameSatisfaction act.agent act.chosen later →
    praxis.Before (praxis.attained act.chosen) (praxis.attained later) →
    ¬ ¬ praxis.PrefersEnd act.agent act.time act.chosen later

/-- **Appraisal from the past, weak form** — nobody appraises a good as
a medium of exchange on a day unless that good changed hands, against
anything, on some earlier day.

It is asserted of one record of exchanges and one good. "Appraises as
a medium" is a belief that the good serves an onward end
(`MediumFrame.AppraisesAsMedium`). So the claim is about what any
prospective acquirer or holder can believe. It is not only about
acquirers.

Source: Mises, *Human Action*, ch. XVII, §4: "he who considers
acquiring or giving away money is, of course, first of all interested
in its future purchasing power and the future structure of prices. But
he cannot form a judgment about the future purchasing power of money
otherwise than by looking at its configuration in the immediate past."
Ch. XVII, §8: "A medium of exchange without a past is unthinkable."
Ch. XVII, §1: "For all that is to be predicated of money is valid for
every medium of exchange." Rothbard, *MES* p. 275: "Demand for a good
as a medium of exchange must be predicated on a previously existing
array of prices in terms of other goods." Rothbard, *Power and Market*
(*MES* ed. p. 1021): a money must be one that "can be exchanged for a
previously existing money".

Status: explicit-in-tradition as doctrine; the weak form is
our-reconstruction. Mises states the premise exclusively. The
judgment rests on the good's own price, from the immediate past, and
on nothing else. This form keeps only that an exchange of the good
came first. That exchange may be on any earlier day, and against any
good, money included.

Does not say:

1. That the earlier exchange was on the immediately preceding day.
2. That the appraisal rests on that exchange, or on that exchange
   alone. Nor that pledges, edicts or cross rates play no part.
   The vocabulary has no relation for "rests on". See
   `History.OwnPastPrice`.
3. That the earlier exchange was barter (`History.FormedInBarter`).
4. That the earlier acquirer wanted the good for itself, for an end
   other than passing it on. From further conditions, the regression
   theorem's positive form derives something weaker: someone, on some
   earlier day, acquired it so
   (`Apodictic.Regression.direct_acquisition_before`).
5. Anything about day 0. That nobody appraises the good as a medium on
   the first day of the record is a separate condition,
   `History.BeginsBeforeMedium`. It is the termination Mises asserts.
6. That the record is complete. The claim is asserted of the record it
   is handed. Say an earlier exchange happened but is missing from
   that record. Then the claim cannot use that exchange. -/
structure AppraisalFromPast {praxis : MediumFrame} (history : History praxis)
    (m : praxis.Means) : Prop where
  /-- An appraisal as a medium on day `n + 1` has an exchange of the
  good on some day up to `n` behind it. -/
  fromPast : ∀ n agent,
    praxis.AppraisesAsMedium agent (history.date (n + 1)) m →
      ∃ k ≤ n, history.ExchangedOn k m

/-- **Two partial demands** — every end is either one reached by
passing the good `m` on, or not. That is, the demand for a medium
of exchange divides without remainder into the two demands Mises names.

It is asserted of one frame and one good. Its content is excluded
middle for the one predicate `Onward m`: each end is onward for `m`
or is not. Classical logic would grant that for free. The theorems
that need the split are proved constructively and do not assume it,
and the vocabulary cannot decide it. So where a theorem
needs the split, the split is this claim.

Source: Mises, *Human Action*, ch. XVII, §4: "Thus the demand for a
medium of exchange is the composite of two partial demands: the demand
displayed by the intention to use it in consumption and production and
that displayed by the intention to use it as a medium of exchange."

Status: explicit-in-tradition as doctrine. The reading of "composite"
as an exhaustive sort of ends is our-reconstruction.

Does not say:

1. That the non-onward part is consumption or production. Mises names
   them. This claim leaves the sort "not onward". The narrow reading
   is the separate condition `History.OtherEmploymentsNarrow`.
2. That the two demands add up, or have sizes at all. No quantities.
3. That an agent can tell which kind an end is. Nor that the sort can
   be computed. It says each end IS one or the other.
4. That excluded middle holds for any other predicate. -/
structure TwoPartialDemands (praxis : MediumFrame) (m : praxis.Means) :
    Prop where
  /-- Each end is onward for `m`, or it is not. -/
  sorted : ∀ e, praxis.Onward m e ∨ ¬ praxis.Onward m e

/-- **More money is preferred when it is spent** — take two sums of
money, the one part of the other. Say both are free to hold, and they
would buy different ends. Take `spend`, the date the agent would spend
them. At that date he prefers what the larger would buy to what the smaller
would buy.

It is asserted of one plan for one stock. It is asserted only of sums
whose every unit is money and which cost nothing to hold. It is
subjunctive, like the plans it is asserted of: it speaks of sums the
agent may not hold. The plan says what he WOULD buy with a sum. He
would buy it at `spend`, by his valuations then. The claim ranks the
purchase there. Two further things are conditions, each on the
theorem that needs it:

- That he ranks it so at `now` too is the condition `RankedAlikeNowOf`.
- That a sum would buy other ends than each of its strict parts is
  the condition `BuysMoreThanItsParts`. The claim itself applies only
  where the two sums differ in what they buy.

Source: Rothbard, *MES* p. 379: "[T]o both present money and future
money there applies the general rule that more of a good will have
greater utility than less of it." Mises, *Human Action*, ch. VII, §1:
"what satisfies more is preferred to what gives smaller satisfaction".

Status: explicit-in-tradition as doctrine; the narrow form is
our-reconstruction. Rothbard states a general rule, of every good.
Known cases refute it as stated:

- A holding taxed at more than its whole value makes more of a good
  worse than less. So, at small scale, does any storage or custody
  cost.
- A sum beyond anything the agent would spend or hold it on would
  buy nothing more.
- Take a man whose valuations change between now and the spending. He
  now prefers less cash at hand, because of what he would buy with it
  later (`Apodictic.Model.Impulse`).

So the claim is cut to money, to sums free to hold, to purchases that
differ, and to the date of spending. The claim speaks only of such
sums, at the date of spending. A theorem that applies it to a sum in
hand takes the rest as named conditions on that sum: that every unit
is money (`MoneyFrame.Money`), that every part of it is free to hold
(`FreeToHoldWithin`), that it would buy other ends than each of its
strict parts (`BuysMoreThanItsParts`), and that the ranking at `spend`
holds now (`RankedAlikeNowOf`). Carried by `Apodictic.PureInterest.present_sum_preferred_to_less`
and the loan theorems built on it.

Does not say:

1. Anything about his valuations at any date but `spend`. That they
   agree with his valuations now is a condition, not the claim.
2. That every sum in the plan is spent at the one date `spend`, or
   which date that is. `spend` is supplied with the plan.
3. That an extra unit would always buy something else.
4. Anything of goods that are not money, or of sums that cost
   something to hold.
5. How much more is preferred. No rate.
6. Anything of two sums neither of which is part of the other. That two
   sums of the same size would buy the same is the condition
   `AllocationPlan.Homogeneous`.
7. That the agent's preferences chain. Transitivity is the condition
   `ActionFrame.TransitiveOn`, for three given bundles only.
8. Anything about acts. It ranks what sums would buy. The bridge to a
   trade is `DemonstratedPreference`. -/
structure MoreMoneyPreferredWhenSpent {praxis : MoneyFrame}
    {agent : praxis.Agent} {now : praxis.Time}
    {stock : Stock praxis.toActionFrame agent now}
    (plan : AllocationPlan stock) (spend : praxis.Time) : Prop where
  /-- The larger of two sums, one part of the other, where they would
  buy different ends, ranked at the date of spending. -/
  more : ∀ fewer more : Finset praxis.Means, fewer ⊂ more →
    more ⊆ stock.units → (∀ unit ∈ more, praxis.Money unit) →
    praxis.FreeToHold agent now fewer → praxis.FreeToHold agent now more →
    plan.wouldServe more ≠ plan.wouldServe fewer →
      praxis.Prefers agent spend ↑(plan.wouldServe more) ↑(plan.wouldServe fewer)

end Apodictic
