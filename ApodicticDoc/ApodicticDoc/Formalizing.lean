import VersoManual
import Apodictic

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open Apodictic

set_option pp.rawOnError true
set_option verso.code.warnLineLength 0

#doc (Manual) "Findings about the formalizing" =>
%%%
file := "Findings-about-the-formalizing"
tag := "formalizing-findings"
%%%

Terms such as library, claim and condition are explained under
{ref "reading"}[How to read it].

These findings are about the formalizing, not the doctrine. Each bears
on more than one part, or on the method itself. Several first came up
in the law of marginal utility (see
{ref "marginal-utility"}[Marginal utility]). That law is about a man
who holds a stock of one good, such as horses. His units are the
horses. Each author gives one verbal argument for the law. Here these
are called routes: Rothbard's and Mises's. A want and an end are the
same thing (`End`). A bundle is a set of ends.

Two pieces of the library, from that law, recur below. They are set out under {ref "horses"}[The horses] and
{ref "finding"}[The finding].

- The plan (`AllocationPlan`): for any set of units the man might
  have, which ends he would serve with them.
- Swap dominance (`SwapDominant`), the one claim the law needs on
  Rothbard's route. Take any set of his units, and the ends the plan
  would serve with it. Make any single swap: take out any end the plan
  would serve, and put in any end the plan leaves out. The end put in
  must be one he believes the good could serve. The claim says he
  prefers what the plan would serve to what the swap leaves him.

The findings:

- The swap takes one end out of a bundle and puts another in.
  Reasoning from it hides a premise: that two ends can be told apart
  (`DecidableEq praxis.End`). That is, for any two ends, whether they
  are the same end can be decided. Swap dominance ranks bundles. On
  Rothbard's route, the law's proofs rest on one theorem
  (`served_over_unserved`). From a swap, given independence of uses
  (`IndependentUses`), it gets a preference between the two ends
  swapped. It uses a lemma (`insert_sdiff_self_of_mem`): taking an end
  out of a bundle and putting it straight back leaves the bundle as it
  was. That lemma needs the premise. So does the control on Mises's
  route (`Mises.ladder_holds`), through its own copy of that lemma
  (`Mises.insert_sdiff_self_of_mem'`). Classical logic
  would grant the premise for free, by assuming every question has a
  yes-or-no answer. The proofs refuse classical logic: no theorem outside the
  small frames uses Lean's classical axiom (`Classical.choice`; see
  {ref "reading"}[How to read it]). So the premise had to be stated,
  and that is how it came to light (see
  {ref "manifest"}[The manifest]).
- The claim that people act splits into three. There is a definition
  (`Action`). It asserts nothing. There is an existence statement, from
  Mises's argument (`Mises.ActionOccurs`; see
  {ref "mises-route"}[Mises's route]). It says only that some action
  occurs. It says nothing about what anyone prefers. And there is a
  bridge from an act to a preference (`DemonstratedPreference`). It
  says that, at a trade, the man prefers the holding he chose to what
  refusing would have left him with. Of the three, only the bridge
  says what anyone prefers. Rothbard states it of any action. Here it
  is stated only of the one trade a theorem is handed (see
  {ref "claims"}[The claims]). So it does not say that every act
  demonstrates preference. The law of marginal utility never needs it:
  the law's theorems take no trade, and are proved without it. Three
  parts need it: {ref "exchange"}[Exchange],
  {ref "regression"}[The regression theorem] and
  {ref "interest"}[Interest]. Where
  {ref "time-preference"}[Time preference] reads a preference off what
  a man does, its theorems take an act (`Action`), not a trade. So the
  bridge for trades does not reach them. They need a second bridge,
  for acts across dates (`DemonstratedTimePreference`).
  Two theorems there carry it. One draws the preference from an act
  (`consumption_reveals`). The other (`noConsuming_of_demonstrated`)
  shows that this bridge gives a weaker one
  (`NoConsumingWithoutPreference`). Mises's regress, in the same part,
  is his argument that action is impossible without time preference.
  It needs only that weaker bridge. That is the next finding.
- Mises gives two links between consuming and preferring, in one
  section. The first: without a preference for the sooner, "he would
  never consume". Turned round, an act of consuming refutes his having
  no preference. The second says more: consuming "reveals" the
  preference itself. Here each is stated of one act at its own date.
  The first is `NoConsumingWithoutPreference`, the second
  `DemonstratedTimePreference`. The second gives the first
  (`noConsuming_of_demonstrated`): an act that shows the preference
  cannot be the act of a man without it. The first gives the second
  only with excluded middle (`demonstrated_of_noConsuming_of_decided`).
  Excluded middle is the assumption that every statement is true or
  false: the classical logic of the first finding on this page. Here
  it is the assumption that, at the date of the act, he either prefers
  the sooner satisfaction or does not. Given that, refuting "no
  preference" yields the preference. The proofs refuse excluded
  middle. So the two links stay two claims, and the first is the
  weaker. His regress needs only the first. That is argued under
  {ref "time-preference"}[Time preference]. The first claim applies
  his "would never consume" to one act, at its own date. That form is
  ours, not his: his "never" is of a whole course of conduct.
- The ladder is the law of marginal utility built upward: one horse, then a second, then
  a third. Read as a history, it is about what the man served as his
  stock grew (see {ref "ladder-history"}[The ladder as a history]).
  That reading uses a claim about what a man actually does
  (`ActsInOrder`). That claim is none of the bridges named above
  (`DemonstratedPreference`, `DemonstratedTimePreference`,
  `NoConsumingWithoutPreference`). Each of those runs from an act to
  what he prefers. This one runs the other way: from what he prefers
  to what he does. It says nothing about what an act shows he prefers.
  The library keeps what he prefers apart from what he does, and only
  a claim ties the two. The three bridges and this claim each run one
  way only. So tying what he prefers to what he does in both
  directions takes two separate claims, one each way.
- One finding became a rule of method. Never assert a claim of
  *every* structure of a given shape, such as every plan the man might
  have. Make the claim about the one plan the theorem actually
  receives. The reason is a construction. A plan is only a rule saying
  which ends each set of units would serve. So you can define a neighbour
  of a plan wherever, at some set of the units he holds, it would serve one end and
  leave out another he believes the good could serve. The neighbour is
  the same plan, with those two ends swapped at that set of units, as
  in swap dominance. Suppose swap dominance (`SwapDominant`)
  were asserted of every plan. Then it would hold of a plan and of its
  neighbour. Take the set of units where the two differ. His plan's
  swap dominance says he prefers his plan's ends there to the
  neighbour's. The neighbour's says the reverse, since swapping back
  gives his plan's ends. Asymmetry of preference rules out both
  (`AsymmetricPreference`, one of {ref "claims"}[The claims]). It
  says: if he prefers one bundle to another, he does not prefer the
  second to the first. So, given asymmetry, the claim about every plan
  can be refuted by construction. Asserted of one plan, swap dominance
  says nothing about the neighbour. So the construction refutes
  nothing. It gives a result instead: the theorem
  `no_rival_swap_dominant`, shown under {ref "theorems"}[The theorems].
  It takes two claims: asymmetry, and swap dominance of the man's
  plan. A
  rival here is any plan whose ends, at some one set of the units he
  holds, are the
  man's plan's ends with one swap made. At every other set of units it
  may differ from his plan in any way. The theorem says that no such
  rival also satisfies swap dominance.
  Rothbard writes as though
  the man's value scale were simply given: "the" marginal unit, "the"
  least urgent want (*MES* pp. 24–27). He never argues that there is
  only one. Here what stands in for that scale is the plan, held to
  swap dominance. What is proved is less than uniqueness, that is,
  less than "only one plan satisfies swap dominance". It rules out
  only the rivals just described. It is silent on every other rival.
  Say a rival makes two swaps at once at one set of units, and agrees
  with the man's plan everywhere else. The theorem does not rule that
  rival out.
