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
  would serve, and put in any end it leaves out that he believes the
  good could serve. The claim says he prefers what the plan would
  serve to what the swap leaves him.

The findings:

- The swap takes one end out of a bundle and puts another in. Forming
  "this bundle, minus this end" hides a premise: that two ends can be
  told apart in the first place (`DecidableEq praxis.End`). Classical
  logic would grant that for free, by assuming every question has a
  yes-or-no answer. The proofs refuse classical logic. So the premise
  had to be stated, and that is how it came to light (see
  {ref "manifest"}[The manifest]).
- The claim that people act splits into three. There is a definition
  (`Action`). It asserts nothing. There is an existence statement, from
  Mises's argument (`Mises.ActionOccurs`; see
  {ref "mises-route"}[Mises's route]). It says only that some action
  occurs. It says nothing about what anyone prefers. And there is a
  bridge from an act to a preference (`DemonstratedPreference`). It
  says that, at a trade, the man prefers the holding he chose to what
  refusing would have left him with. Of the three, only the bridge could do deductive
  work. The law of marginal utility never needs it. Three parts need
  it: *Exchange*, *The regression theorem* and *Interest*. Rothbard
  states it of any action. Each time it enters here, it is stated of
  one trade (see {ref "claims"}[The claims]). *Time preference* needs
  a second bridge, for acts across dates (`DemonstratedTimePreference`).
  Two theorems there carry it. One draws the preference from an act
  (`consumption_reveals`). The other (`noConsuming_of_demonstrated`)
  shows that this bridge gives a weaker one
  (`NoConsumingWithoutPreference`). Mises's regress, in the same part,
  needs only that weaker bridge. That is the next finding.
- Mises gives two links between consuming and preferring, in one
  section. The first: without a preference for the sooner, "he would
  never consume". Turned round, an act of consuming refutes his having
  no preference. The second says more: consuming "reveals" the
  preference itself. Stated, as here, of one act at its own date, the
  two say the same only with excluded middle. That is the assumption
  that every statement is true or false: the classical logic of the
  first finding on this page. Here it is the assumption that, at the
  date of the act, he either prefers the sooner satisfaction or does
  not. Given that, refuting "no preference" yields the preference. The
  proofs refuse excluded middle. So the two links are two
  claims: the first is `NoConsumingWithoutPreference`, the second
  `DemonstratedTimePreference`. The second gives the first: an act
  that shows the preference cannot be the act of a man without it. So
  the first is the weaker. His regress, the argument that action is
  impossible without time preference, needs only the first. The first
  claim keeps one act of his "would never consume", at its own date.
  That form is ours, not his: his "never" is of a whole course of
  conduct. That the regress needs only the first is argued under
  {ref "time-preference"}[Time preference].
- The ladder is the law of marginal utility built upward: one horse, then a second, then
  a third. Read as a history, it is about what the man served as his
  stock grew (see {ref "ladder-history"}[The ladder as a history]).
  That reading uses a claim about what a man actually does
  (`ActsInOrder`). That claim is none of the bridges named above
  (`DemonstratedPreference`, `DemonstratedTimePreference`,
  `NoConsumingWithoutPreference`). Each of those runs from an act to
  his ranking. This one runs from his
  ranking to his act. It says nothing about what an act shows he
  prefers. So tying the ranking to what he does here takes a
  separate claim in each direction.
- One finding became a rule of method. Take a claim about *every*
  structure of a given shape: say, every plan the man might have. A
  plan is only a rule saying which ends each set of units would serve.
  So from any one plan you can define a neighbour: the same plan,
  changed by one swap at one set of units. Such a neighbour can break
  the claim. So a claim of that form is refutable by construction. The
  rule: never assert one. Make the claim about the one plan the
  theorem actually receives. Then the construction of a neighbour is
  harmless. Better: it turns into a result. The theorem
  `no_rival_swap_dominant`, shown under {ref "theorems"}[The theorems],
  says that, if preference is asymmetric, the neighbour cannot also
  satisfy swap dominance (`SwapDominant`). Two plans satisfying it cannot differ by a single
  swap at some set of units. The theorem takes one more claim:
  preference is asymmetric (`AsymmetricPreference`, one of
  {ref "claims"}[The claims]). If he prefers one bundle to another, he
  does not prefer the second to the first. Rothbard writes as though
  the man's value scale were simply given: "the" marginal unit, "the"
  least urgent want (*MES* pp. 24–27). He never argues that there is
  only one. Here what stands in for that scale is the plan, held to
  swap dominance. What is proved is narrower:
  no rival plan that, at some set of units, is one swap from his also
  satisfies swap dominance. The theorem says nothing of a rival plan
  that is never a single swap from his, at any set of units.
