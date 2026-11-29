import VersoManual
import Apodictic

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open Apodictic

set_option pp.rawOnError true
set_option verso.code.warnLineLength 0

#doc (Manual) "Claims no theorem uses" =>
%%%
tag := "unused-claims"
%%%


Terms such as library, claim and frame are explained under
{ref "reading"}[How to read it].

One statement at the centre of the doctrine is carried by no theorem
here. It is that there is any action at all. The library writes it
down as a definition (`Mises.ActionOccurs`). A definition only names
the statement. It does not assume it true. No claim in
`Praxeology.lean` asserts it, and no theorem takes it as a hypothesis.
So it is not one of the claims under {ref "claims"}[The claims]. A
claim is added there only when some theorem first needs it.

The doctrine that people act splits into three here (see
{ref "formalizing-findings"}[Findings about the formalizing]). The existence statement
above is one of the three. The other two, demonstrated preference and
the definition of action, follow in turn.

Demonstrated preference in Rothbard's sense (`DemonstratedPreference`)
is the bridge from what a man actually does to what he prefers. It is
one of the claims under {ref "claims"}[The claims]. Rothbard states it
of any action. Here it is asserted only of the one trade a theorem is
handed. So the claim does not say that every act demonstrates
preference. Theorems in three parts carry it:

- *Exchange* (`MutualBenefit.reverse_valuations` and the other exchange
  theorems).
- *The regression theorem* (`Regression.indirect_ranks_onward_ends`).
- *Interest* (`PureInterest.struck_rate_positive`).

Action itself is a definition here (`Action`). No derivation of the
law of marginal utility uses it. The law is quoted under
{ref "horses"}[The horses]. Each author's argument for the law is
here called a route (see {ref "marginal-utility"}[Marginal utility]). On each route,
the claim the law needs is about a plan: what the man would do with
every part of his stock, settled in advance. It is not about anything
he does. The case is made under {ref "finding"}[The finding].

Other theorems do take an action. Five under
{ref "time-preference"}[Time preference] do, and each carries a claim
stated of that action. Two examples:

- `TimePreference.consumption_reveals` carries demonstrated time
  preference (`DemonstratedTimePreference`).
- `TimePreference.regress` carries its weak form
  (`NoConsumingWithoutPreference`).

The existence statement appears in one test: of Mises's dilemma. The
dilemma is his argument for the law, set out under
{ref "mises-route"}[Mises's route]. Its second horn is that there
could be only one action. Mises rejects that horn by appeal to the
existence statement. A frame with exactly one action
(`Model.Solitary`) tests the appeal. In that frame there is action,
and there is at most one action. So the existence statement cannot
rule out that there is only one action. What his step needs is that
action is plural: that two distinct actions occur
(`Mises.ActionRecurs`). The library names that too as a definition
and asserts it nowhere. One theorem takes it as a hypothesis and
refutes the second horn with it (`Mises.recurs_refutes_second_horn`).

{docstring Apodictic.Action}
