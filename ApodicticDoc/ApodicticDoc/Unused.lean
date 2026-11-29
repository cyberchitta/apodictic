import VersoManual
import Apodictic

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open Apodictic

set_option pp.rawOnError true
set_option verso.code.warnLineLength 0

#doc (Manual) "That people act" =>
%%%
tag := "unused-claims"
%%%


Terms such as library, claim, condition and frame are explained under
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
of any action: "Any action demonstrates choice based on preference"
(*MES* p. 307). Here it is asserted only of the trades a theorem names. So the claim does not say that every act demonstrates
preference. Theorems in three parts carry it. Each names, in its own statement,
every trade it asserts it of:

- *Exchange* (`MutualBenefit.reverse_valuations` and the other exchange
  theorems).
- *The regression theorem* (`Regression.indirect_ranks_onward_ends`).
- *Interest* (`PureInterest.struck_rate_positive`).

Action itself is a definition here (`Action`). Some theorems use it,
as below. No derivation of the law of marginal utility does. The law
is quoted under {ref "horses"}[The horses]. Each author's argument for the law is
here called a route (see {ref "marginal-utility"}[Marginal utility]). On each route,
the claim the law needs is about a plan: what the man would do with
every part of his stock, settled in advance. It is not about anything
he does. The case is made under {ref "finding"}[The finding].

Mises states the law as a ladder, from a supply of n–1 units to n.
Besides the two routes, the library has a reading that takes that
ladder as a history. It uses no plan. In
place of a plan it takes a claim about what the man does
(`ActsInOrder`). That claim is stated of an allocation: what he serves
with the stock he holds (see {ref "vocabulary"}[The vocabulary]). It
is not stated of an action. So this reading does not use `Action`
either. That reading gives no route to the law (see
{ref "ladder-history"}[The ladder as a history]).

Other theorems do take an action. Outside the small frames, five do,
all under {ref "time-preference"}[Time preference]. Each carries a
claim stated of that action. Two examples:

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
and asserts it nowhere. No claim in `Praxeology.lean` states it, so it
is not one of the claims under {ref "claims"}[The claims] either. One
theorem takes it as a named hypothesis and refutes the second horn
with it (`Mises.recurs_refutes_second_horn`).

The statement that two distinct actions occur is neither a claim nor
a condition. It is taken as a named hypothesis, as claims and
conditions are. But it is not offered as a fact about one case, as a
condition is: it is what Mises's step needs. It is a candidate for the
claims, named so that it can be audited. Whether the tradition
licenses it is left open here.

{docstring Apodictic.Action}
