import VersoManual
import Apodictic

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open Apodictic

set_option pp.rawOnError true
set_option verso.code.warnLineLength 0

#doc (Manual) "The vocabulary" =>
%%%
tag := "vocabulary"
%%%

Reference. These are the definitions the document's statements are
written in. Nothing in the chapters before this one depends on having
read them.

Terms such as library, claim, condition and frame are explained under
{ref "reading"}[How to read it]. What the audit turned up, its findings, is
under {ref "finding"}[The finding],
{ref "other-findings"}[The other findings] and
{ref "formalizing-findings"}[Findings about the formalizing].

The basic vocabulary is deliberately bare. Preference is just a
relation. It is not assumed transitive. It is not assumed to rank
every pair. Time is not assumed ordered. Properties get added when a
theorem forces them. So far one has been added as a claim: asymmetry
(`AsymmetricPreference`, under {ref "claims"}[The claims]). It says
that if an agent prefers one bundle to another at a time, he does not
also prefer the second to the first. Others enter as conditions of
particular theorems. Six theorems in the library use asymmetry:

- The theorem relating the two routes uses it
  (`Contrast.rothbard_entails_servedInOrder`), under
  {ref "mises-route"}[Mises's route].
- The rival-plan theorem uses it (`no_rival_swap_dominant`), under
  {ref "theorems"}[The theorems].
- Four theorems under {ref "interest"}[Interest] use it: the three
  loan theorems, and the check on the unrestricted rule
  (`PureInterest.buysMore_of_unrestricted`).

{docstring Apodictic.ActionFrame}

{docstring Apodictic.ActionFrame.PrefersEnd}

The law of marginal utility is about a stock of units and what the
agent would do with more or fewer of them.

The plan below, and an allocation further down, are each set against
an action (`Action`). An action is one agent, at one time, using means
he believes will bring about one chosen end. By acting he gives up at
least one other end. Its definition is shown under
{ref "unused-claims"}[That people act]. It is a definition, not a
claim: it asserts nothing.

{docstring Apodictic.Stock}

{docstring Apodictic.AllocationPlan}

Two conditions sit a level down, inside the structures the theorems
take as arguments. They are fields of the stock, of the plan, and, on
the history reading, of an allocation. That reading is under
{ref "ladder-history"}[The ladder as a history].

- `servesOnlyWhatItCan` is a field of the plan and of an allocation.
  It says no unit is put to a job the man does not believe the good
  can do.
- `unitsAlike` is a field of the stock. It says every unit is believed
  to serve exactly the ends the good can serve, by his lights
  (`stock.serves`). So once a stock holds at least one unit,
  `unitsAlike` fixes `stock.serves`, that is, settles which set it is.
  That set must be the set of ends each unit is believed to serve.

Three claims quantify over those ends (see {ref "claims"}[The claims]).
Two are the claims of the two routes: swap dominance (`SwapDominant`)
and serving in order of urgency (`ServedInOrder`). The third is acting
in order of urgency (`ActsInOrder`), the claim of the history reading.
So, in a stock with at least one unit, `unitsAlike` fixes the ends
these claims speak of. (With no units it says nothing, so it fixes
nothing.) That is the work it does, though no proof uses it (see
below).

Neither condition is a binder in any statement: a binder is one thing
a statement takes as an argument (see {ref "manifest"}[The manifest]).
Each is a field inside such an argument: `unitsAlike` inside the
stock, `servesOnlyWhatItCan` inside the plan or the allocation. So
neither condition appears in the signature. Lean builds no stock
without a proof of its `unitsAlike`, and no plan or allocation without
a proof of its `servesOnlyWhatItCan`. So whoever supplies a stock, a
plan or an allocation has already discharged its condition, that is,
proved it. Yet the theorems still rest on both conditions. A theorem
that takes a stock can be used
only where `unitsAlike` has been proved of it. One that takes a plan or
an allocation can be used only where `servesOnlyWhatItCan` has been
proved of it. `#manifest` reads one level in and reports them, so
they are not hidden.

The two are not alike, though `#manifest` lists both under one
heading, the conditions carried by the vocabulary:

- Take a plan that puts a horse to a job the man does not believe a
  horse can do. That is not a situation that might obtain. It is an
  incoherent plan. So `servesOnlyWhatItCan` assumes nothing about the
  world. The same field on an allocation is said of what he did.
  Putting a unit to such a job is not an allocation of that good, as
  the definition of `Allocation` below says. So the field assumes
  nothing there either.
- A lame horse is a situation that might obtain. Say there is a job
  the man believes his other horses can do. He does not believe the
  lame horse can do it. Then his units are not believed to serve the
  same ends, and `unitsAlike` fails. So `unitsAlike` does assume something about the world.

Whether a carried condition assumes something about the world cannot
be read off its statement in Lean. It is a judgement about the world,
so `#manifest` cannot make it (see {ref "manifest"}[The manifest]). It
is made by hand, and the two bullets above are that judgement.

The library has a rule for a condition that can fail. It becomes a
named hypothesis wherever the linter allows. Without the `_` mark,
that is wherever some proof uses the condition: as the library uses
the linter, an unmarked hypothesis no proof uses fails it. Where the
linter runs, and how it can be switched off, is under
{ref "manifest"}[The manifest]. The rule's other half is that such a
condition stays a field only where no proof uses it. A condition no proof uses stays a
field if it does work in the vocabulary, that is, if it fixes what a
claim speaks of. If it does no work, it is dropped.

A third condition used to sit here, and now sits nowhere: one unit to
one end. That can fail of a real stable. Two horses can pull one
wagon, or a horse can stand idle. No theorem's proof uses it, so it is
not a hypothesis. It fixes nothing a claim speaks of, so by the rule
it is dropped, and it is in no field. Dropping it loses nothing: every
plan that met it is still a plan, and the law still holds of it. See
*The other findings*.

`unitsAlike` can fail too, yet it stays a field. No theorem's proof uses it, so
as a hypothesis it would fail the unused-argument linter. Marking it
with `_` would record that it does nothing. But it does work in the
vocabulary: in a stock with at least one unit, it fixes the ends the
three claims above speak of. So, by the rule, it stays a field, and
`#manifest` reports it.

Interchangeability of units is *not* hidden down there. The plan
gives ends for each set of units, not for each number of units. So two
sets of the same size may get different ends. That the plan depends
only on how many units a set holds is a separate named condition
(`AllocationPlan.Homogeneous`). It is given in full under *The
conditions*, along with the other conditions.

The history reading is under
{ref "ladder-history"}[The ladder as a history]. It puts an actual
allocation (`Allocation`) where the plan was. It reads the supply
growing (`Stock.Grows`) as something that happened. Yet no theorem
carries `Stock.Grows`:

- The ladder judged on the earlier scale (`Temporal.ladder_judged_earlier`)
  does not need the growth. Added to that theorem as a hypothesis, the
  growth fails the unused-argument linter. The theorem takes two
  times, and names one of them `earlierTime`. Its earlier scale is the
  ranking he held at that time. The name orders nothing: nothing in
  the theorem says that time comes first.
- The ladder judged on the later scale is written out as a statement
  (`Temporal.LadderJudgedLaterFromOrder`). That statement takes the
  growth as a hypothesis. No other statement in the library does. A counter-model
  shows it false (`Model.later_judged_ladder_fails`).

{docstring Apodictic.Allocation}

{docstring Apodictic.Stock.Grows}

The words of exchange are defined under *Exchange*, where they are
used: a trade, an exchange, and what a holding counts for. The dates
time preference needs are defined under *Time preference*: a bare
"before", the time an end is attained, and which ends are the same
satisfaction. The frame above has none of them.
