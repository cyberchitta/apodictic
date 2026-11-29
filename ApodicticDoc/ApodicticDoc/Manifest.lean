import VersoManual
import Apodictic

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open Apodictic

set_option pp.rawOnError true
set_option verso.code.warnLineLength 0

#doc (Manual) "The manifest" =>
%%%
file := "The-manifest"
tag := "manifest"
%%%

Terms such as library, signature, claim, condition, linter and
vocabulary are explained under {ref "reading"}[How to read it].

A manifest is the list of what a theorem carries, sorted by kind. It
lists the binders of the theorem's statement, except those it takes
to belong to the conclusion (see below). A theorem can take
structures as arguments, such as a stock of units. The manifest also
lists the conditions those structures carry, one level down. Each
argument's part prints manifests of its own theorems. This part
explains how to read one, and how far to trust it. Its example is the
law of marginal utility, the first theorem built, on Rothbard's route: his
verbal argument for the law, rebuilt as a proof (see
{ref "marginal-utility"}[Marginal utility]).

This part prints the manifest of that law, in its
size-based form (`marginal_utility`, under
{ref "theorems"}[The theorems]). For this theorem, one level down is
as deep as anything goes (see below). So everything it carries is
here, in one place. Nothing outside this list is assumed. The list is
not compiled by reading the source. Nor does it rest on a copy of a
command's output. The command (`#manifest`) itself runs each time this
page is built. The page's source also holds a copy of what it prints.
The build checks that the two match. So what follows is what the
command printed.

```lean (name := manifestMU)
#manifest marginal_utility
```
```leanOutput manifestMU
manifest of Apodictic.marginal_utility

  praxeological claims:
    dominance : SwapDominant plan

  situational conditions:
    independent : praxis.IndependentUses agent time
    interchangeable : plan.Homogeneous
    stepToSmaller : stock.OneMore belowSmaller smaller
    stepToLarger : stock.OneMore belowLarger larger
    smallerSize : smaller.card = n
    largerSize : larger.card = n + 1

  conditions on the data:
    [DecidableEq praxis.End]

  vocabulary (what the claims are about):
    praxis : ActionFrame
    agent : praxis.Agent
    time : praxis.Time
    stock : Stock praxis agent time
    plan : AllocationPlan stock
    belowSmaller : Finset praxis.Means
    smaller : Finset praxis.Means
    belowLarger : Finset praxis.Means
    larger : Finset praxis.Means
    n : ℕ
    atSmaller : praxis.End

  conditions carried by the vocabulary (not binders: discharged by
  whoever supplies the argument):
    stock.unitsAlike : ∀ unit ∈ stock.units, ∀ (want : praxis.End), praxis.Believes agent time unit want ↔ want ∈ stock.serves
    plan.servesOnlyWhatItCan : ∀ (subStock : Finset praxis.Means), ∀ want ∈ plan.wouldServe subStock, want ∈ stock.serves

  logical background: [propext, Quot.sound]

  (3 trailing binders belong to the conclusion, not the signature)
```

Read it by kind. The sort is what the audit turns on. If the claim is
false, praxeology has asserted something false, and the law loses its
proof on Rothbard's route. Where a condition does not hold, the law
says nothing there. It is silent, not wrong. In a particular case,
telling whether the claim was false or a condition failed is what the
audit is for (see {ref "finding"}[The finding]).

The printed manifest has five headed lists, then the logical
background. Each line in the first four lists is a binder: one thing
the statement takes as an argument. A binder that is a statement is a
hypothesis. The four are the praxeological claims, the situational
conditions, the conditions on the data, and the vocabulary (what the
claims are about). The fifth is the conditions carried by the
vocabulary. It lists fields, not binders. The bullets below take the
lists in turn.

- The one *praxeological claim* is swap dominance (`SwapDominant`,
  under {ref "claims"}[The claims]). It is a premise meant to hold of
  all action, not only in some situations. On Rothbard's route the law
  is derived from it.
- The *situational conditions* are what an Austrian points at to say
  the law did not apply here. The size form compares two one-unit
  steps (see {ref "theorems"}[The theorems]). The first runs from a
  set of units `belowSmaller` to a set `smaller`, of `n` units. The
  second runs from `belowLarger` to `larger`, of `n + 1`. Three of the
  conditions listed here are among the five situational conditions set
  out under {ref "conditions"}[The conditions]: independence of uses
  (`IndependentUses agent time`), interchangeability of units
  (`plan.Homogeneous`) and one more unit (`stock.OneMore`). One more
  unit appears twice, once for each step (`stepToSmaller`,
  `stepToLarger`).
- The other two situational lines (`smallerSize`, `largerSize`) are
  not among those five conditions. They are bookkeeping. They fix
  which two supplies are being compared: one of `n` units, one of
  `n + 1`. The proof also uses them, once, as said below. They are
  printed under this heading because the command puts there every
  hypothesis that is neither a claim nor a condition on the data.
- The *condition on the data* (`[DecidableEq praxis.End]`) says only
  that two ends can be told apart: for any two ends, whether they are
  the same end can be decided.
- The *vocabulary* is where the command puts every binder that is
  neither a statement nor a condition on the data: here the frame, the agent, the time, the stock, the
  plan, the sets of units and the number `n`. These are what the
  claims and conditions speak of. Such a binder asserts nothing of
  itself. What the stock and the plan carry is in the fifth list. One
  line here, `atSmaller`, is of a different sort: it belongs to the
  conclusion. It is taken up below.
- The *conditions carried by the vocabulary* are not binders at all.
  They are fields of the structures the theorem takes as arguments:
  the stock (`stock.unitsAlike`) and the plan
  (`plan.servesOnlyWhatItCan`). So whoever supplies a stock and a plan
  has already discharged them. They are preconditions of using the law
  in every sense that matters. But they do not show in the signature.
  So they are where an encoding could hide an assumption. `#manifest`
  prints them, so these two are not hidden. They are set out again
  under {ref "vocabulary"}[The vocabulary].

The line headed _logical background_ is Lean's own: the axioms the
theorem depends on. `propext` and `Quot.sound` arrive with ordinary
mathematics. A proof that uses mathlib's finite sets brings both. So
does one that uses extensionality for sets. Neither axiom says
anything about economics (see {ref "reading"}[How to read it]).
`Classical.choice` is different, and it is absent. It is the axiom
behind classical logic. With it, every question counts as having a
yes-or-no answer, whether or not anything settles it. No proof here
fills a gap that way.

The proofs do split into cases. But they split only on whether two
ends are the same end. A case split needs a yes-or-no answer. Without
`Classical.choice`, the logic does not supply one in general. So this
one answer is asked for in the statement, as the condition on the data
(`[DecidableEq praxis.End]`). Had a proof used `Classical.choice`
instead, the statement would not show it. The axiom would appear only
on the logical background line, with nothing to say what it decided.

The size form's proof uses interchangeability of units
(`plan.Homogeneous`) exactly once. The condition says that any two
sets of the stock's units of the same size would serve the same ends.
The proof uses it for one pair: `smaller`, where the first step ends,
and `belowLarger`, where the second begins. Both have `n` units. This
is where the sizes do their work: the proof uses them to show that the
two sets have the same number of units.

The law has a second form, the chain form (`marginal_utility_chain`,
under {ref "theorems"}[The theorems]). It names which units are
compared: `small` inside `medium` inside `large`. Its first step ends
at `medium`, and its second step begins there. There is no second set
to match with the first, so the chain form needs no interchangeability
of units, and no sizes. Its manifest has the same claim and the same
condition on the data. Its situational conditions are independence of
uses and two one-more-unit steps (`_firstStep`, `secondStep`). The `_`
mark is explained below.

Both forms are proved by applying the urgency principle
(`urgency_principle`, under {ref "theorems"}[The theorems]) to their
second step. The principle speaks of one step between two sets of units, a
smaller set (`fewer`) and a larger set (`more`). The step
(`step : stock.OneMore fewer more`) says that the larger set holds the
smaller and one unit besides, and lies inside the stock. The principle
says this. Take one unit away from the larger set. Every end the agent
would still serve with the smaller set is preferred to every end he
would give up. The principle carries the same claim and the same kinds of
condition as the chain form, with that one step in place of two.

In the chain form, the second step (`secondStep`) is used only by
being handed to the urgency principle. So the chain form uses only the part
of that step that the urgency principle uses. That matters below,
for hypotheses used only in part.

The chain form is worth printing too, because of one line in it:

```lean (name := manifestChain)
#manifest marginal_utility_chain
```
```leanOutput manifestChain
manifest of Apodictic.marginal_utility_chain

  praxeological claims:
    dominance : SwapDominant plan

  situational conditions:
    independent : praxis.IndependentUses agent time
    _firstStep : stock.OneMore small medium   -- listed, does no work
    secondStep : stock.OneMore medium large

  conditions on the data:
    [DecidableEq praxis.End]

  vocabulary (what the claims are about):
    praxis : ActionFrame
    agent : praxis.Agent
    time : praxis.Time
    stock : Stock praxis agent time
    plan : AllocationPlan stock
    small : Finset praxis.Means
    medium : Finset praxis.Means
    large : Finset praxis.Means
    addedFirst : praxis.End

  conditions carried by the vocabulary (not binders: discharged by
  whoever supplies the argument):
    stock.unitsAlike : ∀ unit ∈ stock.units, ∀ (want : praxis.End), praxis.Believes agent time unit want ↔ want ∈ stock.serves
    plan.servesOnlyWhatItCan : ∀ (subStock : Finset praxis.Means), ∀ want ∈ plan.wouldServe subStock, want ∈ stock.serves

  logical background: [propext, Quot.sound]

  (3 trailing binders belong to the conclusion, not the signature)
```

`#manifest` derives both manifests from the theorem itself. It walks
the signature and sorts every binder by kind. Then it reads one level
into the vocabulary. There it reports the fields of the library's
structures that are statements (in Lean, fields of type `Prop`), as
against data such as a set of units. It reads no deeper. For these two
theorems nothing deeper is left to read. The structures in their
vocabulary are the frame, the stock and the plan, and no field of these is itself one of
the library's structures.

It decides that a binder is a praxeological claim by the name its type
is built on: `SwapDominant` in `SwapDominant plan`. If that name is
declared in the file `Praxeology.lean`, the binder is a claim. That is
the project's own rule: every claim is a structure in
`Praxeology.lean`. The command asks the compiler where the name is
declared. It does not rely on a list a maintainer keeps. A claim
declared in the wrong place is still a statement, and it is not a
condition on the data. So it shows up as a situational condition. That
is the mistake worth catching.

What `#manifest` will not do is sort what it finds one level down.
Whether a carried condition could fail in a real situation is a
judgement about the world. The command reads only the condition's
statement in Lean. So it cannot make that judgement. The two carried
conditions (`stock.unitsAlike`, `plan.servesOnlyWhatItCan`) are sorted
by hand instead, under {ref "vocabulary"}[The vocabulary]. That
sorting is not checked by the machine. Nor is the list, given below,
of hypotheses a proof uses only in part. That list comes from reading
the proofs. The lists themselves are checked. The compiler prints them when this document is
built. The build compares each printed list with the copy in this
page's source. If the two differ, the build fails. So this page cannot
show a list the theorem does not have.

The lists show what each theorem takes. The linter checks that each
binder does work (see {ref "claims"}[The claims]). Three things limit
how much that settles. Each is real.

- The linter runs only in a file that has a
  `#lint only unusedArguments` line. Every file of the library that
  holds theorems has one, except `Consistency.lean`, the file of small
  frames. The linter can also be switched off for one theorem, by
  marking it `@[nolint unusedArguments]`. No theorem here carries that
  mark. So keeping the linter on is our practice, not something the
  machine guarantees.
- The linter can also be silenced one binder at a time, by prefixing a
  hypothesis with `_`. Doing that is how we record that the hypothesis
  does nothing. `marginal_utility_chain` carries one such binder,
  `_firstStep` (`stock.OneMore small medium`). That it does nothing is
  itself a finding. Each hypothesis that does no work is recorded as
  one: the statement asks for more than the proof needs. This one
  shows that the chain form needs nothing of how `small` stands
  to `medium`: not that the first step adds one unit, nor even that
  `small` lies inside `medium` (see {ref "theorems"}[The theorems]).
- The linter judges each binder whole. So it cannot see a hypothesis
  only part of which is used. Both marginal-utility theorems have such
  hypotheses. They are listed below.

`#manifest` does nothing about the first limit: it does not run the
linter. It closes the second limit. In the chain form's manifest
above, the line for `_firstStep` ends with the mark
`-- listed, does no work`. So the binder is listed, and marked, exactly
where the linter has gone quiet. That is the line the chain form was
printed for.

`#manifest` does not close the third limit. A hypothesis only part of
which is used looks whole to the linter and to `#manifest` alike.
Reading the proofs finds three cases:

- Each form's conclusion begins "for every end marginal at the first
  step, …". So the conclusion carries a hypothesis of its own: that
  the end is marginal there. Marginal is defined by `marginalEnds`.
  The hypothesis itself has no name in the statement (the paragraph
  after this list says why). Marginal means served at the step's
  larger set, and not served at its smaller one. Only the first half
  is used. Each form's proof names the unused half `_notNeeded`. That
  name is inside the proof, not in the statement. So neither the
  linter nor `#manifest` shows it. This hypothesis is not
  `_firstStep`. In the chain form, `_firstStep` says that `medium`
  holds `small` and one unit besides, and lies inside the stock. It
  does no work. The
  marginality hypothesis speaks of the ends that same step adds, and
  half of it is used.
- The chain form's second step (`secondStep`) is handed to the urgency
  principle, as its one step (`step`). The urgency principle's proof
  uses only that the smaller set is on hand: it lies inside the larger
  set, which lies inside the stock. That the larger set has exactly one
  unit more is not used. So the chain form uses `secondStep` only in
  part. The same holds of `step` in the urgency principle itself.
- The size form's first step (`stepToSmaller`), from `belowSmaller`
  to `smaller`, is used only for this: `smaller` lies inside the
  stock. That `belowSmaller` lies inside `smaller` is not used. Nor
  is it used that the step adds one unit.

And `#manifest` brings a limit of its own. Lean draws no line between
a signature and a conclusion. A conclusion of the form "for every end
in this set, …" (`∀ x ∈ s, …`) binds things too. It binds the end, and
a hypothesis that the end is in the set. Lean gives that hypothesis no
name of its own: it is an anonymous binder. A condition on the data is
anonymous too: Lean names it by machine. The command takes the first
anonymous binder that is not a condition on the data to begin the
conclusion. It cuts there, and reports how many binders it dropped.
But a conclusion binder the author named, before that cut, is still
listed. If it is not a statement, it is listed under vocabulary.

Both marginal-utility conclusions have this shape. For every end
marginal at the first step, and every end marginal at the second step,
the first end is preferred to the second. That binds four things, in
this order:

- the first end (`atSmaller`, or `addedFirst` in the chain form)
- the hypothesis that it is marginal at the first step
- the second end (`atLarger`, or `addedSecond`)
- the hypothesis that it is marginal at the second step

The command cuts at the second of these, the first anonymous one. So
the first end is printed under the vocabulary heading, "what the
claims are about". But no claim is about it. So is `least`, in the
manifest under {ref "ladder-history"}[The ladder as a history]. When
the command drops any binders, the manifest ends with a line in
parentheses saying how many. When it drops none, there is no such
line. Both manifests above end with one, counting the three binders
after the cut. The count does not say where the conclusion begins: a named
binder of the conclusion can sit before the cut, as here. Nor does a
missing line show that the list holds no conclusion binder. A
conclusion whose binders are all named is not cut at all. So read the
statement too, whether or not that line appears.

So the guarantee is narrower than "nothing here is idle", that is,
"every hypothesis does work in the proof". With the linter on, it is
this: no hypothesis the manifest lists is wholly idle, unless its
name starts with `_`. A hypothesis can still be partly idle, as those
above are. The statement does not say so. Neither the linter nor
`#manifest` finds such a case. Reading the proofs does.

