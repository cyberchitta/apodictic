import VersoManual
import Apodictic

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open Apodictic

set_option pp.rawOnError true
set_option verso.code.warnLineLength 0

#doc (Manual) "Marginal utility" =>
%%%
file := "Marginal-utility"
tag := "marginal-utility"
%%%

Terms such as library, claim and condition are explained under
{ref "reading"}[How to read it].

The law of marginal utility is audited here on both routes the
tradition gives it. A route is one author's verbal argument for the
law. Rothbard's is in *Man, Economy, and State* (*MES*, pp. 24–27).
Mises's is in *Human Action* (ch. VII, §1). Rothbard's route is
audited in full. Mises's is audited too, and compared with Rothbard's
(see {ref "mises-route"}[Mises's route]).

The law itself is not Rothbard's. It is ordinary economics — he calls
it "this fundamental law of economics" and notes it is "sometimes
known as the law of diminishing marginal utility", and he is emphatic
that other writers reach it too, wrongly in his view, from psychology.
What is his is *how it is got*. He says the law was "deduced from the
axiom of action" (*MES* p. 33). That deduction is his route. It is
what is supposed to carry the law to certainty. So what is audited
here is his route. The law is quoted
under {ref "horses"}[The horses].

*The result.* The axiom of action, in the only form the tradition
states it, is that there is action (see
{ref "mises-route"}[Mises's route]). So one would expect the law to
need only claims about action: claims about what people do. Each route
is rebuilt here as a proof in Lean. On each route the proof of the law
checks. On each the law needs exactly one claim. It also needs some
conditions on the situation (see {ref "conditions"}[The conditions]).
On neither route is that claim about action:

- On Rothbard's route it is swap dominance (`SwapDominant`). It is set
  out under {ref "horses"}[The horses].
- On Mises's route it is that the agent serves in order of urgency
  (`ServedInOrder`). It is set out under
  {ref "mises-route"}[Mises's route].

Each is about a plan. A man holds a stock of a good, such as horses.
His plan is what he would do with every part of that stock, settled in
advance (see {ref "vocabulary"}[The vocabulary]). It says what he
*would* do. It is not a choice he makes, and no act of his settles it
(see {ref "finding"}[The finding]). So neither claim is about anything
he does.

The library also reads the law a third way, in a module of its own.
Mises states the law as a ladder, from a supply of n–1 units to n.
That reading uses no plan. It speaks of the wants he actually served
with the units he held at an earlier moment, and those he serves with
the units he holds at a later one. In place of a plan it takes a claim
about what he does (`ActsInOrder`). It gets less in return. Judged by
his preferences at the earlier moment, the ladder is a theorem. That
theorem never uses the growth of his stock, so it is not a route to
the law. Judged by his preferences at the later moment, the ladder
does not follow. That reading is under
{ref "ladder-history"}[The ladder as a history].

Nothing here shows the law false. What is left is a question about the
warrant for each route's claim: the grounds for asserting it. The case
is made for Rothbard under
{ref "finding"}[The finding], and for Mises under
{ref "mises-route"}[Mises's route]. {ref "circle"}[The circle] sets the
two side by side.

# Rothbard's route
%%%
file := "Rothbard-route"
tag := "rothbard-route"
%%%

Terms such as library, claim, condition and frame are explained under
{ref "reading"}[How to read it].

Rothbard derives the law of marginal utility on pp. 24–27 of *Man,
Economy, and State*. His is one of two routes to the law (see
{ref "marginal-utility"}[Marginal utility]). This part rebuilds it in
Lean, in five sections:

- {ref "horses"}[The horses] gives his example, a man with six horses,
  and the pieces of the library that state it.
- {ref "finding"}[The finding] gives what the audit found: the one
  claim the law needs on this route, and why its warrant is in
  question.
- {ref "theorems"}[The theorems] states the derivation step by step.
- {ref "other-findings"}[The other findings] lists the rest of what the
  audit found about the law.
- {ref "horses-lean"}[The horses in Lean] builds his six horses in the
  library, and proves his two conclusions about them.

## The horses
%%%
tag := "horses"
%%%


Rothbard states the law on p. 27:

> The greater the supply of a good, the lower the marginal utility;
  the smaller the supply, the higher the marginal utility.

He says what the marginal utility is: "This least important end
fulfilled by the stock is known as … marginal utility" (p. 27). Utility, he adds,
is "expressible only in terms of higher or lower order in the
preferences of men" (p. 28).

He works one case through: a man who owns six horses. This page
follows that case throughout. The library comes back to the same six
horses once the theorems are stated. The point is that you can hold
his paragraph beside the formal statement. Then you can judge for
yourself whether they say the same thing.

He sets the case up twice and takes a horse away. The first set-up
adds horses one at a time (*MES* p. 24). This builds the law upward,
as the stock grows:

> The first horse will fulfill the most urgent wants that a horse can
  serve; this follows from the universal fact that action uses scarce
  means to satisfy the most urgent of the not yet satisfied wants.

He then writes that "for all human actions, as the quantity of the
supply (stock) of a good increases, the utility (value) of each
additional unit decreases" (p. 25).

Between the two set-ups he takes a horse away (p. 25). This takes the law downward, from
six horses to five:

> Assume that a man has a supply of six (interchangeable) horses. …
  Suppose that he is now faced with the necessity of giving up one
  horse. … Obviously, he gives up the least urgent of the wants which
  the larger stock would have satisfied. Thus, if the individual was
  using one horse for pleasure riding, and he considers this the least
  important of his wants that were fulfilled by the six horses, the
  loss of a horse will cause him to give up pleasure riding.

The second set-up numbers the ends, for a diagram of the value
scale (his Figure 3, not shown here). The numbers are used later: "end
6" is the sixth-ranked end (pp. 25–26):

> We assume for simplicity that there are 10 ends which the means
  could fulfill, and that each unit of means is capable of serving one
  of the ends. If the supply of the good is 6 units, then the first
  six ends, ranked in order of importance by the valuing individual,
  are the ones that are being satisfied. Ends ranked 7–10 remain
  unsatisfied.

These passages carry the derivation. One more comes below.
Everything below tries to say them in a form a machine will check.

Three pieces of vocabulary carry the argument. They are worth naming
now, because the argument's shape turns on the second.

- The *stock* (`Stock`): the six horses, and the ends a horse can
  serve at all.
- The *plan* (`AllocationPlan`): for any set of horses he might
  have, which wants he would serve with them.
- The *preference* (`Prefers`): his ranking of one bundle of wants
  above another. Here a want and an end are the same thing (`End`). A
  bundle is a set of them. The vocabulary assumes nothing more of the
  ranking. It is not assumed transitive: A over B and B over C
  need not put A over C. It is not assumed complete: two bundles need
  not be ranked either way. No numbers are attached.

On this route the law needs one claim: swap
dominance (`SwapDominant`). It ties the plan to the ranking. Take any
set of his horses. Swap any want the plan would serve for any want
that, by his lights, a horse could serve but the plan would leave
unserved. Then he prefers what
the plan would serve to what the swap leaves him.

The ranking is of bundles, not single wants. The law ranks single
wants. Getting from bundles to single wants takes one more premise.
Ranking bundles is what lets the library state it as a named
condition (`IndependentUses`, under {ref "theorems"}[The theorems]),
instead of building it into the ranking.

A property of the ranking is added only where some theorem needs it,
as a named premise of that theorem. Asymmetry is one. It is a claim.
The rival-plan theorem takes it, and the law does not
(`AsymmetricPreference`, under
{ref "theorems"}[The theorems]). On this route the law needs neither transitivity nor completeness
(see {ref "other-findings"}[The other findings]).

The full definitions are under {ref "vocabulary"}[The vocabulary]. The
parts between here and that one can be read without them.

The plan is where the trouble starts. It is settled in advance: it
answers for every set of horses at once, and no act of his settles it.
The case is made under {ref "finding"}[The finding].

His first passage is about acquiring horses one after another. It can
be read with no plan at all, as a history of what he did with each.
That reading returns under
{ref "ladder-history"}[The ladder as a history].

A later passage (p. 27) decides how the plan has to be written down:

> suppose that the sixth horse that he had previously acquired (named
  "Seabiscuit") he had placed in the service of pleasure riding.
  Suppose that he now must lose another horse ("Man o' War") which had
  arrived earlier, and which was engaged in the more important duty
  (to him) of leading a wagon. He will still give up end 6 by simply
  transferring Seabiscuit from this function to the wagon-leading end.

End 6 here is pleasure riding, the sixth of his ranked ends.
Seabiscuit is the sixth horse in order of arrival.

Rothbard names two horses to insist that *which* horse goes makes no
difference. That is only worth saying if the plan could have depended
on which. So in the library the plan says what he would serve with
each particular set of horses. It is not indexed by a number of
horses (`AllocationPlan`). That only the number matters is a separate
{ref "conditions"}[condition] (`plan.Homogeneous`). It says any two
sets of his horses of the same size would serve the same wants. It is assumed only
where a theorem needs it.

The library builds a model of the six horses. Both of his conclusions
are proved as theorems about it, under
{ref "horses-lean"}[The horses in Lean]:

- The loss of a horse ends pleasure riding
  (`Model.loss_of_a_horse_ends_pleasure_riding`).
- Which horse goes makes no difference
  (`Model.which_horse_does_not_matter`).

Neither takes a condition. The second rests on a theorem that the
model's plan is interchangeable (`horses_homogeneous`). There the
condition is proved, not assumed.

## The finding
%%%
tag := "finding"
%%%


*In brief.* The law of marginal utility is quoted under
{ref "horses"}[The horses]. Rothbard says it was "deduced from the
axiom of action" (p. 33). So one would expect it to need only claims
about what people do. On both routes the authors wrote, it needs
exactly one claim, in the sense of {ref "reading"}[How to read it].
Yet the claim the law needs is not itself about action. It is
about a plan: what the man would do with every part of his stock,
settled in advance. It is not about any act he performs. Each route has
its own such claim:

- On Rothbard's route the claim is `SwapDominant`.
- On Mises's route it is `ServedInOrder`.

A third reading trades it for a claim about action (`ActsInOrder`).
That reading is taken up under *The other routes*, below.

Go back to Rothbard's man with six horses (see
{ref "horses"}[The horses]). On Rothbard's route the claim
(`SwapDominant`) is about what the man *would* do. For each set of
horses he might have, which wants would he serve? The answer is a
plan. It is not a choice he makes. The claim ties the plan to his
ranking, as stated under {ref "horses"}[The horses].

Rothbard's own premise packs two claims into one sentence (*MES*
p. 24):

- A man acts with the means he has.
- The wants he serves are "the most urgent of the not yet satisfied
  wants".

Only the second does any work here: on this route the library's
derivation of the law uses no act (`Action`). The claim (`SwapDominant`) keeps the
second premise and drops the first. The claim is in the subjunctive:
it speaks of the wants he *would* serve. So is Rothbard's own
argument. That argument holds six horses up against five. It asks which want "the larger stock would have
satisfied" (p. 25). No single real act can answer that.

*The subjunctive alone is not the trouble.* The plan has a trouble,
and the next paragraphs locate it. One might complain that
the claim speaks of stocks the man does not hold. That is the obvious
complaint, and it fails. Reasoning about stocks the man does not hold
is Rothbard's own practice:

- He builds the law upward, from one horse to two to three.
- He takes it downward, from six horses to five.
- He says outright that holding none of a good "does not affect the
  principle" (p. 32).

What he refuses on p. 33 is something else. It is a hypothetical value
scale for a wholly different endowment. His example has several goods,
X, Y and Z. The man holds three units of X, four of Y and two of Z:
(3X, 4Y, 2Z). The refused scale is for (6X, 8Y, 5Z). What he allows is different: his choices "for
adding and subtracting from stock take place in this region". The
region is that of the stock he has. So the line between what he allows
and what he refuses is drawn around the stock in hand.

The formal claim (`SwapDominant`) stays inside that line. It reaches
no further than he does. Three steps show it:

- Each of his own steps adds or takes away one unit of the stock held
  at that point. His upward build is made of such steps: the man
  "successively finds one horse, then a second, then a third" (p. 24).
- Stepping down one unit at a time from six horses reaches every set
  of horses cut from those six.
- The formal claim speaks only of those sets: the sets cut from the
  stock he holds.

*The trouble is timing.* What matters is when the answer is settled.
Rothbard restricts value scales in two phrases (p. 33):

- "value scales do not exist in a void apart from the concrete choices
  of action"
- "there is no need for him to formulate hypothetical value scales"

His man needs no scale in advance. The scale shows up choice by
concrete choice, as each choice is made. The plan is different. It is
a single standing object. It answers for every set of horses at once,
before any of the choosing. The plan alone ranks nothing. It lists,
for each set of horses, the wants he would serve. The claim
(`SwapDominant`) is what ranks them. For each set, what the plan would
serve is preferred to what any one swap would leave. A swap trades one
want the plan serves for one it passes over that a horse could serve,
by his lights. So plan and claim together rank, for every set of
horses at once, before any choice is made. This document reads that
as a value scale in the sense of p. 33. That is precisely the scale in advance
that Rothbard says is not needed. More than that, he says scales "do
not exist in a void apart from the concrete choices of action". The
plan and claim together are a scale of the kind he denies. They stand
apart from the choices. So the complaint is not that we
asked what he would do with five horses. It is that we gave him a
settled answer for every set at once. No act of his settles it.

*The exemption.* The law itself says something about the man's
choices before they are made. On that same page Rothbard made one
exception, by name: the law is the one thing about a man's choices
that can be predicted with certainty. He made it in a subordinate
clause, with no argument attached. No one can predict with certainty the
course of a man's choices, he says, "except that they will follow the law of
marginal utility, which was deduced from the axiom of action".

Read the clause slowly, because everything turns on it. Before a man
makes his choices, Rothbard will say only one thing about them with
certainty: they
will obey the law of marginal utility. The plan, too, says in advance
what the man would choose. Rothbard's page refuses scales apart from
the concrete choices. So on that page the
exemption is the only room left for a standing plan, one that answers
for every smaller set of horses as well as for the stock in hand. That
step is this document's. Rothbard does not say the exemption licenses
a plan. But if it is the plan's warrant, the warrant is circular. The
law gets proved from that very plan.
Then the warrant for the premise is the conclusion.

*What the machine enforces.* The circle is in the warrant, not in the
proof. Nothing in the Lean is circular. The derivation goes one way,
from the claim to the law. The claim is never
proved anywhere. It is handed in. The build passes. It would pass
however the claim had been arrived at.

What a proof assistant enforces is narrower and stranger than it first
looks. It enforces three things about the assumption:

- It is stated.
- It is stated in full.
- It is used in the open, in the signature of every theorem that
  rests on it.

It cannot ask whether Rothbard was entitled to assume it. No machine
check can. That question took a reader. The reader held the stated claim in one
hand and Rothbard's own rule about value scales in the other. The
stated claim was there to hold because of the first of the three
things above: the encoding refused to let the claim stay unsaid.

This is not an objection from outside. The rule is Rothbard's. So is
the exemption. The claim is Rothbard's in doctrine. Its one-swap form
is this document's encoding, not Rothbard's.

*A second demand: units.* The first demand on the plan is the one
above: swap dominance (`SwapDominant`). The same plan has to carry a
second thing.
That thing belongs to a question usually discussed apart from this
one: the question of units. The law is expected to founder on them:

- To state the law by the size of a supply, you seem to need units the
  agent values equally. To value two units equally is to be
  indifferent between them.
- Rothbard denies that anyone ever demonstrates indifference by
  acting.

Here the law does not founder. Indifference is assumed nowhere, and
the law survives without it. The library states the law in two forms
(see {ref "theorems"}[The theorems]):

- By the size of a supply, as Rothbard words it (`marginal_utility`).
- Along a chain of named units, one added at a time
  (`marginal_utility_chain`).

The chain form needs no interchangeability of units, because it names
which units are involved. What the size-based wording needs is not
indifference. It is a fact about the plan: the plan must not care
*which* units the man has, only how many (`plan.Homogeneous`). It says
nothing about how he values one unit against another. With the six horses, any five would be put to
the same uses. But that is one more thing the standing plan must
already have settled. Rothbard does not deduce from the axiom of
action that the plan cares only how many. He grounds it in his
definition of a supply: units "equally capable of rendering the same
service to the actor" (p. 23).

That definition does not deliver it. Equal serviceability of the
units does not give a plan that cares only how many
(`plan.Homogeneous`). This is checked, not argued: a
theorem in the library proves it
(`unitsAlike_not_entail_homogeneous`). Equal serviceability is a fact
about the horses (`unitsAlike`, a condition carried by the stock). The wording
needs a fact about the man's plan for them. Take one stable of two
horses, each able to serve any want. Two plans (`AllocationPlan`) can
be written for that one stable. One treats the two horses alike. The
other does not: what it would serve depends on which horse is in the
set. Nothing about the horses tells the two plans apart. So the stock
cannot settle whether the man's plan treats his horses alike, because
the plan is a separate thing.

His definition of a supply has a second half, about valuation. That
half would settle it: the man "must have valued each horse or each cow
identically" (p. 23). But he withdraws that on the next page. There,
interchangeability "does not mean that the concrete units are actually
valued equally" (p. 24). Valuing each horse identically would be
indifference among them. So taking it back is what keeps indifference
out of the law. The cost is that the definition no longer carries the
condition the law's wording needs.

*Two demands.* The encoding keeps the two demands on the plan apart:

- The one the law is derived from is a *claim* (`SwapDominant`, on
  Rothbard's route). It rides on the signature of
  every theorem that uses it. If it is false, praxeology has asserted
  something false, and the law loses its proof on this route.
- The one its wording needs is a *condition* of the size form of the
  law (`plan.Homogeneous`). Where it does not hold, the law simply does
  not speak. It says nothing false. It says nothing at all.

Telling which of the two gave way in a particular case is exactly what
an audit like this is for.

None of this makes the law wrong. The machine checked the reasoning.
The conclusion follows. The proof uses only what the statement lists.
One question is left, and it is a narrow one. May praxeology help
itself to that standing plan? The only warrant his page leaves room
for is circular, as shown above. Whether praxeology can warrant the
plan some other way, this page does not settle.

*The other routes.* Rothbard's is not the only derivation.

- Mises reaches the same law by a different argument. Rebuilt the same
  way, it turns out to rest on a claim of the same kind
  (`ServedInOrder`). Mises does not warrant it either. It is set out
  under {ref "mises-route"}[Mises's route].
- A third way reads the ladder as a history. The ladder is the law
  built upward: one horse, then a second, then a third. As a history it
  is about what the man served as his stock grew. It uses a claim
  about what he actually does (`ActsInOrder`), and no plan at all. It
  proves the ladder only on the scale he ranked by before the stock
  grew. The first two routes rest on a plan their authors' rules
  refuse (Mises's, on this document's reading). This
  one needs no plan. To prove the ladder on that earlier scale, it
  needs two conditions instead. Any two wants
  the good was believed able to serve were ranked at
  the earlier moment, one way or the other
  (`earlier.ComparableServiceable`). And he learned no new use for the
  good between the two moments (`earlier.NoNewUses later`). Neither
  author addresses the second. The part called {ref "ladder-history"}[The ladder as a history] sets it
  out.

## The theorems
%%%
tag := "theorems"
%%%


On Rothbard's route the derivation has three steps:

- Served over unserved (`served_over_unserved`). Every end the man
  would serve with a set of his horses is preferred to every end a
  horse could serve that he would leave unserved with that set.
- Urgency (`urgency_principle`). Take a horse away. Every end he
  would still serve is preferred to every end he would give up.
- The law of marginal utility. It comes in two forms: along a chain
  of named horses (`marginal_utility_chain`), and by the size of the
  supply (`marginal_utility`).

Only the first step does real work. Its proof is the only one that
applies swap dominance (`SwapDominant`) and independence of uses,
for one man at one time (`IndependentUses agent time`). Both are
explained below. The later steps take both as hypotheses, only to
hand them to the step before.
Urgency is one application of the first step. The chain form is one
application of urgency. The size form adds one thing first:
interchangeability of units (`plan.Homogeneous`). It says any two
sets of his horses of the same size would serve the same ends. After
that, the size form too is urgency again.

Start with Rothbard's six horses, set out under
{ref "horses"}[The horses]. There his ten ends are numbered by rank,
in order of importance (pp. 25–26). With six horses the man serves ends
1–6. Ends 7–10 remain unsatisfied. Take
the bundle he serves, `{1,2,3,4,5,6}`. The claim (`SwapDominant`) says
the following. Swap any served end for any unserved end a horse could have
served, by his lights. Then he prefers what he would have had to what
the swap leaves him. So `{1,2,3,4,5,6}` beats `{1,2,3,4,5,7}`. It also beats
`{1,2,3,4,5,8}`. And it beats `{2,3,4,5,6,7}` if end 1 is the one
swapped out. Any single swap loses.

That claim is about bundles. The law is about single ends. Rothbard's
case ranks pleasure riding below leading a wagon, "the more important
duty (to him)" (p. 27). Pleasure riding is end 6. Leading a wagon has
no number in his text, and needs none: it is enough that it ranks
above end 6. The law ranks one end against another like that, not one
bundle against another. To pass from bundles
to ends takes one more condition. Take two bundles that differ in
exactly one place. A preference between them is then a preference
between the two ends where they differ. That condition is independence
of uses (`IndependentUses agent time`). It is ours rather than
Rothbard's. He ranks ends against each other directly. He reads their
ranking off his value scale (Figure 3, pp. 25–26). He takes that
ranking as given. The passages quoted under
{ref "horses"}[The horses] never compare bundles at all. We need the
condition because our claim ranks bundles, and his ranking ranks ends
directly. The condition fails where uses are complementary: where
one end is worth having only alongside another. Each step of the
derivation below carries the condition as a hypothesis. So where it fails, the law is
silent. It says nothing there, rather than something false.

Add that condition, and the conclusion is served over unserved
(`served_over_unserved`). Take any set of his horses (a sub-stock).
Every end he would serve with it is preferred to every end a horse
could serve that he would leave unserved with it. That is already
more than Rothbard says. The conclusion does
not care whether the unserved end is the one the next horse would have
reached. End 6 beats end 7. It beats end 10 just as squarely.

{docstring Apodictic.served_over_unserved}

Urgency is that ranking, restricted to the end he loses. Take a horse
away. The end he gives up is one he would have served with six and
does not serve with five. So it is an unserved end at the smaller
stock. Served-over-unserved has already ranked it below everything
still served. Rothbard's sentence on losing a horse (p. 25, quoted
under {ref "horses"}[The horses]) says exactly that and nothing more.
The larger stock is exactly one horse larger
(`stock.OneMore fewer more`). The proof uses only part of that: the
smaller stock lies inside the larger, which lies inside the stock. So
the smaller stock is on hand. That the larger has exactly one horse
more is not used. The linter cannot flag that, because it judges each
hypothesis whole (see {ref "manifest"}[The manifest]).

{docstring Apodictic.urgency_principle}

The law is urgency again, said of the ends a unit adds. These are the
ends served with the larger stock and not with the smaller. That is
Rothbard's own definition of the marginal utility of a supply.

{docstring Apodictic.marginalEnds}

Along a chain of named horses, take three sets of them: `small`
inside `medium` inside `large`, each one horse more than the last.
With his six horses, `small` has four, `medium` five and `large` six.
So there are two one-horse steps: `small` to `medium`, then `medium` to
`large`. Apply urgency at the second of them. What the sixth horse
adds is less urgent than what the fifth added. That is because what
the fifth added is still being served when he has five, and what the
sixth adds is not. That the first of the two is a one-horse step
(`stock.OneMore small medium`) is not used. In the Lean that
hypothesis is named `_firstStep`. The `_` records that it does no
work (see {ref "manifest"}[The manifest]). Interchangeability
of units (`plan.Homogeneous`) is not needed either, because the chain names
which horses. Besides swap dominance, independence of uses and the
two one-horse steps, the chain form takes one more premise: the
condition on the data, that wants can be told apart
(`DecidableEq praxis.End`; see {ref "manifest"}[The manifest]). How
that premise came to light is under
{ref "formalizing-findings"}[Findings about the formalizing]. It is not about action.
Every theorem of the derivation carries it: served over unserved,
urgency, and both forms of the law. Served over unserved uses it to
form a bundle with one want taken out and put back, without Lean's
classical axiom. Urgency carries it because it applies that step, and both
forms of the law because they apply urgency.

{docstring Apodictic.marginal_utility_chain}

Said by the size of the supply, the law compares what a fifth horse
adds with what a sixth adds. The two one-horse steps are taken
separately. The fifth runs from `belowSmaller`, a set of four, to
`smaller`, a set of five. The sixth runs from `belowLarger`, a set of
five, to `larger`, all six. `belowLarger` need not be the same five
as `smaller`.
Interchangeability of units (`plan.Homogeneous`) is used exactly once:
to say that `smaller` and `belowLarger` would serve the same ends.
After that, the argument is urgency over again.

{docstring Apodictic.marginal_utility}

One result here is not a step in the derivation. The claim
(`SwapDominant`) is made about one plan: the man's rule for which ends
he would serve with each set of his horses. It is not made about every
plan shaped like it. That rule of method is under
{ref "formalizing-findings"}[Findings about the formalizing]. A claim made of one plan
says nothing about other plans. So it does not say that his plan is
the only one that satisfies swap dominance.
A narrow piece of that is proved instead (`no_rival_swap_dominant`).
It is not uniqueness. It takes asymmetry of preference
(`AsymmetricPreference`): if he prefers one bundle to another, he does
not prefer the second to the first. Then no rival plan that is one
swap from his, at some set of horses, also satisfies swap dominance.
Five other parts cite this theorem, so it is shown here:
{ref "formalizing-findings"}[Findings about the formalizing],
{ref "claims"}[The claims], {ref "mises-route"}[Mises's route],
{ref "conditions"}[The conditions] and
{ref "vocabulary"}[The vocabulary]. *The conditions* uses it this
way. Take the claim that every plan the man might have satisfies swap
dominance. Build a rival one swap from a plan that satisfies it. Given
asymmetry, this theorem says the rival does not. So that claim is
refuted.

{docstring Apodictic.no_rival_swap_dominant}

## The other findings
%%%
tag := "other-findings"
%%%


The audit turned up more than the one claim. Here is the rest of
what it found about the law itself. Findings about the
formalizing, several of which first came up here, are under
{ref "formalizing-findings"}[Findings about the formalizing]. The law
is quoted, and the plan (`AllocationPlan`) and swap dominance
(`SwapDominant`) are set out, under {ref "horses"}[The horses].

The findings fall into two groups.

*What the derivation is, and what it delivers.*

- Rothbard's derivation takes one step. It starts from what he calls
  the "universal fact that action uses scarce means to satisfy the
  most urgent of the not yet satisfied wants" (p. 24). He asserts that
  premise. The library's proof has three steps, and only the first
  does any work (see {ref "theorems"}[The theorems], above). So it too has one
  working step, and is faithful to him. So the audit's point is not
  the proof. It is the premise. He calls the law "derived from the
  fundamental axiom of human action" (p. 27). That derivation rests on
  an assertion.
- The law is strict, as Rothbard's is. The theorem
  (`marginal_utility`) says that every end marginal at the smaller
  supply is preferred to every end marginal at the larger. It is not
  the weaker claim that the one is ranked no lower. That weaker form,
  non-increasing marginal utility, is the neoclassical one. It is not
  his.
- Nothing assumes that exactly one end is given up. Rothbard's phrase
  "the marginal unit" takes that for granted. Here, when the supply
  shrinks by one unit, the law holds for every end given up.
- One unit to one end is not needed at all. Rothbard assumes it. He
  flags the assumption: "each unit of means is capable of serving one
  of the ends". He prefaces it "We assume for simplicity"
  (pp. 25–26). It reads like a premise of the derivation. It is not a
  premise of any theorem here. At first the library built it into the
  definition of a plan (`AllocationPlan`). There it sat in a field of
  the plan, not in any theorem's statement. It has since been taken
  out. No theorem asked for it back. Without it, adding one unit may
  add no new end. The law speaks of every end a one-unit step adds.
  Where the step adds none, the law says nothing about it. Every plan
  that met the assumption is still a plan, and the law still holds of
  it. So dropping the assumption loses nothing. The six horses meet it:
  each horse added serves one more end, so there the law speaks (see
  {ref "horses"}[The horses]). It is a simplification its own
  author flagged. The ordering the law states does not need it.
- The proof never uses the fact that the end at the smaller supply is
  the marginal one. The law holds for every end served there. It holds
  against every end the next unit would add. Served over unserved
  (`served_over_unserved`, under {ref "theorems"}[The theorems]) gives
  more still. Rothbard's statement claims less than his premise
  delivers.

*What the law does not need.*

- On Rothbard's route the law needs neither transitivity of preference
  nor completeness (both are explained under
  {ref "horses"}[The horses]). Rothbard assumes a single ranked value
  scale (Figure 3, pp. 25–26). The law does not need a ranking that
  ranks every pair of ends, or a transitive one. The ordering it states
  comes from the plan instead, through swap dominance (`SwapDominant`)
  and independence of uses (`IndependentUses`).
- Interchangeability of units (`plan.Homogeneous`) is not needed for
  the ordering. Here the plan is indexed by which units, not by how
  many. With that, two theorems go through without interchangeability:
  the urgency principle (`urgency_principle`), and the law along a
  chain of named units (`marginal_utility_chain`). Among the law's
  theorems, interchangeability is needed exactly once: to state the law
  by size of supply (`marginal_utility`). So interchangeability bears
  on the wording by size, not on the derivation: urgency and the chain
  form go through without it. Where it fails, the law stated
  by size says nothing, and the chain form still holds. That is why it
  is a condition and not a praxeological claim.
- Rothbard makes interchangeability part of what a supply *is*
  (p. 23). On his definition, a stock where it fails is not one good
  but several. Why his definition does not deliver the condition
  (`plan.Homogeneous`) is under {ref "finding"}[The finding]
  (`unitsAlike_not_entail_homogeneous`).
- Indifference between units is needed nowhere. No claim or condition
  in the library says the man is indifferent between units, and the
  law is proved without one. Rothbard defines a supply with the words
  "valued equally" and "regards ... indifferently" (p. 23). He takes
  them back on the next page: interchangeability "does not mean that
  the concrete units are actually valued equally" (p. 24). The
  formalization follows p. 24.
- Three times Rothbard treats which unit goes as making no difference.
  Twice he gets the answer from interchangeability (pp. 26–27,
  p. 320). On p. 458 he refers back to "the basic law of utility". In
  none of the three does he state a condition on the plan (`plan.Homogeneous`).
  With six horses: "As a result of the interchangeability of units, it
  does not matter to him which of the six units he must lose"
  (pp. 26–27). In the recapitulation of fundamentals: "The definition
  of a good is that it consists of an interchangeable supply of one or
  more units. Therefore, every unit will always be valued equally with
  every other" (p. 320). And a lost unit costs the lowest-ranked use
  "regardless of which end the unit is supplying at present" (p. 458).
- That "Therefore" starts from an interchangeable supply. The two-horse
  stable under {ref "finding"}[The finding]
  (`unitsAlike_not_entail_homogeneous`) shows what such units do not
  give. Units can be alike in what
  they can do. That does not make a plan blind to which of them it
  has. Pages 24 and 320 can look opposed. On p. 24 interchangeability
  "does not mean that the concrete units are actually valued equally".
  On p. 320 "every unit will always be valued equally with every other"
  follows a "Therefore". What the stable shows holds even
  if the two pages are consistent. Grant the usual reconciliation.
  On it, p. 24 is about units taken on one after another. Page 320 is
  about units in a stock, each valued at the margin. Both readings are
  still facts about the units or their valuation. The size-based
  wording needs a fact about the plan over sets of units. In these
  three passages Rothbard's prose never marks that distinction. The
  machine would not leave it
  unmarked.
- Independence of uses is a condition on the situation
  (`IndependentUses agent time`, explained under
  {ref "theorems"}[The theorems]). It can be stated at all only once
  preference ranges over bundles of ends, not just single ends. It
  fails where uses are complementary, and there the law says nothing.
  The law's statement carries the condition. So the statement itself
  shows where the law is silent.

## The horses in Lean
%%%
tag := "horses-lean"
%%%


This is the case set out under {ref "horses"}[The horses], built in
Lean. It does a second job at the same time. It shows that the law, in
its chain form, is not empty. A theorem is not empty when all its
claims and conditions can hold at once. If they could not, the theorem would be
true only because nothing ever meets them. Rothbard's own six horses
meet them all. The man's plan satisfies swap dominance
(`SwapDominant`, stated under {ref "horses"}[The horses]). And
the horses meet every condition of the law's chain form, the form
along a chain of named horses (`marginal_utility_chain`, under
{ref "theorems"}[The theorems]).

Wants are ranks on the man's value scale. The smaller rank number is
the more urgent want:

{docstring Apodictic.Model.rankPrefers}

The man's plan is the obvious one. With any `n` horses he would serve
the `n` most urgent wants. This plan satisfies swap dominance
(`SwapDominant`). The proof is the last theorem on this page. Five
more things hold here. The first three are the chain form's
conditions:

- Wants can be told apart (`DecidableEq praxis.End`), the condition on
  the data. For any two wants, whether they are the same want can be
  decided.
- Uses are independent (`IndependentUses agent time`, under
  {ref "conditions"}[The conditions]). Here the horses' jobs do not
  complement one another.
- One-horse steps exist inside the stable (`stock.OneMore`). A set of
  `n` of his horses lies inside a set of `n + 1`, and both lie inside
  the stable. The chain form takes two such steps, one after the
  other: from `n` horses to `n + 1`, then from `n + 1` to `n + 2`. Its
  conclusion compares them. Every want the first step adds is
  preferred to every want the second step adds.

The other two are not conditions of the chain form:

- Each step has a marginal end (`horses_marginal_nonempty`). Going
  from `n` horses to `n + 1`, the plan serves one more want, rank
  `n + 1`. That want is the step's marginal end: served with the larger
  set, not with the smaller. The law's conclusion speaks of every want
  a step adds. So this shows it speaks of actual wants here, not of
  none.
- Preference is asymmetric (`AsymmetricPreference`).

Asymmetry is a claim, one of {ref "claims"}[The claims]. If he
prefers one bundle to another, he does not prefer the second to the
first. It is the strict reading of preference, and preference is
meant as strict throughout. The chain form does not take it. It is
proved of this frame (`horses_asymmetric`) for another reason. It
shows that the two claims can hold together here: swap dominance
(`SwapDominant`) and asymmetry. They do not contradict each other on
these horses. The rival-plan theorem
(`no_rival_swap_dominant`, under {ref "theorems"}[The theorems]) takes
both. No theorem here applies the rival-plan theorem to the horses.

Most theorems here only check that the horses meet one hypothesis or
another. Two do more. They are conclusions Rothbard reached himself.
The first is his result at p. 25:

{docstring Apodictic.Model.loss_of_a_horse_ends_pleasure_riding}

The second is the point he names two horses to make. It is also the
reason the plan is encoded the way it is:

{docstring Apodictic.Model.which_horse_does_not_matter}

And the last step is the point:

{docstring Apodictic.Model.horses_law_applies}

That settles the chain form. The size-based form, by the size of the
supply (`marginal_utility`, under {ref "theorems"}[The theorems]),
asks for one thing more: interchangeability (`plan.Homogeneous`). The
horses meet that too:

{docstring Apodictic.Model.horses_homogeneous}

But no theorem here applies the size-based form to them. That would
take one more theorem, and it has not been built. So this page shows
only the chain form not empty.

One step above was taken on trust: that the man's plan satisfies swap
dominance. Here is its proof. `horses_swapDominant` proves
`SwapDominant (horsePlan k)`. Here `k` is any number of horses, six
in his case, and `horsePlan k` is the man's plan for a stable of `k`
horses. That is exactly the hypothesis
`marginal_utility_chain` takes (`dominance`), and
`horses_law_applies` hands it over as it stands. So nothing was
copied across by hand. A hand copy would be a second statement of swap
dominance, written out for the horses. It could differ from the
hypothesis the law takes. Then the horses would be shown to meet
something other than that hypothesis. Here there is no second
statement.

{docstring Apodictic.Model.horses_swapDominant}

The model departs from Rothbard in two places. Both are said out loud
rather than papered over.

- *No ceiling on the scale.* His ten ends are "for simplicity", to fit
  a diagram. A ceiling would be one more condition, carried by every
  theorem about the horses: that there are only ten wants. It would
  gain nothing: without one, his six horses
  still serve the first six ends, as in his case. So here the horses
  can serve any rank.
- *Which earlier horse is Man o' War is arbitrary.* Rothbard calls
  Seabiscuit "the sixth horse that he had previously acquired". He
  says only that Man o' War "had arrived earlier" (*MES* p. 27). So
  any earlier horse will do. Here the horses are numbered 0 to 5.
  Seabiscuit is horse 5 and Man o' War is horse 1. What the plan
  serves depends only on how many horses there are
  (`horses_homogeneous`). A horse's
  number serves only to tell horses apart. Nothing else about a horse
  enters any theorem here.

# Mises's route
%%%
file := "Mises-route"
tag := "mises-route"
%%%

Terms such as library, docstring, signature, claim, condition, linter
and frame are explained under {ref "reading"}[How to read it].

Rothbard's is not the only derivation the tradition offers. Mises
reaches the same law in *Human Action* (ch. VII, §1). His argument has
a wholly different shape. The library carries his route as a target
of its own. It is built in a module, a file of the library, that
cannot see Rothbard's theorems at all. So whatever premises his argument uses have to be stated there,
and they show on the signature. This part asks what his argument
spends: which premises it uses. A
proof that could reach for Rothbard's lemmas would have assumed the
answer to that question.

His statement of the law:

> If the supply available increases from n–1 units to n units, the
  increment can be employed only for the removal of a want which is
  less urgent or less painful than the least urgent or least painful
  among all those wants which could be removed by means of the supply
  n–1.

This statement is called his ladder here (`Mises.LadderHolds`). His
wording differs from Rothbard's in two ways:

- His ladder runs upward, from n–1 to n. Rothbard's example runs
  downward: he takes a horse away, six horses to five (see
  {ref "horses"}[The horses]).
- His ladder singles out a least urgent want
  (`Mises.LeastUrgentServed`). Rothbard's law names no least want. It
  compares what a fifth horse adds with what a sixth adds (see
  {ref "theorems"}[The theorems]).

Mises's statement is read here as Rothbard's is read. Two supplies are
held up against each other at one time. The reason is that Mises's
own definition has that shape. The marginal employment
(`Mises.marginalEmployment`) is the one a man makes at n units "but
would not make if, other things being equal, his supply were only n–1
units". Mises prefaces that definition with a remark: establishing it
does not transcend praxeological reasoning. The remark returns at the
end of this part. On another reading, the ladder is a history of
acquisitions. That reading is a separate target, set out under
{ref "ladder-history"}[The ladder as a history].

The docstrings below speak of sub-stocks, the man's plan
(`AllocationPlan`) and his preference (`Prefers` for bundles of wants,
`PrefersEnd` for single wants, where the preferred want is the more
urgent). Preference is not assumed transitive or complete. The plan
and the preference are defined under {ref "vocabulary"}[The vocabulary].
A sub-stock is a set of units cut from his stock (see
{ref "conditions"}[The conditions]).

{docstring Apodictic.Mises.marginalEmployment}

{docstring Apodictic.Mises.LeastUrgentServed}

{docstring Apodictic.Mises.LadderHolds}

*His conclusion is Rothbard's.* Before asking what Mises's argument
spends, ask whether it has to spend anything. Rothbard's premise is
swap dominance (`SwapDominant`, under {ref "claims"}[The claims]).
Take any sub-stock. Take one want the plan would serve with that
sub-stock, and one the good can serve that the plan would leave
unserved. Swap the second in for the first. Then the man prefers what
the plan would serve to what the swap leaves him. Whether
Rothbard may assume this at all is the warrant problem, set out under {ref "finding"}[The finding]. Add
two conditions:

- Independence of uses (`IndependentUses`, under
  {ref "conditions"}[The conditions]).
- The condition on the data: any two wants can be told apart
  (`DecidableEq praxis.End`, see {ref "manifest"}[The manifest]).

Does the ladder (`Mises.LadderHolds`) follow outright from these? The
docstrings below call this check the control: it tests Rothbard's
premise with these two conditions, before anything of Mises's is
added. The ladder does
follow from them. The first theorem below
(`Mises.ladder_for_every_served`) proves the ladder's conclusion for
every want served at the smaller supply. The second
(`Mises.ladder_holds`) proves the ladder itself, by applying the
first. Neither takes any premise of Mises's. So his conclusion needs
nothing beyond Rothbard's premise and the two conditions. The proofs
are a few lines. Two things follow, one from the ladder's statement
and one from the proofs:

- The upward direction is narration. The ladder's statement
  (`Mises.LadderHolds`) holds two supplies, `fewer` and `more`, at one time. Nothing in it runs upward
  or downward.
- The least-urgent qualifier does no work at all. The proof consumes
  only that the want was served at the smaller supply. The machine can
  show as much, because the same conclusion goes through for every
  want served there, not only the least urgent.

{docstring Apodictic.Mises.ladder_for_every_served}

{docstring Apodictic.Mises.ladder_holds}

The marginal employment (`Mises.marginalEmployment`), meanwhile, is
Rothbard's marginal ends (`marginalEnds`, under
{ref "theorems"}[The theorems]) under another name. It is
the same set, by definition. So there is one law on the table, not
two. What differs between the authors is only the argument for it.

{docstring Apodictic.Contrast.marginalEmployment_eq_marginalEnds}

*His argument is a dilemma.* Mises does not assert an ordering
premise the way Rothbard does. He holds that the law "is already
implied in the category of action". He argues it so:

> There are only two alternatives. Either there are or there are not
  intermediate stages between the felt uneasiness which impels a man
  to act and the state in which there can no longer be any action …
  In the second case there could be only one action; as soon as this
  action is consummated, a state would be reached in which no further
  action is possible. This is manifestly incompatible with our
  assumption that there is action; this case no longer implies the
  general conditions presupposed in the category of action. Only the
  first case remains.

The dilemma is encoded as it stands. His "intermediate stages" could
be read as degrees of uneasiness. That would need a new measure of how
much uneasiness remains, which the vocabulary does not have. Instead
the second horn is read through its stated consequence: there could be
only one action (`Mises.AtMostOneAction`). That keeps the vocabulary
as it was.
Two small frames then check the argument's two steps, one frame for
each step.

First, the refutation of the second horn. Mises says one action
followed by a terminal state is incompatible with "our assumption that
there is action". It is not. Take a frame that admits exactly one
action (`Model.Solitary`). Both of these hold in it:

- There is action (`Mises.ActionOccurs`).
- There is at most one action (`Mises.AtMostOneAction`). That is the
  second horn.

So the two are not incompatible. What his step needs is that action is
plural: that two distinct actions occur (`Mises.ActionRecurs`). The
bare statement that there is action (`Mises.ActionOccurs`) does not
deliver plurality. That statement is what the tradition calls the
axiom of action, in the only form the tradition states it: there is
action. The library states it as a definition and asserts it nowhere.
Here, for the first time, the library asks what it could do: whether
it refutes the second horn. It is too weak for that job.

{docstring Apodictic.Model.existence_does_not_refute_second_horn}

Second, grant him the horn. Let action be plural, so the dilemma is
won. The ladder still does not follow. Take a frame with three
features:

- It has two actions. So action is plural, and that is everything the
  dilemma establishes.
- Its preference is asymmetric and not empty. Asymmetric means: if he
  prefers one bundle of wants to another, he does not prefer the second
  to the first (`AsymmetricPreference`, under
  {ref "claims"}[The claims]). The frame satisfies that claim too.
  Not empty means some want really is preferred to another. With
  nothing preferred, every ranking the ladder asks for would fail at
  once, and the failure would show nothing.
- It has two wants, one more urgent than the other, and a stock of one
  unit. Its plan says what he would serve with no units, and what with
  the one unit. With no units, it would serve the less urgent want.
  Nothing in the vocabulary forbids that. A plan (`AllocationPlan`) has
  one requirement besides its list of wants for each sub-stock: every
  want it lists is one the good can serve. Nothing ties how many wants
  it lists to how many units there are. With the one unit, the plan
  would serve the more urgent want too. So the unit adds a want more
  urgent than one already served. That is what breaks the law.

That frame meets everything the dilemma establishes. And it breaks the
law.

{docstring Apodictic.Model.recurs_does_not_deliver_ladder}

So the dilemma does not supply the premise the law needs. What carries
Mises from it to the law is a single sentence. After the dilemma he
writes: "Thus the law of marginal utility is already implied in the
category of action." The single sentence comes straight after that.
He offers it as though it added nothing: "It is nothing else than the
reverse of the statement that what satisfies more is preferred to what
gives smaller satisfaction." That sentence is where his premise for
the law lives. It is reconstructed below as `ServedInOrder`. The
sentence is unargued.

*His premise, reconstructed.* There is a tempting reading of that
sentence. It adds a scale of satisfaction to the vocabulary. The scale
would be a second ordering, on states, by how much uneasiness each
removes. That reading was refused, for three reasons:

- It would enlarge the ontology on one sentence's authority.
- It invites cardinal degrees through the back door: how much one
  state satisfies, as an amount. The ranking here attaches no numbers
  (see {ref "horses"}[The horses]).
- A satisfaction scale would still have to be connected to which want
  a unit serves. That connection is the premise all over again.

The reading used instead is generous to Mises. It asks strictly less of
the plan than Rothbard's premise taken with independence of uses and
asymmetry (the theorem each way is below, under *The two premise
sets, related*). The agent serves in order of urgency
(`ServedInOrder`). Take any sub-stock on hand. Suppose the good can
serve a want, and that want is more urgent than one the plan would
serve with that sub-stock. Then the plan would serve it too, with the
same sub-stock. That is a praxeological claim. Like Rothbard's, it is
subjunctive throughout. It is the second under
{ref "claims"}[The claims].

One thing more is needed. Serving in order shows only this: the want
a unit adds is not more urgent than any want already served at the
smaller supply. The law says it is less urgent. To pass from the one
to the other, the two wants must be ranked one way or the other. The
route takes this as a condition, not a claim. The condition says that
every pair of wants the good can serve is ranked, one way or the other
(`stock.ComparableServiceable`). Where a pair is not, the theorem is
silent. This condition is the fourth under
{ref "conditions"}[The conditions]. It is the one Rothbard's route
never asks for.

{docstring Apodictic.Mises.ladder_from_order}

The theorem's manifest is printed by the same command as Rothbard's:

```lean (name := manifestLadder)
#manifest Mises.ladder_from_order
```
```leanOutput manifestLadder
manifest of Apodictic.Mises.ladder_from_order

  praxeological claims:
    order : ServedInOrder plan

  situational conditions:
    comparable : stock.ComparableServiceable

  vocabulary (what the claims are about):
    praxis : ActionFrame
    agent : praxis.Agent
    time : praxis.Time
    stock : Stock praxis agent time
    plan : AllocationPlan stock
    fewer : Finset praxis.Means
    more : Finset praxis.Means

  conditions carried by the vocabulary (not binders: discharged by
  whoever supplies the argument):
    stock.unitsAlike : ∀ unit ∈ stock.units, ∀ (want : praxis.End), praxis.Believes agent time unit want ↔ want ∈ stock.serves
    plan.servesOnlyWhatItCan : ∀ (subStock : Finset praxis.Means), ∀ want ∈ plan.wouldServe subStock, want ∈ stock.serves

  logical background: [propext, Quot.sound]

  (5 trailing binders belong to the conclusion, not the signature)
```

Hold it against the manifest of `marginal_utility`, printed under
{ref "manifest"}[The manifest]. These are gone:

- Swap dominance (`SwapDominant`), Rothbard's claim.
- Independence of uses (`IndependentUses agent time`): a preference
  between two bundles that differ in one want carries down to a
  preference between those two wants.
- The condition on the data (`DecidableEq praxis.End`): any two wants
  can be told apart.
- The one-unit steps (`stock.OneMore`), as hypotheses. Each says that
  one sub-stock is another plus one unit. They sit inside
  the ladder's statement (`Mises.LadderHolds`) instead. It speaks of
  every pair of sub-stocks one unit apart.
- Interchangeability of units (`plan.Homogeneous`), and the two sizes
  (`smallerSize`, `largerSize`): Rothbard's size-based form
  (`marginal_utility`) compares a supply of `n` units with one of
  `n + 1`. Mises's ladder compares within one
  step: the added want against a want served at the same smaller
  supply. So it never needs two sub-stocks of one size to serve the
  same ends. Rothbard's chain form (`marginal_utility_chain`, under
  {ref "theorems"}[The theorems]) states the law along a chain of named
  units. It lacks interchangeability and the sizes too.

In their place are one claim (`ServedInOrder`) and one condition
(`stock.ComparableServiceable`). The Rothbard route carries neither.
Two things are the same in both manifests. The conditions carried by
the vocabulary are the same two (`stock.unitsAlike`,
`plan.servesOnlyWhatItCan`). The logical background is the same,
`[propext, Quot.sound]` (see {ref "manifest"}[The manifest]). The
comparison of the two manifests is what this target was for. It
is not a verdict on one reconstruction. It is a trade between
two, computed from the signatures rather than argued.

*The two premise sets, related.* Are the two premise sets unrelated,
then? Not quite. The relation runs one way. Grant three things:

- Rothbard's premise (`SwapDominant`).
- Independence of uses (`IndependentUses agent time`).
- Asymmetry of preference (`AsymmetricPreference`).

Then the agent serves in order of urgency (`ServedInOrder`).
These three entail Mises's premise. Asymmetry is the third
claim under *The claims*. The theorem below uses it. The other
theorems that use it are listed under {ref "vocabulary"}[The vocabulary].
Mises states asymmetry, as a law of thought (*Human Action*, ch. II,
§2), so its status is explicit-in-tradition (the status labels are
explained under {ref "claims"}[The claims]).

The docstring below says the proof's case split needs no classical
logic. Why the library avoids classical logic is under
{ref "manifest"}[The manifest].

{docstring Apodictic.Contrast.rothbard_entails_servedInOrder}

The converse fails. Serving in order (`ServedInOrder`) compares single
wants. Swap dominance (`SwapDominant`) compares bundles: what the plan
would serve, against the same bundle with one swap made. A frame can
rank wants and serve them in order. It can still be too coarse to rank
those bundles. Then serving in order holds where swap dominance does
not.

{docstring Apodictic.Model.servedInOrder_not_entail_swapDominant}

So on the allocation, Mises's premise is strictly weaker than swap
dominance taken with independence of uses and asymmetry. Still,
neither premise set contains the other. The reason is that his route pays
for the weaker premise with comparability of wants
(`stock.ComparableServiceable`). Rothbard's route never needs it. Mises
asks less of the agent's plan and more of the agent's value scale.
Comparability is a condition, not a claim. So the price is paid in
situations: where comparability fails, Mises's route is silent. There
are situations where Rothbard's law applies and Mises's route does
not. The gap is narrow. Why it is narrow is itself a small
finding. Swap dominance, with independence of uses (`IndependentUses`),
already ranks each served want against each unserved one the good
could reach (`served_over_unserved`, under
{ref "theorems"}[The theorems]). So every pair that some sub-stock
splits, one want served there and the other not, is already ranked.
Comparability can then fail only for a pair that no sub-stock splits:
at every sub-stock, the plan serves both or neither. That is why the
gap is narrow.

{docstring Apodictic.Model.rothbard_law_applies_where_mises_is_silent}

*Where this leaves the question.* {ref "finding"}[The finding] left
one question. May praxeology help itself to a standing plan? A
standing plan is settled in advance. It answers for every set of the
man's units at once, and no act of his settles it. Rothbard's rule is
that "value scales do not exist in a void apart from the concrete
choices of action" (p. 33). This document reads the plan with its
claim (`SwapDominant`) as a scale of the kind that rule denies. That
is the case made under *The finding*.

Mises's route does not escape that question. It meets it in another
form. His premise is as counterfactual as Rothbard's. It says what the
agent would serve at every smaller supply. And Mises restricts value
scales exactly as Rothbard does, three chapters earlier: "These scales
have no independent existence apart from the actual behavior of
individuals" (ch. IV, §2). This document reads that rule as refusing
his premise too: a standing counterfactual, settled before any
behavior, whether or not it is a scale. So the warrant problem is
Mises's too.

The two authors meet it differently:

- On the page that states his rule, Rothbard adds a subordinate
  clause. It makes one exception: the law of marginal utility, by
  name, is the one thing about a man's choices that can be predicted
  with certainty.
  That clause is the only room his
  page leaves for a standing plan. That step is this document's: he
  does not say the clause licenses one. The law is then proved from
  that plan. So the only warrant his page leaves room for is circular.
  The clause is quoted, and the case made, under
  {ref "finding"}[The finding].
- Mises prefaces his definition with a remark: "We do not transcend
  the sphere of praxeological reasoning in establishing the following
  definition". The definition is the marginal employment, quoted near
  the top of this part. It is counterfactual: the employment he makes
  at n units but would not make if, other things being equal, his
  supply were only n–1 units. He follows it with a reason: "In order
  to attain this knowledge we do not need any physiological or
  psychological experience, knowledge, or reasoning. It follows
  necessarily from our assumptions that people act (choose) and that
  in the first case acting man has n units of a homogeneous supply and
  in the second case n–1 units." The reason takes the n–1 case as an
  assumption. It does not say what act would show the choice he would
  make there. And it is given for the definition, not for the premise.

So neither author warrants his premise. The only warrant Rothbard's
page leaves room for is circular. Mises's reason is given for his
definition, not for his premise. That is as far as
this part goes.

# The ladder as a history
%%%
file := "The-ladder-as-a-history"
tag := "ladder-history"
%%%

Terms such as library, claim and condition are explained under
{ref "reading"}[How to read it].

The library derives the law of marginal utility by two routes:
Rothbard's (see {ref "theorems"}[The theorems]) and Mises's (see
{ref "mises-route"}[Mises's route]). Mises states the law as a ladder,
from a supply of n–1 units to n. His sentence is quoted below. Both
routes read the ladder at one moment. Take Rothbard's man with six
horses. The law compares the six he holds with five he might have held
instead. He does not hold those five. So the comparison is with a
supply he does not hold.

Both routes get that comparison from a plan (`AllocationPlan`), which
says in advance what he would serve with each sub-stock of his stock.
The plan is defined under {ref "vocabulary"}[The vocabulary]. A
sub-stock is a set of units cut from his stock (see
{ref "conditions"}[The conditions]).

There is another way to read the ladder. Rothbard tells it that way himself:
"suppose that the isolated individual successively finds one
horse, then a second, then a third" (p. 24). Mises's ladder runs in
the same direction, from n–1 units to n.

Read like that, the ladder is not about a plan at all. It is about two
things the man actually did:

- What he served when he held n–1 units.
- What he serves once he holds n.

No stock he does not hold comes into it. Unlike the plan, nothing here
says in advance what he would serve with each sub-stock of his stock.

The library carries this reading in a module of its own. The module
imports the claims. It imports neither route's theorems. So it cannot
borrow a result from either route. Whatever premises it uses show on
its theorem's signature. Below, what a theorem uses is what it spends.
Its objects are these:

- Two actual allocations (`Allocation`). Each records the wants he
  served with the stock he held at one moment.
- A supply that grew by one unit from one moment to the other
  (`Stock.Grows`).

Both definitions are under {ref "vocabulary"}[The vocabulary]. In the
Lean, the two stocks are named `earlier` and `later`. The two
allocations are named `before` (of `earlier`) and `after` (of
`later`).

In place of a plan, the reading spends acting in order
(`ActsInOrder`). It is the fourth claim under {ref "claims"}[The claims].
It is the only claim in the library that runs from what a man ranks to
what he actually does. Here is what it says. With the stock he holds
at one moment, he never serves a want while passing over one he
prefers to it and believes the good can serve.

*The question the reading forces.* Rothbard goes on: "When the second
horse is found, he will be put to work satisfying the most urgent of
the wants remaining. These wants, however, must be ranked lower than
the wants that the previous horse has satisfied." Ranked lower on
which scale? The man ranks at every moment he acts. He ranked when he
held one horse. He ranks again when he holds two. Rothbard's sentence
does not say which ranking it means. Neither does Mises's. In the
library a preference is always a preference at a time: `Prefers`
takes a time. So the comparison cannot be stated without naming the
moment whose scale ranks. The ladder (`Temporal.Ladder`) therefore
takes that moment as an argument:

{docstring Apodictic.Temporal.Ladder}

The two answers come apart.

*Judged on the earlier scale, the ladder is a theorem*
(`Temporal.ladder_judged_earlier`). It is a short one. Read it as
acting in order restated about a want the next horse happens to serve.
Do not read it as a route to the law. The manifest below, and what is
missing from it, shows why.

Take Rothbard's horses. The man holds one horse at the earlier moment
and two at the later. The theorem's conclusion is about the earlier
scale, the one he ranked by when he held one horse. On that scale, the
least urgent want he served then ranks above any want he serves with
two horses and did not serve with one.

The theorem spends one claim and two conditions. Each can fail:

- He acted in order with one horse (`ActsInOrder before`). Rothbard says so:
  action "uses scarce means to satisfy the most urgent of the not yet
  satisfied wants" (p. 24). This fails if he served a want while
  passing over one he preferred to it and believed a horse could
  serve.
- At the earlier moment, any two wants a horse can serve were ranked
  one way or the other (`earlier.ComparableServiceable`). This fails if
  two of them were not ranked against each other at the earlier
  moment. Rothbard's story ranks the wants it names, but does not say
  every pair was ranked. The theorem adds it as a condition.
- He learned no new use for a horse between the two moments
  (`earlier.NoNewUses later`). This fails if, by the second horse, he
  believes a horse can serve a want he did not believe it could serve
  before. Rothbard's story does not say either way. The theorem adds it
  as a condition.

{docstring Apodictic.Temporal.ladder_judged_earlier}

```lean (name := manifestTemporal)
#manifest Temporal.ladder_judged_earlier
```
```leanOutput manifestTemporal
manifest of Apodictic.Temporal.ladder_judged_earlier

  praxeological claims:
    order : ActsInOrder before

  situational conditions:
    comparable : earlier.ComparableServiceable
    noNewUses : earlier.NoNewUses later

  vocabulary (what the claims are about):
    praxis : ActionFrame
    agent : praxis.Agent
    earlierTime : praxis.Time
    laterTime : praxis.Time
    earlier : Stock praxis agent earlierTime
    later : Stock praxis agent laterTime
    before : Allocation earlier
    after : Allocation later
    least : praxis.End

  conditions carried by the vocabulary (not binders: discharged by
  whoever supplies the argument):
    earlier.unitsAlike : ∀ unit ∈ earlier.units, ∀ (want : praxis.End), praxis.Believes agent earlierTime unit want ↔ want ∈ earlier.serves
    later.unitsAlike : ∀ unit ∈ later.units, ∀ (want : praxis.End), praxis.Believes agent laterTime unit want ↔ want ∈ later.serves
    before.servesOnlyWhatItCan : ∀ want ∈ before.served, want ∈ earlier.serves
    after.servesOnlyWhatItCan : ∀ want ∈ after.served, want ∈ later.serves

  logical background: [propext, Quot.sound]

  (4 trailing binders belong to the conclusion, not the signature)
```

Read what is not on it:

- The supply growing is not a hypothesis. Added as one, the linter
  refuses it as unused.
- Nothing about the later scale appears.
- Nothing about how the later allocation was chosen appears.
- Nothing about which moment came first appears. In the Lean,
  "earlier" and "later" are names only, of the two stocks and their
  times. The frame these theorems use (`ActionFrame`) puts no order on
  its times.

The first absence is why it is not a route to the law. Mises's law
speaks of an increment. This theorem never uses the supply's growth.
So nothing in it depends on a unit having been added.

One condition does span the two moments: no new uses
(`earlier.NoNewUses later`). Whatever the good is believed to serve
later, it was believed to serve earlier. He may stop believing in a
use. He may not start. The routes with a plan read at one moment, so
one scale ranks everything. Here what spans the moments is a one-way
condition on belief about the good, not the scale. Without the
condition, the new horse's want need not be among the wants a horse
was believed able to serve at the earlier moment. The theorem's other
two hypotheses speak only of those wants: acting in order
(`ActsInOrder before`) and comparability
(`earlier.ComparableServiceable`). The condition is under
{ref "conditions"}[The conditions] with the rest.

It is a short theorem, and it should be read as one. What it
says is about the earlier act. Whatever he passed over then ranked
below whatever he served then. The want the second horse later goes to
is simply one of the wants he passed over. The added unit is
narration.
Judged on the earlier scale, then, the ladder is acting in order,
restated about a want the next horse happens to serve.

*Judged on the later scale, it does not follow.* The premises below
are the hypotheses of the statement that follows them
(`Temporal.LadderJudgedLaterFromOrder`). They grant more than the
earlier-scale theorem needed. A small frame meets every one of them,
and the ladder judged on the later scale still fails. So what is
missing is none of them. It is a relation between the two scales
(see below).
Grant, at both moments, the one-moment claim and condition the
earlier-scale theorem used, and one claim more:

- He acts in order (`ActsInOrder before`, `ActsInOrder after`). This
  is a claim.
- The good's wants are comparable (`earlier.ComparableServiceable`,
  `later.ComparableServiceable`). This is a condition.
- Preference is asymmetric: he never prefers one bundle to another and
  the second to the first at the same moment (`AsymmetricPreference`).
  This is a claim, the third under {ref "claims"}[The claims]. The
  earlier-scale theorem does not need it.

Grant two things across the moments:

- The supply grew by one (`earlier.Grows later`).
- The good is believed able to serve the same wants at both moments
  (`later.serves = earlier.serves`). This is more than no new uses,
  which asks only that the wants the good is believed able to serve
  later be among those it was believed able to serve earlier.

Then ask for the ladder on the later scale
(`Temporal.LadderJudgedLaterFromOrder`):

{docstring Apodictic.Temporal.LadderJudgedLaterFromOrder}

{docstring Apodictic.Model.later_judged_ladder_fails}

The frame that refutes it is small. There are two moments and two
wants. He holds one horse, and then two. With one horse, he serves the
want most urgent then. With two, he serves both. By then the other
want has become the more urgent. Each act is in order on its own
scale. On the later scale, the want newly served with two horses
outranks the want served with one. Judged there, the ladder fails.

*What would close the gap, and why it is not assumed.* It would take a
relation between the man's scales at the two moments. The later scale
would rank what the earlier ranked, the same way. Call that constancy.
Neither author grants it. Mises: "value judgments are not immutable" (*Human Action*, ch. V,
§4). Rothbard's own actor changes his mind between moments, a few
pages before the horses: "the ranking on his preference scale shifts
to this order" (p. 18). So the history reading does not assume
constancy. It assumes it neither as a claim nor as a condition. Where
the reading would need it, the frame above shows what goes missing.

Rothbard, for his part, would not judge on the earlier scale at all.
When his man must give up one of six horses, "he deals only with his
presently available stock", in "disregard of past events" (p. 27).
On the same page he says that which unit came first carries no
weight: "it does not matter to him which units he acquired first in
the past". His example makes the point. The man must lose Man o' War,
a horse that arrived earlier and does the more important work, to
him, of leading his wagon. He moves Seabiscuit, the sixth horse he
acquired, from pleasure riding to the wagon. He still gives up "the
lowest-ranking want that the original stock (in this case, six units)
was capable of satisfying". So the earlier allocation drops out.
Judged on the present stock, the ladder is the one-moment law at the
later time:
the supply he holds against one unit fewer. Both routes derive that
law from a premise about a plan (`SwapDominant`, `ServedInOrder`; see
{ref "circle"}[The circle]). So judging that way brings back the plan,
and the circle with it.

The reading does part from them on another point: the claim it spends.
Both hold that a scale of value exists only as it is read off what a
man does. So, on their view, a scale and the act it was read from
cannot disagree. The passages are quoted in `ActsInOrder`'s docstring
under {ref "claims"}[The claims]. The claim this reading spends,
acting in order (`ActsInOrder`), says that what he serves agrees with
how he ranks. The library keeps the ranking apart from the act. That
way the claim can say something an act could contradict. On their
view, no act could. That is why the claim's status is our
reconstruction and not theirs.

*The trade.* Call the two routes with a plan the counterfactual
routes: they say what he would do, not what he did. They need a plan
that no act exhibits. Each author has a rule about value scales (both
are quoted under {ref "circle"}[The circle]). Each rule refuses what
that author's route rests on:

- On Rothbard's route this document reads the plan with its claim as
  a scale apart from the concrete choices. His rule denies such a
  scale.
- On Mises's route the plan with its claim is a standing
  counterfactual. This document reads his rule as refusing it.

Judged on the later scale, the history needs a scale that no act can
show to have stayed put. On their own doctrine a scale is known only
from acts. Mises: "These scales have no independent existence apart
from the actual behavior of individuals. The only source from which
our knowledge concerning these scales is derived is the observation of
a man's actions" (ch. IV, §2). Each act shows the scale at one moment.
So nothing they allow could show it unchanged across two. Judged on
the earlier scale, where it is a
theorem, it needs a man who learned no new use for the good between
the two acts (`earlier.NoNewUses later`). Neither author addresses that condition.
Nothing in the texts grants it, and nothing refuses it. So the two
routes pay in different coin:

- The counterfactual routes rest on something their authors' rules
  refuse (Mises's rule, on this document's reading).
- The history route, judged on the earlier scale, needs one condition
  across the two moments (`earlier.NoNewUses later`), and it is one
  they never examined.
  Judged on the later scale, it needs constancy, which neither grants.

Reading the ladder as a history moves the cost. It does not remove it.

*What a failure would point at.* Suppose the ladder judged on the
earlier scale fails in a real case. Its manifest says where to look.
Some conditions are built into its vocabulary: fields of the stocks
and allocations it takes, such as each allocation serving only wants
the good is believed able to serve. Whoever supplies a stock or an
allocation has already met them (see {ref "manifest"}[The manifest]).
Besides those, it names three places:

- The man did not act in order (`ActsInOrder before`).
- He learned a new use for the good between the moments
  (`earlier.NoNewUses later`).
- Two of the good's wants were never ranked against each other at the
  earlier moment (`earlier.ComparableServiceable`).

A scale that moved is not on the list. That is because no theorem on
this reading assumes it stayed put. Those three are where to look.

# The conditions
%%%
tag := "conditions"
%%%


Terms such as library, claim, condition and frame are explained under
{ref "reading"}[How to read it].

The law of marginal utility is read three ways here. Two are the
routes: Rothbard's and Mises's. The third is the ladder read as a
history. All three are introduced under {ref "marginal-utility"}[Marginal utility].
The third has a part of its own,
{ref "ladder-history"}[The ladder as a history]. Across the three, the law takes five conditions besides the claims
(see {ref "claims"}[The claims]). Each says something about the
situation, not about action as such. Each is written into the
statement of every theorem that needs it. So a reader can point at
one and say: that is the one that did not hold. Where one fails, the
law says nothing. It is silent, not wrong.

The list speaks of the man's plan (`AllocationPlan`). For each set of
his units, the plan says which wants he would serve with exactly those
units. Such a set is a sub-stock. The plan is under
{ref "vocabulary"}[The vocabulary]. A want and an end are the same
thing in the library (`End`). The docstrings below mostly say *end* for a
want and *agent* for the man.

- One more unit (`stock.OneMore fewer more`). The two piles compared
  are both sub-stocks: both are cut from the units on hand. The larger
  (`more`) is the smaller (`fewer`) plus one unit. So the theorems that carry it compare
  only parts of the man's own stock. Rothbard's route and Mises's
  route carry it. The ladder read as a history does not.
- Independence of uses (`IndependentUses agent time`). A bundle is a
  set of wants. Take two bundles that differ in one want only: the
  first has want X where the second has want Y. If he prefers the
  first bundle to the second, he prefers X to Y. Put loosely: what one
  want is worth does not depend on which other wants are being served.
  Of the three readings, only Rothbard's route carries it.
- Interchangeability of units (`plan.Homogeneous`). The plan depends
  only on how many units there are, not on which ones. On Rothbard's
  route the law has two forms (see {ref "theorems"}[The theorems]).
  The chain form (`marginal_utility_chain`) names which units. The
  size-based form (`marginal_utility`) compares supplies by size. Only
  the size-based form carries this condition. No theorem on Mises's
  route carries it.
- Comparability (`stock.ComparableServiceable`). Any two wants the
  good can serve are ranked one way or the other. Mises's route needs
  it (`Mises.ladder_from_order`). So does the ladder read as a history
  (`Temporal.ladder_judged_earlier`). No theorem on
  Rothbard's route carries it. That route's claim is swap dominance
  (`SwapDominant`, under {ref "claims"}[The claims]). It says this.
  Take any sub-stock, and a want the plan would serve with it. Swap
  that want for one the good can serve but the plan would leave
  unserved with that sub-stock. Then he prefers the wants the plan
  would serve with that sub-stock to the same wants with that one swap
  made. Swap dominance, with independence of uses, ranks some pairs of
  wants. At any sub-stock, he prefers every want the plan
  would serve to every want the good can serve that the plan would
  leave unserved (`served_over_unserved`, under
  {ref "theorems"}[The theorems]). Every pair of wants that route's
  theorems compare is of that kind: one served at a sub-stock, one left
  unserved there. That is so for `urgency_principle` directly, and for
  the chain form through it. For the size-based form it holds once
  interchangeability of units (`plan.Homogeneous`) makes the plan the
  same at its two sub-stocks of one size. So those pairs are ranked without
  comparability. What stays unranked is under
  {ref "mises-route"}[Mises's route].
- No new uses (`earlier.NoNewUses later`). At the later moment, the
  good is believed to serve no use it was not believed to serve at the
  earlier one. Only the ladder read as a history needs it. There it is
  the one condition that spans two moments. It is about what he
  believes the good can do, not about how he ranks his wants. And it
  runs one way: whatever is believed later was believed earlier, not
  the reverse. The man learns no new use, though he may drop an old
  one.

No theorem here has to pick out which plan is the man's. Each is
handed a plan, and its statement is about that plan. The other way
would be a claim about every plan the man might have. Such a claim can
be refuted by construction. Take a plan, and a sub-stock at which
it would serve one want and leave unserved another the good can serve.
From them a neighbour can be built: the same plan, with those two
wants swapped at that sub-stock. Take the claim that every plan he
might have satisfies swap dominance. Asymmetry of preference
(`AsymmetricPreference`, under {ref "claims"}[The claims]) says: if he
prefers one bundle to another, he does not prefer the second to the
first. Given asymmetry, the neighbour of a plan that satisfies swap
dominance does not satisfy it
(`no_rival_swap_dominant`, under {ref "theorems"}[The theorems]). So,
given asymmetry, the claim about every plan fails wherever such a neighbour can be
built. So nothing here is said of every plan. The one condition here that
speaks of a plan (`plan.Homogeneous`) ranges over every sub-stock.
But it is a condition on the one plan the theorem is handed. So
there is no rival plan anyone could build to refute the theorem. This
is the rule of method under
{ref "formalizing-findings"}[Findings about the formalizing].

Each of the five is shown below: first its Lean definition, then its
docstring. They come in the order of the list above. They are shown
whole because these are the conditions a reader has to judge.

Other parts take conditions of their own:

- Exchange takes conditions about trades rather than stocks. They are
  given in full under *Exchange*.
- Time preference takes its own too, about dated ends. They are given
  in full under *Time preference*.
- The regression theorem's are about a record of exchanges. They are
  given in full under *The regression theorem*.
- The interest theorems' are about sums of money and a loan. They are
  given in full under *Interest*. Some of the interest theorems take
  interchangeability of units too. They take it of his plan for a
  stock of future money (`futurePlan.Homogeneous`).
- Price controls takes conditions about a market, a controlled price
  and a price that clears it. They are given in full under *Price controls*.

{docstring Apodictic.Stock.OneMore}

{docstring Apodictic.ActionFrame.IndependentUses}

{docstring Apodictic.AllocationPlan.Homogeneous}

{docstring Apodictic.Stock.ComparableServiceable}

{docstring Apodictic.Stock.NoNewUses}

# The circle
%%%
file := "The-circle"
tag := "circle"
%%%

Terms such as library, claim and condition are explained under
{ref "reading"}[How to read it].

Two derivations of one law, the law of marginal utility, have now
been rebuilt. Both give way at the same place. The pieces are under
{ref "finding"}[The finding] and {ref "mises-route"}[Mises's route].
This part sets them side by side. It says plainly what the audit
establishes about them, and what it does not. It is short, because
most of the work is already done.

The man's plan (`AllocationPlan`) is defined under
{ref "vocabulary"}[The vocabulary]. A sub-stock is a set of units cut
from his stock (see {ref "conditions"}[The conditions]).

*Both deny needing what both use.* Here are the two authors' rules
about value scales:

- Rothbard: value scales "do not exist in a void apart from the
  concrete choices of action", and "there is no need for him to
  formulate hypothetical value scales" (p. 33).
- Mises: the scales have "no independent existence apart from the
  actual behavior of individuals" (ch. IV, §2).

They state the same rule. A man's ranking shows up in what he does,
and nowhere else.

Then each author derives the law from a premise that rule forbids.
The premises come first. Why the rule forbids them comes after.


- Rothbard's premise (`SwapDominant`) ranks the wants the man's plan
  would serve. It does so for every sub-stock.
- Mises's premise (`ServedInOrder`) is written over exactly the same
  sub-stocks. His route asks less of the man's plan and more of his
  ranking. The more is a condition: every pair of wants the good can
  serve is ranked, one way or the other (`stock.ComparableServiceable`;
  see {ref "mises-route"}[Mises's route]).

So the two premises (`SwapDominant`, `ServedInOrder`) range over the
same region: every subset of the stock in hand. Neither reaches past
it. They do speak of supplies he does not hold: the sub-stocks smaller
than his stock. One might complain that speaking of those supplies is
what goes wrong. {ref "finding"}[The finding] shows that complaint
fails for Rothbard's premise. Each of Rothbard's own steps adds or
takes away one unit. Repeated, steps of that kind down from a stock
reach every sub-stock of it. His premise reaches no further. Mises's premise ranges over exactly the
same sub-stocks, so it too reaches no further than those steps. So
how far the premises reach is not the trouble, on either route.

The trouble is what both premises are. Each is a claim about the plan.
The plan is a settled answer, held in advance, for every one of those
sub-stocks at once. It answers before any of the choosing, so no act
of his settles it. On the rule above, a scale shows up choice by
concrete choice, as each choice is made (see *The finding*).

- On Rothbard's route this document reads the plan with its claim
  (`SwapDominant`) as a scale that stands apart from the concrete
  choices. His rule denies such a scale.
- On Mises's route the claim (`ServedInOrder`) asserts no preference.
  It takes the ranking as given and says only what the plan serves. So
  there the plan with its claim is no scale. It is still a standing
  counterfactual: what he would serve at every smaller supply, settled
  before any act. This document reads Mises's rule as refusing that,
  scale or not.

The case is made for Rothbard under *The finding*, and for Mises under
*Mises's route*.

*Where each meets the difficulty.* The difficulty is that plan,
settled in advance for every sub-stock at once. The law says something about the man's choices before they are made. So
does the plan. On p. 33, where Rothbard states his rule, he says no
one can predict with certainty the course of a man's choices, "except that
they will follow the law of marginal utility, which was deduced from
the axiom of action". That subordinate clause makes one exception, by
name: the law is the one thing about a man's choices that can be
predicted with certainty. He attaches no argument. The circle runs like this:

- The clause says in advance what the man's choices will obey. The
  plan, too, says in advance what the man would choose. Rothbard's
  page refuses scales apart from the concrete choices. So
  the clause is the only room the page leaves for a standing plan: one
  settled in advance, for every sub-stock at once.
- That step is this document's. Rothbard does not say the clause
  licenses a plan.
- The law is then proved from that plan.
- So if the clause is the plan's warrant, the warrant for the premise
  is the law it is used to prove.

Mises's page is different. He defines the marginal employment
(`Mises.marginalEmployment`): the employment a man makes at n units
"but would not make if, other things being equal, his supply were only
n–1 units". That
definition is counterfactual, as his premise is. Mises prefaces the
definition with a remark: establishing it does not transcend
praxeological reasoning. After the definition he gives a reason. The
reason takes the case of n–1 units as an assumption. It is given for
the definition, not for the premise. The remark and the reason are
quoted under {ref "mises-route"}[Mises's route].

So the only warrant Rothbard's page leaves room for is circular. Mises's reason assumes the counterfactual case.
For his premise he gives none.

*The weaker premise does not help.* Mises's premise
(`ServedInOrder`) is strictly weaker than two claims and a condition
taken together:

- Rothbard's premise (`SwapDominant`), a claim.
- Independence of uses (`IndependentUses`), the condition.
- Asymmetry of preference (`AsymmetricPreference`), a claim.

The three entail it (`Contrast.rothbard_entails_servedInOrder`). It
does not entail Rothbard's premise
(`Model.servedInOrder_not_entail_swapDominant`). Both theorems are
under *Mises's route*. A reader might hope that weakening it further reaches
something about actual choices alone. Here is the reason to expect
not. On both routes the law compares two supplies at one moment. The
man holds one of them. So whatever premise delivers the law at one
moment has to say something about the supply he does not hold. He
does nothing with a supply he does not hold. So what the premise says
of it is what he would do with it. That is the counterfactual tense:
what he would do, not what he did. Weakening the premise changes how much it says in that tense. It
cannot change the tense.

That is a reason, not a result. Nothing here proves that no premise
about actual choices can reach the law. The library does not attempt
that proof.
What the audit has is two routes. Each rests on a standing
counterfactual that its author's rule refuses. On Mises's route that
is this document's reading.

A third reading drops the one moment. It speaks only of what the man
did. On it, he held the smaller supply at an earlier moment. It needs
no plan. It proves the ladder on the scale he ranked by at that
earlier moment. For that it needs a claim about what he did
(`ActsInOrder`) and two conditions, in place of a plan:

- At the earlier moment, any two wants the good was believed able to
  serve were ranked, one way or the other
  (`earlier.ComparableServiceable`).
- He learned no new use for the good between the two moments
  (`earlier.NoNewUses later`).

The part called
{ref "ladder-history"}[The ladder as a history] sets it out.

*One shape, if you like.* What follows is a reading, not a finding.
These are the two defects the audit turned up in Rothbard:

- The circle, here.
- The inference about units: from his definition of a supply (p. 23)
  to a plan that cares only how many units the man has. It is set out
  under {ref "other-findings"}[The other findings].

The two have a common form. Each time, the warrant does not reach
what it would have to warrant:

- For the standing plan, the only warrant his page leaves room for is
  the p. 33 clause that names the law as the one thing about a man's
  choices that can be predicted with certainty. It names the law, not
  the plan.
- Rothbard's definition of a supply is offered as the warrant for a
  plan that does not care which units the man has, only how many
  (`plan.Homogeneous`). What it reaches is a fact about the units
  only: each is equally able to serve (`stock.unitsAlike`). A fact
  about the plan does not follow (`Model.unitsAlike_not_entail_homogeneous`;
  see *The finding*).

Is that common form one habit, or two coincidences? A proof assistant
cannot say.

*What is and is not established.* Established:

- Each derivation follows from its stated premise and conditions.
- Each premise is a claim about what the man would do.
- Each author restricts value scales to what the man does do.
- Neither author warrants his premise. The only warrant Rothbard's
  page leaves room for is circular, on this document's reading. Mises
  gives his premise none.

Not established:

- That the law is false.
- That praxeology cannot have the law. Nothing here proves that no
  premise about actual choices can reach it (see *The weaker premise
  does not help*, above).

One theorem bears on that second item. On the third reading above,
Mises's ladder, read as a history, does follow from a claim about what
the man actually does: that he acts in order of urgency
(`ActsInOrder`). No plan is needed (`Temporal.ladder_judged_earlier`).
It follows only on the scale he ranked by before his stock grew, and
it takes the two conditions above. On the later scale the ladder does not
follow from acting in order, even with both conditions
(`Model.later_judged_ladder_fails`). Why
is under {ref "ladder-history"}[The ladder as a history].

The audit began with a question. Is the certainty Mises claimed for
this law the certainty of a theorem? The answer is as narrow as the
two lists under *What is and is not established*. Each derivation is
as certain as its premise. The premises are the part neither author
derives, and the library assumes them rather than proving them.
