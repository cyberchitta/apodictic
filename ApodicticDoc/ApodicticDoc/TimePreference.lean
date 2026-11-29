import VersoManual
import Apodictic

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open Apodictic

set_option pp.rawOnError true
set_option verso.code.warnLineLength 0

#doc (Manual) "Time preference" =>
%%%
file := "Time-preference"
tag := "time-preference"
%%%

Time preference is the third target. Like exchange, it was chosen for
what it can diagnose. The claim (`TimePreference`) is this: a man
prefers a satisfaction sooner to the same satisfaction later, if the
sooner is not already past. Rothbard builds interest on it. Both
authors state it as universal. Rothbard:
"A fundamental and constant truth about human action is that man
prefers his end to be achieved in the shortest possible time. Given
the specific satisfaction, the sooner it arrives, the better" (*MES*,
p. 15). Mises: "Satisfaction of a want in the nearer future is, other
things being equal, preferred to that in the farther distant future",
and "Time preference is a categorial requisite of human action"
(*Human Action*, ch. XVIII, §2). Each of them attaches a qualifier.
Rothbard's is "given the specific satisfaction". Mises's is "other
things being equal". Everything turns on these qualifiers, and on who
decides when they are met.

*Dates.* Until now the vocabulary had no "sooner". Time was not
ordered, and an end had no date. That was because no theorem asked for
either. Time
preference cannot be stated without them. So the vocabulary grows
here. The old frame (`ActionFrame`) is not edited. A new frame
(`DatedFrame`) extends it. The earlier theorems are stated over the old
frame. So none of them gets vocabulary it does not use.
Three things are added:

- Times get a bare relation, "before" (`Before`). It has no
  properties at all.
- Each end gets the time it is attained at (`attained`).
- A relation says which pairs of ends are the same satisfaction
  at two dates, for a given man (`SameSatisfaction`).

{docstring Apodictic.DatedFrame}

*Who decides "the same satisfaction".* Rothbard's footnote defines
time preference as "the preference for present satisfaction over
future satisfaction or present good over future good, provided it is
remembered that it is the same satisfaction (or “good”) that is being
compared". It then meets the obvious objection: "Since
ice-in-the-summer provides different (and greater) satisfactions than
ice-in-the-winter, they are not the same, but different goods"
(pp. 15–16, n. 15). On that reading, how the man values two dated
ends settles whether they are the same satisfaction. Then whenever he
prefers the later one, it was a different good. So the claim is never
tested.

Mises sets the same case aside on another ground. He calls it "the
case of perishable goods". Winter ice is "a good that loses its
specific usefulness even if not consumed". Summer ice is "another good
which requires a different process of production". So the two are
"for all practical purposes different commodities" (*Human Action*,
ch. XVIII, §2). Neither description is a valuation. Each says how the
ice is kept or produced:

- Winter ice serves in summer only through a special process of
  conservation.
- Summer ice needs a different process of production.

So each can be checked without asking what the man prefers. Rothbard's
ground cannot be checked that way. His ground is how the man values
the two.

Lean shows exactly what Rothbard's reading buys. Two statements about
a pair of dated ends are in play here. They are called the two halves
of time preference:

- The negative half: the later is not preferred to the sooner.
- The strict half: the sooner is preferred to the later. This is what
  the claim (`TimePreference`) states.

Now define "the same satisfaction" as "the later is not preferred to
the sooner" (`SameByValuation`). Then the negative half holds in every
frame, of every pair that is the same satisfaction on this reading. It
carries no claim at all:

{docstring Apodictic.TimePreference.SameByValuation}

{docstring Apodictic.TimePreference.valuation_reading_is_free}

The strict half is not free. The docstring above gives the reason:
two ends with neither preferred count as the same satisfaction on this
reading. The next theorem checks that reason in one frame. Nothing is
ranked in it. So every pair counts as the same satisfaction on this
reading. And there the sooner is not preferred:

{docstring Apodictic.Model.valuation_reading_strict_half_fails}

So, on Rothbard's reading, time preference asserts one
thing. On that reading, "the same satisfaction" means "the later is
not preferred to the sooner". Put that in the claim in place of
sameness. Then the claim says this. Take two ends, one before the
other, the sooner not yet past. If the later is not preferred to the
sooner, then the sooner is preferred to the later. Neither author
argues for that. And it
sits badly with a doctrine of Rothbard's own: indifference cannot
be demonstrated in action. On this reading the claim rules out one
case: two dated ends, neither preferred to the other. That is exactly
the case no act of the man's could ever show. So, on this reading, no
act of his could show the claim false.

The library therefore takes the other road. Sameness is supplied
separately from the ranking. It is the man's, since satisfactions are
his. But it is not read off his preferences. So the claim can fail.
Say a man ranks the same satisfaction higher later. He is then a
counterexample to the claim, not a case of a different good.

In Lean, sameness is a relation given with the frame
(`SameSatisfaction`), never defined from the ranking. The library does
not say how it is fixed in a given case. The ways it can fail are
listed below, under *What a failure would point at*.

The claim's docstring, below, names three things explained elsewhere:

- The lifting condition (`DatedFrame.LiftsOverRest`), under
  *Durability* below.
- The bridge from an act (`DemonstratedTimePreference`), under
  *Mises's regress* below.
- The interest theorems, under {ref "interest"}[Interest].

The docstring's point on anticipation is taken up under
*Anticipation*, at the end of this page.

{docstring Apodictic.TimePreference}

*Durability.* Rothbard draws one consequence at once: "if the actor
values the total service rendered by two consumers' goods equally, he
will, because of time preference, choose the less durable good"
(pp. 16–17, n. 16). Its smallest case is two goods whose services
differ only in the date of one service. There it follows, at a price:

{docstring Apodictic.TimePreference.less_durable_preferred}

```lean (name := manifestDurable)
#manifest TimePreference.less_durable_preferred
```
```leanOutput manifestDurable
manifest of Apodictic.TimePreference.less_durable_preferred

  praxeological claims:
    timePreference : TimePreference praxis agent now

  situational conditions:
    same : praxis.SameSatisfaction agent soon late
    sooner : praxis.Before (praxis.attained soon) (praxis.attained late)
    notPast : ¬praxis.Before (praxis.attained soon) now
    lifts : praxis.LiftsOverRest agent now rest soon late

  vocabulary (what the claims are about):
    praxis : DatedFrame
    agent : praxis.Agent
    now : praxis.Time
    rest : Set praxis.End
    soon : praxis.End
    late : praxis.End

  logical background: []
```

Rothbard gives no example of this consequence. Here is one, and it is ours. Two
season tickets cover the same nine concerts (`rest`). The first also
covers a tenth concert on Friday (`soon`). The second covers the same
concert, repeated on Sunday (`late`). The conclusion: the man now
prefers the first ticket to the second. It costs one claim and four
conditions:

- Time preference (`TimePreference`), the claim. It fails if he does
  not prefer the Friday concert to the Sunday one, though the next
  three conditions hold.
- The two concerts are the same satisfaction for him
  (`SameSatisfaction`). It fails if Sunday's has another soloist, say.
- Friday comes before Sunday (`sooner`). It fails if the repeat is on
  Thursday.
- Friday is not already past (`notPast`). It fails if it is Saturday
  now.
- Preferring Friday's concert carries up to preferring the whole first
  ticket (`LiftsOverRest`). It can fail if Friday's concert clashes
  with one of the nine. Say one of the nine is also on Friday evening.
  Then the second ticket may be better, though Friday's concert alone
  is preferred.

The price is the last condition. Time preference ranks single
satisfactions. The goods deliver streams of them. Preferring the
sooner service is one thing. Preferring the stream it belongs to is
another. To get from the one to the other, the rest of the stream must
stay out of it. That fails where the sooner delivery clashes with
something else in the stream. Rothbard's sentence does not show this
condition. Independence of uses (`IndependentUses agent time`, under
*The conditions*) carries a preference down, from bundles to ends.
This condition carries one up, from ends to bundles:

{docstring Apodictic.DatedFrame.LiftsOverRest}

Two things are not reached:

- More than one service at a different date. The preferences would
  then have to be chained. That needs transitivity of preference, which
  nothing here asserts.
- Rothbard's "will choose". The conclusion is a preference. No claim
  here runs from what a man ranks to which of two goods he picks. Only
  one claim in the library runs from ranking to act (`ActsInOrder`,
  under {ref "claims"}[The claims]). It is about how a stock is
  allocated, not about this.

*Mises's regress.* Mises does not only assert time preference. He
argues that action is impossible without it: "If he were not to prefer
satisfaction in a nearer period of the future to that in a remoter
period, he would never consume and so satisfy wants. ... He would not
consume today, but he would not consume tomorrow either, as the morrow
would confront him with the same alternative." The argument runs from
what a man prefers to what he does. So it cannot be stated without a
bridge between the two. Mises gives two, in the same section:

- His first sentence: if he did not prefer the sooner, "he would never
  consume" (`NoConsumingWithoutPreference`, below).
- The "reveals" sentence: if he consumes, that shows he prefers the
  sooner (`DemonstratedTimePreference`, below).

The regress needs only the first. The case is made under *What the
regress needs*, below.

The first sentence, stated of one act at its own date, is the second
new claim (`NoConsumingWithoutPreference`). Say an act takes a
satisfaction and forgoes the same satisfaction later. Mises's sentence
says that without the preference he "would never consume". The claim
keeps one act of that, at its own date. That form is ours, not his:
his "never" is of a whole course of conduct (the docstring below says
so). Turned round: he did consume, so it is not the case that, at that
date, he had no preference. The claim says just that: the act refutes
his having no preference for the sooner. It does not
say that he has the preference. Refuting "he has none" and showing
"he has one" are the same only with excluded middle: the assumption
that he either prefers the sooner or does not, whether or not anything
settles which. The library does not assume excluded middle (see
{ref "manifest"}[The manifest], on `Classical.choice`). So the two are
kept apart here:

{docstring Apodictic.NoConsumingWithoutPreference}

The "reveals" sentence is this: "He who consumes a nonperishable good
instead of postponing consumption for an indefinite later moment
thereby reveals a higher valuation of present satisfaction". It is the
third new claim (`DemonstratedTimePreference`). It too is stated of
one act. It says the act shows the preference itself. Its docstring
names its counterpart for trades (`DemonstratedPreference`), under
{ref "claims"}[The claims]:

{docstring Apodictic.DemonstratedTimePreference}

The regress runs along a sequence (`Morrows`). Each day a satisfaction
is on offer, and another on the next day. The regress spends one claim,
the first sentence (`NoConsumingWithoutPreference`). It also spends
three conditions:

- That the act in question consumes (`ConsumesAt`). This only says
  that the act takes the day's offer and forgoes the next day's.
- That each day's offer is the same satisfaction as the next
  (`SameAlternative`), shown below, after the sequence.
- That the absence of a preference carries from day to day
  (`NoPreferenceCarries`), shown below too.

The sequence (`Morrows`) keeps sameness (`SameAlternative`) out of
its fields, because it can fail. Its docstring, below, says so. The
library's rule is that a condition that can fail becomes a named
hypothesis wherever the linter allows. As the library uses the linter,
a hypothesis no proof uses fails it, unless the hypothesis is marked
with `_`, and that mark records a hypothesis that does no work (see
{ref "manifest"}[The manifest]). So, unless it is marked with `_`, a
condition that can fail is a named hypothesis only where a proof uses
it. Sameness is used by a proof, so it is a
hypothesis. Contrast a condition that can fail and that no proof
uses. An example from another page is one unit to one end, a
condition a man's plan for his stock might meet: each unit serves an
end of its own. It can fail, but no proof uses it, so it is not a
hypothesis. It fixes nothing a claim speaks of, so it is in no field either (see
{ref "vocabulary"}[The vocabulary]). The fields that stay, and why
each assumes nothing about the world, are under *The carried
conditions* below.

{docstring Apodictic.Morrows}

{docstring Apodictic.Morrows.SameAlternative}

{docstring Apodictic.Morrows.NoPreferenceCarries}

With the "reveals" sentence (`DemonstratedTimePreference`), one step
goes from "he consumed" to "he preferred the sooner". It is one
application of that claim, plus the sameness condition
(`SameAlternative`):

{docstring Apodictic.TimePreference.consumption_reveals}

With the first sentence (`NoConsumingWithoutPreference`) in its
place, the same step reaches less. It reaches "it is not the case that
he had no preference for the sooner", on the day he consumes:

{docstring Apodictic.TimePreference.consumption_refutes_no_preference}

The regress adds only one thing to this weaker step. It moves the
conclusion from the day he consumes to the first day. It does so by
refuting a supposition:

- Suppose that on the first day he has no preference for the sooner.
- That absence carries forward, day by day, to the day he consumes
  (`NoPreferenceCarries`).
- On that day the weaker step refutes it.
- So the supposition is refuted.

What is reached on the first day is the same weaker thing: not the
preference, but a refutation of his having had none.

{docstring Apodictic.TimePreference.regress}

```lean (name := manifestRegress)
#manifest TimePreference.regress
```
```leanOutput manifestRegress
manifest of Apodictic.TimePreference.regress

  praxeological claims:
    noConsuming : NoConsumingWithoutPreference act

  situational conditions:
    consumes : morrows.ConsumesAt n act
    sameAlternative : morrows.SameAlternative
    carries : morrows.NoPreferenceCarries

  vocabulary (what the claims are about):
    praxis : DatedFrame
    agent : praxis.Agent
    morrows : Morrows praxis agent
    n : ℕ
    act : Action praxis.toActionFrame

  conditions carried by the vocabulary (not binders: discharged by
  whoever supplies the argument):
    morrows.dated : ∀ (n : ℕ), praxis.attained (morrows.offer n) = morrows.date n
    morrows.successive : ∀ (n : ℕ), praxis.Before (morrows.date n) (morrows.date (n + 1))
    act.forgone_nonempty : act.forgone.Nonempty
    act.chosen_not_forgone : act.chosen ∉ act.forgone
    act.belief : praxis.Believes act.agent act.time act.means act.chosen

  logical background: []

  (1 trailing binders belong to the conclusion, not the signature)
```

Mises's own case runs through the theorem. A man holds a nonperishable
good. Today he can consume it, or keep it for tomorrow. Tomorrow
offers him the same choice. Say that on some day he consumes it. The
conclusion: it is not the case that, on the first day, he had no
preference for the sooner. It costs one claim and three conditions:

- Without a preference for the sooner, he does not consume
  (`NoConsumingWithoutPreference`), the claim. It fails if, on the day
  he consumes, he has no preference for the sooner.
- On that day he consumes: he takes the day's offer and forgoes the
  next day's (`ConsumesAt`). It fails if he keeps the good that day.
- Each day's offer is the same satisfaction as the next
  (`SameAlternative`). This is Mises's "the same alternative", and his
  "nonperishable". It fails if the good perishes. Mises's winter ice
  fails it. That ice serves in summer only after a process of
  conservation.
- Having no preference for the sooner carries from each day to the
  next (`NoPreferenceCarries`). It fails if, after a day on which he
  does not prefer the sooner, he comes to prefer it the next day.

*What the regress needs.* Mises's two sentences are two claims here,
and the regress spends only the first. Two theorems say how the two
claims are related:

- The "reveals" sentence gives the first sentence
  (`noConsuming_of_demonstrated`). An act that shows the preference
  refutes its absence. So the regress follows from the "reveals"
  sentence too. It does not need it.
- The first sentence gives the "reveals" sentence back with excluded
  middle (`demonstrated_of_noConsuming_of_decided`). Here excluded
  middle is the assumption that, at the date of the act, he either
  prefers the sooner or does not. Without it, refuting the absence of
  the preference does not yield the preference.

{docstring Apodictic.TimePreference.noConsuming_of_demonstrated}

{docstring Apodictic.TimePreference.demonstrated_of_noConsuming_of_decided}

With excluded middle, each claim gives the other, and they would be
one. The library does without it, so here they are two, and the
regress spends the weaker. That is enough because of what the regress
concludes: only a refutation of his having had no preference. The
weaker claim gives exactly that on the day he consumes. What the "reveals" sentence
adds is the preference itself, not just the refutation of its
absence. The regress never uses that. One theorem does
(`consumption_reveals`, above).

Two more findings come out of the regress:

- What comes out is far short of the universal. It is a refutation of
  his having had no preference, at one date, for one sequence of
  offers. It is not "the sooner is
  better" for every end at every date.
- It comes out only as a double negation. Mises carries the *absence*
  of a preference forward. So the argument refutes his having no
  preference on the first day. This argument yields the preference
  itself only with excluded middle. The library's theorems do without
  excluded middle, outside `Consistency.lean`, the file of small frames
  (see {ref "reading"}[How to read it]). With excluded
  middle, every question would count as having a yes-or-no answer, whether or not
  anything settles it (see {ref "manifest"}[The manifest], on
  `Classical.choice`).

`Waiting` is a frame where a man prefers each satisfaction sooner. Its
name is only a label. Take two theorems: the durability theorem and
the regress. In `Waiting`, every claim and every condition of both
hold together. So both theorems can be handed this frame.
That shows their conditions can all hold at once, so neither theorem is vacuous. The docstrings below
call this non-vacuity. As a test of it, `Waiting` is weak in two
places, and they are worth saying:

- The durability case is handed an empty rest of the stream. So the
  lifting condition (`LiftsOverRest`) is never tried on a real one.
- There is no absence of preference for the regress's carrying
  condition (`NoPreferenceCarries`) to carry. So it holds with nothing
  to do.

{docstring Apodictic.Model.waiting_less_durable_applies}

{docstring Apodictic.Model.waiting_regress_applies}

*The carried conditions.* The regress's manifest lists two fields of
the sequence:

- Each day's offer is attained on that day (`dated`).
- Each day comes before the next (`successive`).

It also lists three fields of the act:

- The act gives something up (`forgone_nonempty`).
- What it takes is not among what it gives up (`chosen_not_forgone`).
- He believes the means bring about what he takes (`belief`).

Each of the five is of a kind that assumes nothing about the world. Take a
sequence whose "offer on the third day" arrives on some other day. Or take an
act that gives nothing up. Neither is a situation that might obtain.
Nor is an act whose means he does not believe bring about what he
takes. The docstring of an action (`Action`) says why: its fields hold
together as a package. Five of its eight fields are its parts: who
acts, when, the end chosen, the means and the ends given up. The other
three, the three above, are requirements the parts must meet.

That each day's offer is the same satisfaction as the next is not of
that kind. The good may perish. So it is not a field. It is the named
condition above (`SameAlternative`).

The two fields of the sequence are used by the regress's proof. They give the
dates of the offers and their order. They cannot fail, so the rule
that a condition which can fail becomes a named hypothesis does not
apply to them. They stay fields.

The manifest lists the three fields of the act because the regress is
stated of an act. No step of its proof uses them. They still do work.
They are the requirements an act must meet, so they settle what counts
as one. The two claims on this page that are stated of one act
(`DemonstratedTimePreference`, `NoConsumingWithoutPreference`) both
speak of an act. So these fields fix what those two claims speak of.

The rule under {ref "vocabulary"}[The vocabulary] drops a field only
where no proof uses it and it fixes nothing a claim speaks of. These
three fix what the two claims speak of, so the rule does not drop
them. They cannot fail, so the rule that a condition which can fail
becomes a named hypothesis does not apply to them. One other proof,
not the regress's, does use them: it shows that only one action is
possible in a frame that tests a step of Mises's
(`Model.solitary_action_unique`, of the frame `Model.Solitary`; see
{ref "mises-route"}[Mises's route]).

*What "before" was asked for.* Nothing. No proof here uses any
property of "before". None uses that it is transitive. None uses even
that no time comes before itself. "Sooner" enters every statement as a
label on a pair of dates. It is never a step in an argument. Lean was
expected to force an order on time here. It did not.

*What a failure would point at.* Say a man does not prefer the
sooner of two dated ends to the later. Then not all of these held.
The list is where to look:

- The two dated ends were the same satisfaction for him
  (`SameSatisfaction`). It fails where the good perishes. It fails
  where two enjoyments cannot be had together, as in Mises's case: "A
  man cannot on the same evening attend performances of Carmen and of
  Hamlet" (*Human Action*, ch. XVIII, §2). It fails where the later is
  surer.
- The sooner one was not already past (`notPast`).
- The claim itself (`TimePreference`).

Say he does not prefer the less durable good. Then not all of these
held: the items above and one more. The one more is that preferring
the sooner service carried up to preferring the stream it belongs to
(`LiftsOverRest`).

Say the regress's conclusion fails: on the first day he had no preference for the sooner. Then not
all of these held. The list is where to look:

- He consumed on the day in question (`ConsumesAt`).
- The offer was the same from day to day (`SameAlternative`).
- His lack of preference carried (`NoPreferenceCarries`).
- Without a preference for the sooner, he does not consume
  (`NoConsumingWithoutPreference`), the claim from Mises's first
  sentence.

*Anticipation.* The textbook case against the claim is anticipation.
Looking forward to a pleasure is itself a pleasure. The case is a
survey. Loewenstein asked thirty undergraduates the most they would
pay now for a kiss from the movie star of their choice, at each of
several delays.
Nothing was paid. Each named a price, and that price is the only
choice on record. They were told to assume each outcome was certain at
its date. So, by the terms of the question, the later kiss was not
surer, which rules out one way
sameness fails (under *What a failure would point at*). "Subjects on average were
willing to pay more to experience a kiss delayed by 3 days than an
immediate kiss or one delayed by three hours or one day" (Loewenstein,
*Economic Journal* 1987, p. 668).

Anticipation is not on the list under *What a failure would point at*.
That list is about two single dated ends. With anticipation, the later
option is not a single end. The claim's docstring books it as a bundle
(the second item of its *Does not say*). In the Lean,
each end has one date (`attained`). The looking forward runs from now
until the kiss, so it cannot have the kiss's date. It is an end of its
own. The later option is then a bundle: the looking forward and the
kiss. The claim says nothing about a bundle.

That booking has the shape of Rothbard's ice, under *Who decides "the
same satisfaction"* above: what was preferred later was something
else. Such a booking is either a diagnosis or an escape. A diagnosis
points at a difference that can be shown. An escape reads the
difference off the very choice it is meant to explain. One test tells
them apart. A diagnosis meets both parts:

- The difference is something other than the date.
- It is shown by evidence other than that choice.

A difference read off the choice brings back Rothbard's reading of
the ice. On that reading, no preference for the later can count
against the claim. For the ice, the test is met on Mises's ground: the
processes of conservation and of production above. On Rothbard's
ground, "different (and greater) satisfactions", the test is not met: that difference
is read off the preference.

For the kiss, the only evidence of the looking forward is the price
named for the later kiss. That price is the choice being explained. So
the test is not yet met, and the kiss is undecided. This page takes
sameness as the default, and the reading is the project's: absent a
shown difference, a kiss now and the same kiss later are the same
satisfaction. On that reading:

- If the looking forward is shown some other way, the later option
  was a bundle. The claim says nothing about it.
- If it is not shown, a student who named a higher price for the
  later kiss ranks the same satisfaction higher later. Then the kiss is a counterexample to the claim.

This page cites no evidence of the looking forward apart from the
price. Such evidence may still be found. So the kiss is undecided, not
a counterexample.

The pain of waiting for a pain is dread. It is no case against the
claim. The claim speaks of satisfactions. A choice between pains gives
it no pair to speak of. In a study of dread (Berns et al., *Science*
2006), some people, given the choice, preferred a stronger shock
sooner to a weaker one later. Dread runs instead against the
economists' model of discounted utility. Loewenstein says that model "asserts that people
prefer to delay undesirable outcomes whenever possible" (p. 668). So
dread is an anomaly for that model, not for this claim.

The study of dread matters here for another reason. It measured
anticipation apart from the choice. People waiting for an electric
shock were scanned. "Even when no decision was required, these extreme
dreaders were distinguishable from those who dreaded mildly". The
extreme dreaders were the ones who, given the choice, "preferred to
receive more voltage rather than wait" (abstract). So a measure taken
with no choice to make lined up with the later choice. The abstract
says only that the scan finding "suggests" where dread comes from. But it is the kind
of evidence the test asks for. It is about dread, not savouring
(looking forward to a pleasure), so it does not settle the kiss. No measure of that kind is cited for
savouring.
