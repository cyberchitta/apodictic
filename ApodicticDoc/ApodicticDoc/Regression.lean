import VersoManual
import Apodictic

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open Apodictic

set_option pp.rawOnError true
set_option verso.code.warnLineLength 0

#doc (Manual) "The regression theorem" =>
%%%
file := "Regression-theorem"
tag := "regression"
%%%

The regression theorem is the fourth target. It is Mises's account of
where a medium of exchange can come from: "no good can be employed for
the function of a medium of exchange which at the very beginning of its
use for this purpose did not have exchange value on account of other
employments" (*Human Action*, ch. XVII, §4). It was chosen because a
case is pressed against it. Some media came into use inside a monetary
economy. Bitcoin is one of them. Their first buyers paid money for
them. What the theorem requires of such a medium depends on how its
terms are read. Here each reading is written separately in Lean. So a
move from one reading to another is a change of hypothesis, and the
change shows in a signature. The end of the page takes three versions:
a broad and a narrow reading of Mises's "other employments", and
Rothbard's barter version. For each, the page says what it asks of a
medium whose first buyers paid money.

The theorem has two halves, and only one is here. It is the genetic
half, about a medium's origin. The other half says that today's
purchasing power is formed from yesterday's. That half is about
quantities, and nothing below has any. And the theorem is about any
medium of exchange, not only money: "For all that is to be predicated
of money is valid for every medium of exchange" (ch. XVII, §1).

*A medium, by belief.* Mises's medium of exchange is a good wanted "to
keep it as a medium of exchange and to give it away at need in a later
act of exchange" (ch. XVII, §4). To say so, the vocabulary grows by one
bare relation (`Onward`). An end is *onward* for a good when the man
would reach it by giving that good itself away in a later trade.

{docstring Apodictic.MediumFrame}

A man appraises a good as a medium when he believes it serves some
onward end (`MediumFrame.AppraisesAsMedium`). Two other definitions
were available. Neither is used:

- One calls a good a medium when its price is being appraised. Then a
  medium would have a price behind it by the meaning of the word. The
  regress would be true by definition.
- The other waits for an actual later trade. But take a man who holds
  a good meaning to pass it on. He already demands it as a medium,
  whether or not the trade comes.

So demand in anticipation counts.

{docstring Apodictic.MediumFrame.AppraisesAsMedium}

A good, here, is a kind, such as gold or salt. It is not a unit of a
kind. The regress is about the kind. A coin minted today was never
traded before, and the theorem is not about that coin.

The regress runs back through what happened. So there is a record of
it (`History`). The record holds the exchanges made on each day. Days
are counted from a first one. The Lean numbers that first day 0. The
example below keeps Rothbard's numbers, so his day 1 is the record's
day 0.

{docstring Apodictic.History}

Three things are read off the record. The theorem comes in two forms,
a negative and a positive, stated in these terms under *The regress*
below:

- A man acquired the good on a day, giving another good for it
  (`History.AcquiredAgainst`). Most of the conditions below are about
  these acquisitions.
- Someone acquired the good on a day for an end other than passing it
  on (`History.DirectAcquisitionAt`). Any end other than passing it on
  counts. That is the broad reading of Mises's "other employments". A
  narrower one comes under *Two readings of "other employments"*
  below. The positive form concludes that such an acquisition
  happened. A condition of the negative form (`noDirect`) says that
  none did.
- On a day, someone appraises the good as a medium
  (`History.MediumAt`). The negative form concludes that this does not
  happen. The positive form starts from it.

{docstring Apodictic.History.AcquiredAgainst}

{docstring Apodictic.History.DirectAcquisitionAt}

{docstring Apodictic.History.MediumAt}

*Indirect exchange needs no new claim.* Take a man who trades for a
good only to pass it on. He ranks what he expects to reach by passing
it on above what the good he gave could do. That is the exchange
theorem again ({ref "exchange"}[Exchange]), with onward ends counted like any others
(`Regression.indirect_ranks_onward_ends`). It carries the same claim
and conditions as the exchange theorem. It adds one condition: that he
wants the good for nothing else (`Trade.PurelyIndirect`). No theorem
of the regress below uses it. It shows that a trade for a medium is
already covered by the exchange theorem.

{docstring Apodictic.Trade.PurelyIndirect}

{docstring Apodictic.Regression.indirect_ranks_onward_ends}

*The claim.* The hinge of the theorem is a sentence about judgment.
The man considering money "cannot form a judgment about the future
purchasing power of money otherwise than by looking at its
configuration in the immediate past". And so "A medium of exchange
without a past is unthinkable" (ch. XVII, §§4, 8). Mises's premise
shuts out every other ground of judgment. The library does not follow
him that far. The claim is appraisal from the past
(`AppraisalFromPast`). Its docstring says what the claim asserts.
Under *Does not say*, it says what the claim leaves out.

{docstring Apodictic.AppraisalFromPast}

*Rothbard's gold.* Rothbard tells the regress with gold (*MES*,
pp. 272–74). It is the example used below. In his figure, "a system of
barter prevails on days 1, 2, and 3, and gold is used as a medium of
exchange on day 4 and thereafter" (p. 274). In the days of barter,
"gold is used only for direct consumption or production purposes and
not as a medium of exchange" (p. 274). His instance of a direct use is
"the use of gold for ornaments" (p. 272). We read his story through
the definitions above. On that reading, nobody appraises gold as a
medium on days 1 to 3. Someone does on day 4.

*The regress.* Mises states his conclusion in the negative. The
negative form carries one claim. The positive form, below, carries
two. Say that before a given day nobody acquired the good for an end
other than passing it on. Then on that day nobody appraises it as a
medium. In the
example, say nobody acquired gold before day 4 for an end other than
passing it on. Then on day 4 nobody appraises gold as a medium:

{docstring Apodictic.Regression.no_medium_without_direct_acquisition}

```lean (name := manifestRegression)
#manifest Regression.no_medium_without_direct_acquisition
```
```leanOutput manifestRegression
manifest of Apodictic.Regression.no_medium_without_direct_acquisition

  praxeological claims:
    appraisal : AppraisalFromPast history m

  situational conditions:
    begins : history.BeginsBeforeMedium m
    purposive : history.AcquisitionsPurposive m n
    noDirect : ∀ k < n, ¬history.DirectAcquisitionAt k m

  vocabulary (what the claims are about):
    praxis : MediumFrame
    history : History praxis
    m : praxis.Means
    n : ℕ

  logical background: []

  (1 trailing binders belong to the conclusion, not the signature)
```

The manifest holds one claim and three conditions. The third
(`noDirect`) is the hypothesis Mises's sentence itself states. The
other two conditions are not in his sentence.

The proof steps back one acquisition at a time. Each step rests on the
claim and the conditions:

- Someone appraises the good as a medium on a day after the first.
  The claim (`AppraisalFromPast`) gives an exchange of the good on an
  earlier day. So someone acquired it on that day.
- The second condition (`History.AcquisitionsPurposive`, below) gives
  an end he acquired it for.
- Say that end is onward. Then he believed the good served an onward
  end. So he appraised it as a medium on that earlier day, and the
  same step applies to him.
- Say that end is not onward. Then his was an acquisition for an end
  other than passing the good on. The third condition (`noDirect`)
  says there was none.
- The steps cannot go on for ever. Each lands on an earlier day, and
  days are counted from a first one.
  The first condition (`History.BeginsBeforeMedium`, below) says
  nobody appraises the good as a medium on that first day.

The claim (`AppraisalFromPast`) fails if someone appraises the good as
a medium on a day after the first, and the good changed hands on no
earlier day of the record. In the example it holds, on our reading.
Gold changed hands in barter on days 1 to 3.

The first condition is that the regress ends
(`History.BeginsBeforeMedium`). Counting days from a first one
supplies half of that. From any day there are finitely many days back.
The other half is assumed: on the first day of the record, the good is
not yet a medium. Both authors assert it. Neither argues it. In the
example, the first day is Rothbard's day 1, a day of barter. The
condition fails if someone appraises the good as a medium on the
record's first day. A record of gold that began on day 4 would fail
it.

{docstring Apodictic.History.BeginsBeforeMedium}

The second condition is that whoever acquired the good wanted it for
something (`History.AcquisitionsPurposive`). The proof needs it at
every step back. Take an acquirer who believed the good served no end
at all, not even resale. He neither holds a medium nor uses the good
directly. So the regress stops at him with nothing to show. We found
no passage in either author that states the condition. It fails if
someone acquired the good before the day in question, believing it
served no end at all. In the example, that is someone who took gold
before day 4 believing it good for nothing. Rothbard's story leaves no
room for him if "used only for direct consumption or production
purposes" (p. 274) covers every acquisition. That reading is ours.

{docstring Apodictic.History.AcquisitionsPurposive}

*The positive form, and what it adds.* Turned round, the theorem says
this. Say the good is a medium on some day. Then on an earlier day,
someone acquired it for an end other than passing it on. And the proof
finds that acquisition. In the example, gold is a medium on day 4. So
someone acquired gold on day 1, 2 or 3 for an end other than passing
it on. On our reading of Rothbard's story, that could be gold taken in
barter for ornaments, say. The positive form needs one claim more
(`TwoPartialDemands`).

{docstring Apodictic.Regression.direct_acquisition_before}

```lean (name := manifestRegressionPositive)
#manifest Regression.direct_acquisition_before
```
```leanOutput manifestRegressionPositive
manifest of Apodictic.Regression.direct_acquisition_before

  praxeological claims:
    twoDemands : TwoPartialDemands praxis m
    appraisal : AppraisalFromPast history m

  situational conditions:
    begins : history.BeginsBeforeMedium m
    purposive : history.AcquisitionsPurposive m n
    medium : history.MediumAt n m

  vocabulary (what the claims are about):
    praxis : MediumFrame
    history : History praxis
    m : praxis.Means
    n : ℕ

  logical background: []
```

At each step back, the proof meets an acquirer and the end he wanted
the good for. If the end is onward, the regress goes on. If it is not,
the regress has arrived. The negative form never has to decide which.
It concludes a denial: nobody appraises the good as a medium. So it is
enough that either answer leads to a contradiction. A non-onward end
contradicts its third condition (`noDirect`). An onward end makes the
acquirer an appraiser on an earlier day, and the same argument rules
that out. Ruling out both answers needs no decision between them. The
positive form must hand over the acquisition. So at each step it must
know which answer holds. Nothing in the vocabulary decides that. A sentence of
Mises's own decides it: "Thus the demand for a medium of exchange is
the composite of two partial demands: the demand displayed by the
intention to use it in consumption and production and that displayed
by the intention to use it as a medium of exchange". Read the two
parts as leaving nothing over. Then the composite is the statement
that each end is onward or is not. That statement is a case of the law
of excluded middle. With excluded middle, every question would count
as having a yes-or-no answer, whether or not anything decides it (see
{ref "manifest"}[The manifest], on `Classical.choice`). Proofs that do
without excluded middle are called constructive. The library's
theorems are constructive. The one exception is the file of small
frames (`Consistency.lean`; see {ref "reading"}[How to read it]). So
the statement enters as a named claim (`TwoPartialDemands`), not as
logic.
The sentence is Mises's. Reading "composite" as leaving nothing over
is ours.

{docstring Apodictic.TwoPartialDemands}

Without the claim, what is shown is weaker
(`Regression.partial_demands_not_not_exhaust`). No end the good serves
is outside both parts. That is a double negation: it is not the case
that the end is in neither part. Without excluded middle, it does not
say which part the end is in. With the claim, every end the good
serves is shown to be in one part or the other
(`Regression.partial_demands_exhaust`):

{docstring Apodictic.Regression.partial_demands_not_not_exhaust}

{docstring Apodictic.Regression.partial_demands_exhaust}

One thing is not proved in either form: that there was a *last* day of
barter. That is a day before which the good was no medium, and after
which it was. Rothbard's story has one. It is day 3 of his figure
(p. 274): "the last day of barter, the day before gold began to be used
as a medium of exchange" (p. 273). Proving a last day needs one thing
decided for each day: whether the good is a medium on that day. The
claim (`TwoPartialDemands`) decides less. It decides, for each end,
whether that end is onward. Whether the good is a medium on a day asks
something else: whether some agent, that day, believes it serves some
onward end (`History.MediumAt`). That is a question about every agent
and every end at once. No claim here decides it. It would take
excluded middle for that question too. The claim grants excluded
middle for no other question (its *Does not say*, item 4).

*Two readings of "other employments".* In the theorems above, an end
other than passing the good on is any such end. The direct part of the
demand is whatever is not onward. Mises names something narrower: "the
services it can render directly to consumption or production". He does
not say which ends those are. And the library sorts no ends. So the
narrow reading is a condition (`History.OtherEmploymentsNarrow`).
Whoever applies the theorem supplies the ends he counts as consumption
or production. The condition says that every other employment the
good was acquired for was one of them. It fails if someone acquired
the good before the day in question for an end that is not onward and
is outside them. In the example, that is someone who took gold before
day 4 for a game, say. For day 4, in Rothbard's story it holds: in
the days of barter gold is used "only for direct consumption or production
purposes" (p. 274). Reading his "purposes" as the acquirers' ends is
ours.

{docstring Apodictic.History.OtherEmploymentsNarrow}

{docstring Apodictic.Regression.narrow_acquisition_before}

The narrow theorem adds nothing but the condition. It is the broad
positive form, with the condition applied to the acquisition that form
finds. The library also states the narrow negative form
(`Regression.no_medium_without_narrow_acquisition`). Take the ends
supplied as consumption or production, leaving out passing the good
on. Say that before a given day nobody acquired the good for one of
them. Then, given the condition, nobody appraises it as a medium that day.
It too is the broad form with the condition applied.

*Rothbard's two versions.* Rothbard states the origin twice, and
differently:

- In *MES*, a medium "can arise only out of a commodity previously
  used directly in a barter situation, and therefore having had an
  array of prices in terms of other goods" (p. 275).
- In *Power and Market*, "no money can be established on the market
  except as it can be exchanged for a previously existing money (which
  in turn must have ultimately related back to a commodity in barter)"
  (*MES* ed., p. 1021).

The first version adds a clause to the conclusion. The clause is that
the earlier acquisition for an end other than passing the good on was
made against a good not then a medium. The library does not derive
that clause from its claims. It takes it as a condition on every
earlier acquisition of the good (`History.FormedInBarter`). The conclusion's clause is that condition,
applied to the one acquisition the regress finds. In the example, we
read Rothbard's days 1 to 3 as having no medium at all. Then nothing
given for gold before day 4 was a medium, and the condition holds. It
fails if, on some day before the day in question, the good was
acquired against a good that someone then appraised as a medium. A
good bought with money before that day fails it:

{docstring Apodictic.History.FormedInBarter}

{docstring Apodictic.Regression.barter_origin}

```lean (name := manifestBarterOrigin)
#manifest Regression.barter_origin
```
```leanOutput manifestBarterOrigin
manifest of Apodictic.Regression.barter_origin

  praxeological claims:
    twoDemands : TwoPartialDemands praxis m
    appraisal : AppraisalFromPast history m

  situational conditions:
    begins : history.BeginsBeforeMedium m
    purposive : history.AcquisitionsPurposive m n
    barter : history.FormedInBarter m n
    medium : history.MediumAt n m

  vocabulary (what the claims are about):
    praxis : MediumFrame
    history : History praxis
    m : praxis.Means
    n : ℕ

  logical background: []
```

The second version is a theorem about the prior money
(`Regression.prior_money_relates_back`). Rothbard's case is Germany
after its inflation of 1923. It could found "a new currency based on
exchanges with other pre-existing moneys (gold or foreign paper)"
(p. 1021). The theorem runs as follows. Say the new medium is a
medium on some day. Then it was acquired, on an earlier day, against
some good. Say that good was then a medium itself. Then, before that
day, someone acquired that good for an end other than passing it on.
This delivers less than the parenthesis says. It gives an earlier
acquisition of that good for an end of its own. It does not give that
the acquisition was in barter. And the theorem carries both claims, and the two
conditions on the record's start and on purposive acquisitions
(`History.BeginsBeforeMedium`, `History.AcquisitionsPurposive`), for
every good. Its docstring says why. So it assumes, among other things,
that on the record's first day nobody appraises any good at all as a
medium.

{docstring Apodictic.Regression.prior_money_relates_back}

The detour through the prior money is not needed for the new medium.
Take the broad reading. The positive form already concludes, for the
new medium itself, an earlier acquisition for an end other than
passing it on. It concludes this whatever was paid for the new medium.
The regress follows the acquirers' ends, never what they gave. The
prior money's history adds a conclusion about the prior money.

*"Its own past price."* Mises's exclusive premise is that the
appraisal rests on the good's own past price. That premise would best
be a condition separate from the claim. Then a failure could be laid
to one or the other. Here it is not kept separate, because the
vocabulary has no relation for "rests on". Nothing in it links an
appraisal to an exchange the appraisal was formed from. Nor does the
vocabulary have quantities: no prices, no purchasing power. An
appraisal is a belief that the good serves an onward end
(`MediumFrame.AppraisesAsMedium`). It has no size. What can be stated is that an
exchange of the good came earlier (`History.OwnPastPrice`). And that
is the claim again (`Regression.ownPastPrice_of_claim`).

{docstring Apodictic.History.OwnPastPrice}

{docstring Apodictic.Regression.ownPastPrice_of_claim}

*A frame with a medium.* The library builds one frame to test that
the hypotheses can hold together. In it, a good is first believed fit only for eating. From the next
day, it is also believed fit for passing on. In this frame both claims
hold. So does every condition of three positive forms, for the second day:
the broad one, the barter one and the narrow one. And on the second day someone
appraises the good as a medium. So those three theorems do not hold
merely because nothing meets their hypotheses (see
{ref "reading"}[How to read it], on frames). The negative forms are not tried on this frame.
The broad negative form's third condition (`noDirect`) fails here for every day after the
first: on the first day, the good is acquired for eating. The test is
thin, and it is worth saying where:

- There is one agent. So the acquirer the regress finds is the same
  man who appraises the good as a medium.
- The good is exchanged against itself, once a day. So nothing but
  the good itself is ever given for it. The barter theorem is tried
  for the second day. So its condition (`History.FormedInBarter`)
  looks only at the first day's exchange. It holds only because the
  good is no medium on that day. The
  prior-money theorem (`Regression.prior_money_relates_back`) is not
  tried on this frame.
- Nothing in the frame is ranked. So no theorem that concludes a
  ranking is tried here, the indirect-exchange theorem
  (`Regression.indirect_ranks_onward_ends`) among them.

*What a failure would point at.* Suppose a good is a medium. And no
earlier acquisition of it for an end other than passing it on is to
be found. The positive form concludes such an acquisition from the good's being
a medium. So not all
of its other hypotheses held. The list is where to look. The second
claim (`TwoPartialDemands`) is taken up after the list. A failure of
one of the others would show up as one of these:

- The record began inside a monetary economy, with the good already a
  medium on its first day (`History.BeginsBeforeMedium`).
- Someone took the good believing it good for nothing
  (`History.AcquisitionsPurposive`).
- The record is missing an exchange that happened. A missing exchange
  can make only the first claim (`AppraisalFromPast`) fail: it is the
  one hypothesis that asks the record for an exchange. Then the claim
  fails of the record.
  It may still hold of the complete record.
- The first claim failed (`AppraisalFromPast`). Someone appraised the
  good as a medium when it had never changed hands. He might have done
  so on an issuer's pledge, say, or an edict.

The second claim (`TwoPartialDemands`) is not on that list. No case
can be brought against it. In the regress, a case would be an end the
good serves that is in neither part. The double negation above shows,
with no claim at all, that there is no such end
(`Regression.partial_demands_not_not_exhaust`). The regress looks only
at ends the good is believed to serve. What the claim adds is the
right to say which part. Without it, the negative form still stands.

Buying a good to resell it is not on that list as an escape. A man who
holds a good in order to sell it believes it serves an onward end. So
he already appraises it as a medium. And the regress asks for an
acquisition earlier than his.

*Two cases where the first claim fails.* The library builds two small
frames, each with a record, in which the first claim
(`AppraisalFromPast`) fails. Both are invented. Neither is a report of a
real coin. Days are numbered as the Lean numbers them, from day 0. The
positive form's other hypotheses hold in both, on every day from day 1:

- The second claim (`TwoPartialDemands`) holds. Each end in the frame is
  onward for the coin or is not.
- On day 0 nobody believes the coin serves any end. So nobody appraises
  it as a medium that day (`History.BeginsBeforeMedium`).
- Whoever buys the coin believes, that day, that it serves some end
  (`History.AcquisitionsPurposive`).
- From day 1 on, someone appraises the coin as a medium
  (`History.MediumAt`).

So the first claim is the only hypothesis that fails. In both frames the
coin is paid for in dollars. But there the dollar is only a good wanted for
using up. Nobody appraises it as a medium. So neither frame shows a coin
bought with money.

*A coin wanted only for passing on.* On day 0 nothing is traded. From
day 1 on, everyone believes
the coin serves passing on, and nothing else. On each of those days a
holder buys a coin from the issuer for a dollar.

- The coin is a medium on day 1. It had not changed hands before then.
  So the first claim fails.
- Nobody ever acquires the coin for an end other than passing it on. So
  the conclusion of the positive form is false on every day the coin is
  a medium.

{docstring Apodictic.Model.NoPastMedium.not_appraisalFromPast}

{docstring Apodictic.Model.NoPastMedium.no_direct_acquisition_before}

Take a new stablecoin: a coin its issuer promises to redeem for a
dollar. It would be such a case if everyone who bought it, from the
first sale on, wanted it only for passing on. The frame leaves the
promise out. The vocabulary for media of exchange (`MediumFrame`) has no
term that says one good is a promise of another.

There is an Austrian-flavored reply, given here in our words. It says
the doctrine was never about promises of an existing money. Such a coin borrows the
dollar's past: the dollar changed hands before, and the coin is a
promise of dollars. But the claim in the library
(`AppraisalFromPast`) covers every medium of exchange, promises
included. To take the reply up, the theorem would carry a further
condition: that the good is not such a promise. The condition would need
a new term in the vocabulary, and it would show in the signature.

*A bet beside a direct use.* From day 1 on, a bettor believes the coin
serves passing on: he would get one in order to sell it later. He makes no trade. The
claim is about what a man believes, so he need not hold a coin. From the same day a tester wants
the coin for a test, and for nothing else. Each day he buys one from
the issuer for a dollar. On day 0 nothing is traded.

- The bettor appraises the coin as a medium on day 1. It had not
  changed hands before then. So the first claim fails again.
- On day 1 the conclusion of the positive form is false. Nobody had
  acquired the coin on an earlier day.
- From day 2 on the conclusion is true. The tester acquired the coin on
  day 1, for the test. The first claim is false of this record all the
  same. So a true conclusion does not show that the claim held.

{docstring Apodictic.Model.MixedMotives.conclusion_fails_day_one}

{docstring Apodictic.Model.MixedMotives.conclusion_holds_later}

So a direct use of the good does not by itself make the first claim
hold. The claim asks for an exchange on an earlier day. In this case the
direct use first led to an exchange on day 1. The bettor already
appraised the coin as a medium that day. So the exchange came too late.

The conclusion's failure on day 1 is no accident of this case. In any
record, an acquisition is itself an exchange. So where a good has not
changed hands, nobody has acquired it for an end other than passing it
on:

{docstring Apodictic.Regression.no_direct_acquisition_of_no_exchange}

Now say someone appraises the good as a medium on a day after the first,
and it changed hands on no earlier day. Then the first claim fails. And
the conclusion is false of that day too.

One limit applies to both cases, and to any real record. The record
holds exchanges only. A man who makes a coin and keeps it, for a test or
for a bet, leaves nothing in it. So the theorem cannot count his use as
an earlier acquisition.

For a medium whose first buyers paid money, the versions come apart:

- Rothbard's barter version is silent: it says nothing of such a
  medium. Its condition (`History.FormedInBarter`) fails wherever the
  good was bought with money before the day in question.
- The broad theorem is not silent on that account, since it never
  asks what was paid. Say the record begins before the good is a
  medium (`History.BeginsBeforeMedium`), and every acquisition was for
  some end (`History.AcquisitionsPurposive`). Then the theorem asks a question
  about the early acquirers. Did some early acquirer want the good for
  an end other than passing it on? Say the record shows none before a
  day on which the good is a medium. Then, by the negative form, the
  claim (`AppraisalFromPast`) failed. It failed of the record. If the
  record is complete, it failed of the complete record too. If the
  record misses an exchange, the failure may be the record's alone.
- The narrow theorem asks more: that what they wanted it for was
  consumption or production. It says nothing where the good was first
  wanted for a game, a cause, or a test.

This page does not answer these questions for Bitcoin. Nor does it say
whether the claim fails for it.
