import VersoManual
import Apodictic

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open Apodictic

set_option pp.rawOnError true
set_option verso.code.warnLineLength 0

#doc (Manual) "Exchange" =>
%%%
file := "Exchange"
tag := "exchange"
%%%

Terms such as library, docstring, claim, condition, linter and frame
are explained under {ref "reading"}[How to read it].

The law of marginal utility is one target. Exchange is the second. It
was chosen for what it can diagnose. The tradition leans on few
conclusions more than this one: both parties to a voluntary exchange
benefit. Read as a statement about what each party expects when he
trades, it is hard to fault. Read as a statement about how the trade
turns out, it plainly misses some real trades. The buyer may have been
mistaken about what he bought. Or he may regret it. So there are two
questions. Which reading do Rothbard's words commit him to? And where
the second reading misses, which assumption fails?

Rothbard states the doctrine in one paragraph (*MES*, p. 85). The
paragraph says four things:

- Why people trade: "both people make it because they expect that it
  will benefit them; otherwise they would not have agreed to the
  exchange."
- When they can. The two goods must "have reverse valuations on the
  respective value scales of the two parties". That is, each ranks the
  other's good above his own. This must hold "before making the
  exchange".
- What they must know: "each of the parties knows of the existence of
  the other and the goods that he possesses."
- The result: "After the exchange is made, both A and B have shifted to
  a higher position on their respective value scales."

The analysis this paragraph belongs to is confined to "actions that
are purely voluntary" (p. 85).

*The bridge.* "Otherwise they would not have agreed" infers what a man
prefers from what he does. That is demonstrated preference
(`DemonstratedPreference`). Its docstring is given in full under
{ref "claims"}[The claims]. The law of marginal utility never needed it:
no theorem under {ref "marginal-utility"}[Marginal utility] carries it.
Exchange cannot do without it. Every exchange theorem below runs back from what was done to
what was preferred, and each one carries the bridge. Three things mark
how it is stated:

- It is stated of one trade, not of action in general.
- It ranks whole holdings, not single goods. The holding he chose is
  everything else he owns, with the good he gets. It is ranked above
  what refusing would have left him with. In a voluntary trade
  (`Trade.Voluntary`, below), what refusing would have left him with is
  everything else he owns, with the good he gives.
- It counts each holding by what the man believes its goods can do. It
  takes his beliefs at the moment of trading.

*How goods count.* The third point above is how goods enter at all. Rothbard
sets the value scales out as a table. It has two columns, one per party.
The columns rank goods: A's column puts "(Good Y)" first and "Good X"
second. "Parentheses around the good indicate that the party does not
have it in his stock" (p. 85). The library ranks ends, not goods. So a good counts here for the
ends the man believes it can serve (`ActionFrame.ServedBy`). "A values
the typewriter above the vase" is read as "A prefers what he believes
the typewriter can do to what he believes the vase can do". No doctrine
of how goods take their value from ends is assumed.

But counting a good this way is a choice. It has two consequences:

- A good counts for every end he believes it could serve. It does not
  count only for the one it would be put to. The definition
  (`ActionFrame.ServedBy`) asks only what he believes a good can serve.
- A holding counts as the set of those ends. So two goods that serve
  the same end count for it once.

The substitutes condition below
(`Trade.KeptServesOtherEnds`) says that nothing he keeps is believed to
serve an end either traded good serves. Each consequence above has a
case where it matters:

- A good counts for an end it could serve but would not be put to.
  Then the trade ranks what the goods could do, not what they would
  be put to. No condition answers to this case.
- A kept good is believed to serve an end a traded good serves too.
  Then the substitutes condition fails, since it says no kept good is
  believed to serve such an end.

Three definitions follow. The first gives the ends a set of goods is
believed to serve (`ActionFrame.ServedBy`). The second is one party's
side of a trade (`Trade`). The third is an exchange: two trades, each
party giving what the other gets (`Exchange`). `Trade` and `Exchange` leave out any
condition no proof uses. Five such conditions are listed after the
theorems.

{docstring Apodictic.ActionFrame.ServedBy}

{docstring Apodictic.Trade}

{docstring Apodictic.Exchange}

*Reverse valuations follow, given a claim and three conditions per party.* Take Rothbard's own case: "If
A has a vase and B a typewriter, if each knows of the other's asset, and
if A values the typewriter more highly, and B values the vase more
highly, there will be an exchange" (p. 86). Rothbard runs from the
valuations to the exchange. The theorem runs back, from the exchange to
the valuations. Say the exchange is made, and the claim and conditions
below hold.
The theorem (`MutualBenefit.reverse_valuations`) concludes the
following. A ranks the typewriter above the vase. B ranks the vase above
the typewriter. Each ranks on his own scale, by his own beliefs, at the
time of his trade. Put generally, each party ranks the good he got
above the good he gave:

{docstring Apodictic.MutualBenefit.reverse_valuations}

```lean (name := manifestExchange)
#manifest MutualBenefit.reverse_valuations
```
```leanOutput manifestExchange
manifest of Apodictic.MutualBenefit.reverse_valuations

  praxeological claims:
    demonstratedA : DemonstratedPreference exchange.first
    demonstratedB : DemonstratedPreference exchange.second

  situational conditions:
    voluntaryA : exchange.first.Voluntary
    voluntaryB : exchange.second.Voluntary
    separableA : exchange.first.SeparableFromRest
    separableB : exchange.second.SeparableFromRest
    uniqueA : exchange.first.KeptServesOtherEnds
    uniqueB : exchange.second.KeptServesOtherEnds

  vocabulary (what the claims are about):
    praxis : ActionFrame
    exchange : Exchange praxis

  conditions carried by the vocabulary (not binders: discharged by
  whoever supplies the argument):
    exchange.swap_gives : exchange.second.gets = exchange.first.gives
    exchange.swap_gets : exchange.second.gives = exchange.first.gets

  logical background: [propext, Quot.sound]
```

The manifest lists what the theorem takes, sorted by kind (see
{ref "manifest"}[The manifest]). Its last group is the conditions
carried by the vocabulary. It is taken up below. The rest is one claim and three
conditions per party. Rothbard's table shows none of the conditions.
Here they are for A. B's are the same, with the goods swapped. Each can
fail.

The claim is the bridge (`DemonstratedPreference`). It fails if A traded
against his own ranking at the time.

The first condition is that the trade was voluntary (`Trade.Voluntary`).
It fails if A handed over the vase under a threat. The bridge holds of a
robbery too. The victim prefers handing over his wallet to what refusing
would cost him. What it then shows is a ranking of his wallet against
the threat. It does not rank his wallet against anything he got. So a
trade records what refusing would have left the man with, alongside the
goods. A trade is voluntary when refusing would have left him with
exactly what he held before the trade. Rothbard
rests the inference on exactly this: "The only reason we know that A and
B benefit from an exchange is that they voluntarily make the exchange"
(p. 1239).

{docstring Apodictic.Trade.Voluntary}

The other two conditions are what it costs to talk about two goods at
all. The trade ranks whole holdings. The table ranks two goods. To get
from one to the other, the rest of what the man owns must stay out of
it. Rothbard's table says nothing of what else A owns. The theorem adds
two conditions for that. They fail in two opposite ways:

- A preference between the two holdings carries down to the two goods
  (`Trade.SeparableFromRest`). It fails for complements, goods that are
  worth more together. A left shoe is worth little without the right
  one.
- Nothing he keeps is believed to serve an end either traded good serves
  (`Trade.KeptServesOtherEnds`). It fails for substitutes. Take a man
  with two umbrellas who trades one away. He gives up nothing the other
  cannot do. So the trade shows no ranking of the umbrella at all.

Rothbard's case is "unique goods with a supply of one unit" (p. 86).
That phrase rules out a second unit of the same good. It does not rule
out a different good that serves the same end, so it falls short of
the substitutes condition (`Trade.KeptServesOtherEnds`). Nor does it
rule out complements. A unique left shoe is still worth little without
the right one.

The first docstring below compares separability with independence of
uses (`IndependentUses`). That is a condition the law of marginal
utility carries, explained under {ref "conditions"}[The conditions].

{docstring Apodictic.Trade.SeparableFromRest}

{docstring Apodictic.Trade.KeptServesOtherEnds}

*What does no work.* Knowledge of the other party is a condition for a
trade to happen. Every theorem here starts from a trade that did happen.
So knowledge does no work. It is not among the theorems'
hypotheses, the claims and conditions a theorem takes. The
unused-argument linter reports any hypothesis no proof uses, and a
report fails the build. If knowledge were added as a hypothesis, the
linter would report it. The linter can be switched off for a theorem,
or silenced for one hypothesis. No exchange theorem is treated so (see
{ref "manifest"}[The manifest]).

*"Shifted to a higher position" — on which scale?* The same question
came up under {ref "ladder-history"}[The ladder as a history]. Is the
position judged on the scale of the moment he acted, or on a later one?
Here too there are those two readings. What differs is what the later
reading assumes. The reading under *The ladder as a history* did not
assume a constant scale,
either as a claim or as a condition. Here constancy of the scale enters as
a condition, for one pair of holdings only (`Trade.RankingHolds`). It
enters because the later-judged result needs it. Without it that
result can fail, as a model below shows. That result also takes a
second condition, on beliefs (`Trade.BeliefsHold`), given below.

Judged on the scale and the beliefs of the moment of trading, Rothbard's
result is a theorem (`MutualBenefit.better_off_judged_at_trade`). It is
a short one: the bridge plus voluntariness. On that reading, "benefit"
is demonstrated preference in a voluntary trade, and nothing more.

{docstring Apodictic.MutualBenefit.better_off_judged_at_trade}

Judged afterwards, it is a second theorem
(`MutualBenefit.better_off_judged_later`). Take the vase and the
typewriter again. The conclusion is about A at some later moment. On his
later scale, he prefers his holding with the typewriter to his holding
with the vase. Both holdings are counted by what he then believes. The
theorem takes one claim and three conditions. Each can fail:

- The bridge (`DemonstratedPreference`). It fails if A traded against
  his own ranking at the time.
- The trade was voluntary (`Trade.Voluntary`). It fails if A handed over
  the vase under a threat.
- His beliefs about the goods hold (`Trade.BeliefsHold`). Later, every
  good in the trade is believed to serve exactly what it was believed to
  serve when the trade was made. It fails if A comes to believe the
  typewriter does nothing. Rothbard's paragraph does not say either way. The theorem
  adds it as a condition.
- His ranking of the two holdings holds (`Trade.RankingHolds`). It fails
  if A comes to want the vase back. Rothbard's paragraph does not say
  either way. The theorem adds it as a condition.

Judging afterwards needs the last two. Judging at the trade does without
them. Each answers to one way the later result fails. The beliefs
condition fails on a change of belief. The ranking condition fails on
regret. The theorem and its manifest come first, then the two
conditions:

{docstring Apodictic.MutualBenefit.better_off_judged_later}

```lean (name := manifestBenefit)
#manifest MutualBenefit.better_off_judged_later
```
```leanOutput manifestBenefit
manifest of Apodictic.MutualBenefit.better_off_judged_later

  praxeological claims:
    demonstrated : DemonstratedPreference trade

  situational conditions:
    voluntary : trade.Voluntary
    beliefsHold : trade.BeliefsHold later
    rankingHolds : trade.RankingHolds later

  vocabulary (what the claims are about):
    praxis : ActionFrame
    trade : Trade praxis
    later : praxis.Time

  logical background: [propext, Quot.sound]
```

{docstring Apodictic.Trade.BeliefsHold}

{docstring Apodictic.Trade.RankingHolds}

Both are needed. A small made-up model shows that each is. The model is
a frame, in the library's word. It is Rothbard's vase and typewriter, in two
variants:

- In one, A comes to believe the typewriter does nothing. His beliefs
  about it change. His ranking does not.
- In the other, A comes to want the vase back. His beliefs stay. His
  ranking turns.

In each, A's trade is voluntary. It demonstrates what the bridge says.
In neither is A better off by his later lights.

{docstring Apodictic.Model.later_without_beliefs_fails}

{docstring Apodictic.Model.later_without_ranking_fails}

There is a third variant, where nothing changes. In it, every claim and
condition of `reverse_valuations` and of `better_off_judged_later`
holds of both parties' trades. So the exchange can be handed to
`reverse_valuations`. Each party's trade can be handed to
`better_off_judged_later`. That shows the conditions of each theorem
can all hold at once. So neither theorem is vacuous. The docstrings
call this non-vacuity:

{docstring Apodictic.Model.barter_reverse_valuations_applies}

{docstring Apodictic.Model.barter_better_off_later_applies}

*Fraud.* Rothbard would not count the defrauded buyer against him. For
him a deceived party has not traded voluntarily: "Since the exchange has
been made falsely, the actual form of which might not have been
contracted had the other party not been deceived, this is not an example
of voluntary exchange, but of one-sided theft" (p. 184). So his
"voluntary" does part of the work of the beliefs condition
(`Trade.BeliefsHold`). It is the part where someone else changed what
the buyer believed. Voluntariness as the library defines it
(`Trade.Voluntary`) asks only what refusing would have cost. It cannot
see deception. The library's cut is finer. Take a buyer who was
deceived, and a buyer who was simply mistaken. Both fail the beliefs
condition.
Only the first is outside Rothbard's "voluntary". So only the second
buyer's trade is among the "purely voluntary" actions Rothbard
confines the analysis to.
The mistaken buyer is the buyer of the opening.
The opening's second reading, of how the trade turns out, misses him. In the library, the condition that fails
for him has a name: the beliefs condition.

*The carried conditions.* The first manifest lists two fields of the
exchange:

- What A gives, B gets.
- What B gives, A gets.

They are conditions in the manifest's sense: fields of an argument the
theorem takes, which whoever supplies an exchange has already proved
(see {ref "manifest"}[The manifest]). Neither says anything about the
world. Suppose the good A hands over
were not the good B receives. Then there would be no exchange to speak
of. Whether a field says nothing about the world in this way is a
judgement. The Lean cannot make it. It is made here as it is for the fields of a stock and a plan, under
*The vocabulary* later in the document. The second manifest has no such
group. Nothing is built into a trade as defined. The conditions its
theorem needs are the named ones it lists.

Five conditions a reader might expect are in neither manifest:

- A and B are two people.
- The two trades are made at one moment.
- The good given is not also kept.
- The good received is not among the kept.
- Two different goods change hands.

None is a field of `Trade` or of `Exchange`, because no proof uses it.

Two people and one moment do no work. The reason is that
`reverse_valuations` applies a one-trade result
(`ranks_received_above_given`) to each side. (Each party ranks what he
got above what he gave.) All that ties the sides
together is the two fields of an exchange: what A gives, B gets, and
what B gives, A gets.

The next two are what makes `kept` the rest of a man's holding: neither
the good given nor the good received is among the kept. A good both
traded and kept is no trade in the ordinary sense. But a `Trade` does
not exclude it. The substitutes condition (`Trade.KeptServesOtherEnds`)
forbids a kept good to share any end with a traded good. So it excludes
the case, unless the good counted twice is believed to serve no end at
all. `reverse_valuations` carries that condition. The two `better_off`
theorems do not, and nothing in them excludes the case. So in them it
can arise two ways:

- The good given is also kept. Then they say only that he prefers his
  holding with the received good to his holding without it. The given
  good is in both holdings, so they show no ranking of it.
- The good received was already kept. Then they say only that he prefers
  his holding without the given good to his holding with it. The
  received good is in both holdings, so they show no ranking of it.

The fifth condition, two different goods, takes the next paragraph.

Rothbard states the two-different-goods condition himself: "In
describing the conditions that must obtain for interpersonal exchange to
take place (such as reverse valuations), we implicitly assumed that it
must be two different goods that are being exchanged" (p. 95). For him
it is a condition for an exchange to take place. So it is like knowledge
of the other party, above. Every theorem here starts from a trade that
did happen. So, like knowledge, it does no work in any proof. But
leaving it out is not idle. It lets in the man who trades a good for
itself. Of him the bridge, with voluntariness, says that he
prefers his holding to itself. `Prefers` is meant as strict. But the
library nowhere assumes that nothing is preferred to itself. That
follows only from a claim of its own, asymmetry of preference
(`AsymmetricPreference`, under {ref "claims"}[The claims]). The exchange theorems do
not carry it. So as encoded nothing keeps him out. Assume the bridge
of his trade, and the theorems still apply to him. They say only that he ranks a good,
or a holding, above itself. Add asymmetry (`AsymmetricPreference`), and
the bridge is false of his voluntary trade. Every theorem here about
what a trader prefers asks for the bridge and for voluntariness. So with
asymmetry added, none of them applies to him.

*Where the tradition stands.* For Rothbard the bridge cannot fail. The
scale is read off the act: "We deduce the existence of a specific value
scale on the basis of the real act" (p. 260). On that reading, an act
against one's own ranking is not a possibility. Here the ranking exists
apart from the act. So the bridge constrains it. Its status as a claim
is our reconstruction and not his. Nor does the library assume,
anywhere, that a man's scale stays put. The reasons are under *The
ladder as a history*. What the later-judged benefit carries is narrower.
It is a condition that his ranking of these two holdings did not turn
(`Trade.RankingHolds`). Where it fails, the theorem is silent.

*What a failure would point at.* Two of the conclusions name different
places to look: reverse valuations (`MutualBenefit.reverse_valuations`)
and the later-judged benefit (`MutualBenefit.better_off_judged_later`).
The at-trade result (`MutualBenefit.better_off_judged_at_trade`) needs
no list of its own. It takes only the bridge and voluntariness, and
both are on each list below. Say a man did not rank the good he got above the good he
gave. Then look for one of these:

- The trade was not voluntary (`Trade.Voluntary`).
- The goods were complements of something he kept
  (`Trade.SeparableFromRest`).
- The goods were substitutes for something he kept
  (`Trade.KeptServesOtherEnds`).
- He traded against his own ranking at the time. Then the bridge itself
  failed (`DemonstratedPreference`).

Say instead he is not better off afterwards. Then look for one of these:

- The trade was not voluntary (`Trade.Voluntary`).
- His beliefs about a good changed (`Trade.BeliefsHold`). That is error,
  or deception. Rothbard already counts deception as not voluntary.
- His ranking of the two holdings turned (`Trade.RankingHolds`). That is
  regret.
- The bridge failed (`DemonstratedPreference`).

On each list only the bridge is a claim. The rest are conditions. Where
they fail, the theorems are silent, not wrong. The defence "the
conditions did not hold" now has a list to check against.
