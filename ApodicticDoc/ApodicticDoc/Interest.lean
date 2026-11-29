import VersoManual
import Apodictic

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open Apodictic

set_option pp.rawOnError true
set_option verso.code.warnLineLength 0

#doc (Manual) "Interest" =>
%%%
file := "Interest"
tag := "interest"
%%%

*In brief.* Rothbard concludes that a pure rate of interest can never
be zero or negative. From 2014, banks in the euro area lent to one
another overnight at a negative rate. This part rebuilds his argument.
It asks which premise such a lender fails.

Terms such as library, docstring, signature, linter, frame and
vocabulary are explained under {ref "reading"}[How to read it].

The argument has four steps, numbered S2 to S5. Rothbard's argument
starts one step earlier, with goods: a present good is preferred to
the same good later (*MES*, pp. 349–50). That first step would be S1. No step here uses
it, so the library does not build it. Rothbard gives an example that
fits the four steps. John Smith holds money in units of ten ounces. He weighs
each unit against money ten years from now (*MES*, p. 380). On his
scale, ten ounces in ten years rank below every unit he holds now.

Rothbard never says what Smith would buy. Some conditions depend on
it. So we give him something to buy today: a coat. The coat is ours,
not Rothbard's.

Take one unit of ten ounces. Three sums in ten years matter:

- *The promise.* It would buy then what ten ounces buy now. If prices
  stay the same, it is ten ounces. It is fixed by what it would buy,
  not by its count, because S2 compares satisfactions, not ounces.
- *A smaller sum*, say nine ounces.
- *The repayment.* This is what a loan actually pays back.

The lists below leave out bookkeeping, such as which of three stocks
a sum is drawn from. The stocks are set out under *Money*, below.

*S2: present money beats the same amount of future money.* Smith
prefers ten ounces today to the promise. This uses a first claim, time
preference (`TimePreference`): he prefers a satisfaction sooner to the
same satisfaction later. Three conditions make it the same satisfaction, and sooner:

- The promised money would buy a coat as good as today's.
  (`BuysSameSatisfaction`. Rising prices are one way to break it.)
- He counts the promise as the money it promises. (`PromisePays`.
  Doubt about the borrower breaks it.)
- He would spend today's ounces first. (`SpentSooner`. It breaks if he
  would keep them unspent until the promise pays.)

*S3: …and beats any amount no larger than the promise.* Smith also prefers ten ounces
today to nine in ten years. He gets there through the promise. Ten
today beats the promise, by S2. The promise beats nine. This uses a second claim: more money is
preferred to less (`MoreMoneyPreferredWhenSpent`). The claim ranks a
sum against a part of it. It ranks them as he will rank them when he
spends. And it covers only sums of money, free to hold, that would buy
different things. Six conditions go with it.

The first three let the claim rank the promise above a nine-ounce part
of it:

- Any smaller part of the promise would buy something different from
  the whole. (`BuysMoreThanItsParts`.)
- The promise is of money, not of other goods. (`MoneyFrame.Money`.)
- Holding the promise, or any part of it, costs him nothing.
  (`FreeToHoldWithin`.)

The next two carry that ranking over to any nine ounces, and to today.
The claim ranks at the spending. S3 needs a ranking today, when he
weighs the loan:

- Any nine future ounces would buy what any other nine would buy.
  (`Homogeneous`.)
- If he will rank the promise above nine when he spends them, he
  already ranks it so today. (`RankedAlikeNowOf`. The impulse man
  breaks it. Tomorrow he will rank his ounce of cash above no cash.
  Today he ranks it below, because he would rather not have the
  impulse it will buy.)

The last joins the two preferences:

- His preferences are transitive across the three sums
  (`TransitiveOn`). Ten today beats the promise, by S2. The promise
  beats nine, by the claim. So ten today beats nine.

*S4: so a loan at zero or below shows no preference.* Suppose he lent ten ounces
and got back ten, or nine. By S3, he prefers keeping his ten ounces to
that repayment. A loan shows a preference when he prefers what lending
leaves him to what refusing would have left him. Here that would be the repayment over keeping his ten ounces:
the reverse of S3's preference. A third claim, asymmetry
(`AsymmetricPreference`), says he cannot prefer each of two things to
the other. So the loan could not show a preference. S5 adds the claim
that a loan he makes does show one. Together the two say he does not
make this loan. Three conditions.
The first two make the loan a choice between exactly those two things.
The third lets S3 apply:

- Had he said no, he would have kept his ten ounces at full value.
  (`RefusalKeepsSum`.)
- After the loan, what he holds is worth what the repayment would buy,
  and no more. (`Trade.AfterCountsAsPlanned`.)
- The promise is as many ounces as he lent. (`SameCount`. The loan's
  terms count the repayment against the sum lent. S3 counts it against
  the promise. This condition joins the two counts.)

*S5: so every rate struck is positive.* This uses a fourth claim,
demonstrated preference (`DemonstratedPreference`). It is asserted of
this one loan. Lending showed a preference. Smith preferred his holding
after the loan to what refusing would have left him. Together with S4, this means a loan he
makes repays more than ten.

Rothbard's scale says more than that. His "1st unit" is the first ten
ounces Smith would give up. It ranks above eleven future ounces and
below twelve. So he would lend it for twelve, but not for eleven. The
theorem gives no rate. It says only that the repayment is more than
ten.

S5 does not assume that saying no keeps his ten ounces at full value.
It gets this from two conditions:

- The loan was voluntary. Saying no would have left him the holding he
  had. (`Trade.Voluntary`.)
- Before the loan, what he held was worth what ten ounces would buy:
  the coat. (`Trade.BeforeCountsAsPlanned`.)

The second of these (`Trade.BeforeCountsAsPlanned`), and S4's second
condition (`Trade.AfterCountsAsPlanned`), join two ways of weighing. A trade is weighed as a whole holding:
everything Smith owns before it, or after it. That count credits a holding
with every end any of its goods is believed able to serve
(*Exchange*). S2 to S4
weigh only sums: what ten ounces, or the repayment, would buy. The two
conditions say the two weighings agree:

- His holding before the loan serves exactly the ends the ten ounces
  would buy (`Trade.BeforeCountsAsPlanned`).
- His holding after the loan serves exactly the ends the repayment
  would buy (`Trade.AfterCountsAsPlanned`).

So nothing in the holding before may serve an end beyond what the ten
ounces would buy. This reaches even the ounces he lends. An ounce can
be spent now or kept for later, but not both. A holding's count credits
it with both uses. The plan credits it with the one it would buy
(*Money*, below). Nothing in the
holding after, not even the repaid ounces, may serve an end beyond
what the repayment would buy. And each holding must serve every end
its sum would buy. If either condition failed, by an end too many or
an end too few, the loan would be a choice between two holdings, not
between the two sums S3 ranks.

Some apparent premises do no work, in some steps or in all:

- *At a zero rate, the second claim.* Only a negative rate needs "more
  money is preferred" (`MoreMoneyPreferredWhenSpent`). A separate
  theorem covers a loan that repays exactly the sum lent (below). It
  drops that claim. Of S3's six conditions it keeps only
  interchangeable units (`Homogeneous`). The reason: at zero, the
  repayment is as many ounces as the sum lent, and so as the promise
  (`SameCount`). Interchangeable units
  make it buy what the promise would buy. So S2 is enough, and S3 is
  not needed.
- *"The same amount", in S2 and S3.* Neither step ties the promise's
  ounces to the present sum. S2 counts nothing. S3 does conclude that
  ten today beats nine. But the one count it makes is nine against the
  promise: nine is no more ounces than the promise. Today's ten enters
  only through S2's preference, which counts nothing. Only
  the loan theorems tie the promise's ounces to the sum lent, with a
  condition of its own (`SameCount`).
- *That holding the present sum costs nothing.* No step assumes it. A
  cost of holding it reaches the loan only through refusal. (That the
  promise is free to hold is one of S3's conditions.)
- *The borrower, and the market.* Every step is about one lender.
- *Any property of the order of time, and any classical step.* No
  step uses a property of "before" (`Before`). None uses a step of
  classical logic, such as excluded middle. `#print axioms` lists only
  `propext` and `Quot.sound` on these theorems, never `Classical.choice`.

What each case breaks:

- *The bank that lent overnight at a negative rate.* It breaks one of
  two conditions. If it had no use for the money that day, it breaks
  `SpentSooner`. Or it breaks `RefusalKeepsSum`: a bank that refused
  kept the sum at a cost. It held reserves the central bank charged
  for, or banknotes that had to be guarded. S5 does not assume
  `RefusalKeepsSum`. It derives it from two other conditions: the loan
  was voluntary (`Trade.Voluntary`), and the holding before it counts
  as planned (`Trade.BeforeCountsAsPlanned`). So against S5, the same
  cost breaks at least one of those two instead. Say the bank's holding
  before the loan counted for what the sum would buy. Then refusing left
  it something other than that holding, and `Trade.Voluntary` fails.
  Say instead refusing left it just that holding. Then the holding
  counted for something other than what the sum would buy, and
  `Trade.BeforeCountsAsPlanned` fails. Splitting the cases this way is a
  classical step, and no theorem takes it. This is a reading of the
  case. No frame is built for it.
- *The Christmas club saver.* He lends at zero. The zero-rate theorem
  never covered him, because he breaks `BuysSameSatisfaction`. No price
  need rise for that. The condition asks that the two sums buy the
  same satisfaction. His cash would buy an impulse. The club pays for
  what he saves for. Built in the library.
- *The impulse man.* Today he would rather not hold the cash he knows
  he will spend on an impulse tomorrow. He breaks `RankedAlikeNowOf`
  (S3), comparing his cash with no cash. He is never put in a loan.
  Built in the library.
- *Rising prices, and doubt about the borrower.* Rising prices break
  `BuysSameSatisfaction`. Doubt breaks `PromisePays`. Both are S2's
  conditions. Each can break while the other holds. Built in the library.

The detail follows.

Interest is the fifth target: the fifth conclusion put to the test.
Rothbard builds it on time preference, so the claim tested under *Time
preference* is used here. Rothbard's conclusion is categorical: "every man’s time
preference is positive, i.e., one ounce of present money will always
be preferred to one ounce or less of future money. Therefore, there
will never be any question of a zero or negative pure interest rate"
(*MES*, p. 382). It was chosen because the world seems to have
refuted that conclusion. From 2014, banks in the euro area lent to one another
overnight at a negative rate. An overnight loan is repaid the next
day. It cannot be sold on for a gain before then. So the lender knows,
when he lends, that he will be repaid less. The question is which step
of the argument such a lender falls outside.

Rothbard's argument has four steps, rebuilt here in order:

- Present money is preferred to the same amount of future money.
- So it is preferred to that amount or less.
- So a man does not lend at a rate of zero or below.
- So every rate actually struck is positive.

The docstrings below label them S2 to S5. The rate as a market number
is not reached. Nothing here adds up lenders or finds an equilibrium.

*Money.* The vocabulary gets two more relations. One says which
units are money. The other says whether holding a sum costs anything.
Nothing else is added.

{docstring Apodictic.MoneyFrame}

The man has a plan for his money. A sum counts for what the plan buys
with exactly those units. Goods in a trade are counted differently, under
*Exchange*. There a holding counts for every end any of its goods could
serve. For money the two counts differ at once. An ounce can be spent
now or kept for later, but not both. The trade's count credits it with
both uses. The plan credits it with the one it would buy.

Three stocks are weighed at the date of the loan:

- the present money;
- the promises of future money, counted as he counts them today (a
  promise he doubts counts for something other than the money it
  promises);
- the money promised, as he would spend it if he had it in hand.

A theorem takes a sum from each: the present sum (the sum lent, in the
loans), the promise, and the money it promises. (The three future sums at the top of this part, the
promise, the smaller sum and the repayment, all come from the second
stock.) S2's first two conditions compare them.
`BuysSameSatisfaction` compares the present sum with the money
promised. `PromisePays` compares the promise with the money promised.

*Present money over future money.* Rothbard: "It follows from the
law of time preference that present money is worth more than present
expectations of the same amount of future money" (*MES*, p. 376). It
does follow, but not from the amount.

{docstring Apodictic.PureInterest.present_sum_preferred}

The three conditions:

{docstring Apodictic.BuysSameSatisfaction}

{docstring Apodictic.PromisePays}

{docstring Apodictic.SpentSooner}

This step has three findings.

*The number of ounces does no work.* Equal counts are the same good at
two dates only if they buy the same thing. That is what the proof
uses. So none of the conditions above says the sums are the same
amount. The count enters later. There "repaid no more than lent" has
to be compared with a promise. The count is a condition of its own
(`SameCount`). (`BuysSameSatisfaction` and `PromisePays` once each held
an equality of counts that this step never used. The linter checks
whole assumptions, not their parts. So it could not see that. The
counts were moved out by hand.)

*Two things a reader might merge are kept apart.* One is that the
money would buy the same satisfaction later. Rising prices are one way
to break it. The other is
that the promise will pay. A risk of default breaks it. Each has its
own name, so a failure points at one of them. A frame shows this. It
has one agent, with an ounce and a promise of one. Each condition
fails while the other holds. The two could be merged into one
condition. It would use the same definition, `BuysSameSatisfaction`,
but compare the cash with the promise itself, not with the money
promised. Call it the merged condition. It fails the same way in both
cases. So it cannot say
which happened:

{docstring Apodictic.Model.CertaintySplit.doubt_same_but_not_pays}

{docstring Apodictic.Model.CertaintySplit.inflation_pays_but_not_same}

{docstring Apodictic.Model.CertaintySplit.merged_fails_in_both}

*Holding.* What the step needs is that the present sum would be
*spent* sooner. That holding it costs nothing is in no signature. No
step uses it. A theorem that listed it would fail the linter. (A
cost of holding cash does reach the loan theorems, by another road. It
enters through the condition that refusing a loan leaves the sum at
full value, below.)

Rothbard's footnote dismisses the man who would keep the money for
later, as "not the issue here, which is one of availability for use"
(*MES*, p. 386 n. 11). Suppose that man would spend the present sum on
the same thing, at the same date, as the promise. Then the two sums
buy the same bundle. Preferring one to the other would be preferring a
bundle to itself. Asymmetry forbids that. So neither sum is strictly
preferred, and S2's conclusion fails for him. The footnote does not
give him the strict preference back. He is the man for whom
`SpentSooner` fails.

*A rate of exactly zero.* The order of the steps hides one thing. A
loan that repays exactly the sum lent demonstrates no preference. Of
the claims, it needs only time preference and asymmetry. It does not
need "more money is preferred":

{docstring Apodictic.PureInterest.no_loan_at_zero_rate}

Three conditions tie the trade to the sums. The first says what
refusing would have left the lender. The second says what lending left
him. The third compares the promise's count with the sum lent:

{docstring Apodictic.Trade.RefusalKeepsSum}

{docstring Apodictic.Trade.AfterCountsAsPlanned}

{docstring Apodictic.SameCount}

"More money is preferred" is the claim the next step needs. It is
spent on one thing only: ruling out a *negative* rate.

*One ounce or less.* "Or less" needs a second claim. Rothbard:
"\[T\]o both present money and future money there applies the general rule that
more of a good will have greater utility than less of it" (*MES*,
p. 379). It is the eleventh claim under *The claims*. Its docstring there
gives the reasons it is narrower than Rothbard's rule. Two of them are
findings of the build.

*The first is satiation.* Read as Rothbard states it, the rule ranks
the larger sum above the smaller, whatever each would buy. It still
ranks them so even when it is cut to money free to hold, and to sums one part
of the other:

{docstring Apodictic.PureInterest.MoreMoneyPreferredUnrestricted}

Suppose the larger sum would buy exactly what the smaller buys. Then
the rule has the man prefer a bundle to itself. Asymmetry forbids
that, and the loan theorems carry asymmetry. So the rule, with
asymmetry, says that every extra unit of free money changes what the
sum would buy. Money never satiates.

{docstring Apodictic.PureInterest.buysMore_of_unrestricted}

Mises denies that money never satiates, for the cash a man holds: "He who says that his thirst for more money can never be
quenched, does not mean to say that his cash holding can never be too
large. What he really means is that he can never be rich enough"
(*Human Action*, ch. XVII, §3). Rothbard agrees that "effective demand
for money is not and cannot be unlimited" (*MES*, p. 773). So the
claim here ranks only sums that buy different things. A condition says
that every part of the larger sum buys something other than the whole
(`BuysMoreThanItsParts`):

{docstring Apodictic.BuysMoreThanItsParts}

*The second is time.* The plan says what the man would buy with a sum.
He would buy it when he spends it, by his valuations then. A man may
know what he would do with money in hand. Then today he may prefer to
get less later, because of what he would buy with more. Rothbard's
rule, ranked today, says he cannot:

{docstring Apodictic.PureInterest.MoreMoneyPreferredNow}

The library builds this man. He has one ounce, which he would spend on
an impulse tomorrow. Today he would rather not have the impulse.
Tomorrow he will want it. Asymmetry holds at both dates. Tomorrow
he prefers the ounce to nothing. So the claim ranked at the spending
holds of him. The claim ranked now does not:

{docstring Apodictic.Model.Impulse.now_reading_fails}

So the claim here is dated at the spending. The step from then to now
is a condition. The theorems ask it of the one comparison the proof
makes: the promise against the sum repaid. The impulse man is never
put in a loan. But he fails the same condition, asked of his ounce
against no cash:

{docstring Apodictic.RankedAlikeNowOf}

{docstring Apodictic.Model.Impulse.not_rankedAlikeNow}

The frame's preferences are written by hand for the case. The frame is
built only to separate the two readings. Asymmetry and the dated claim
hold in it, and the undated reading fails. Not every claim holds in
it: time preference, for one, does not. Whether a given saver is such
a man is a question about him. A saver who locks his money in a
Christmas club looks like one. The club holds his money until just
before the holidays. But the club case below needs only a failure of
`BuysSameSatisfaction`.

Mises's own account of action has room for this man. A valuation that
changes is not a lapse from action: "If the valuations change, acting
must change also" (*Human Action*, ch. V, §4). His change of valuation
breaks this condition (`RankedAlikeNowOf`).

The rest of what "or less" takes:

- the promise's parts are free to hold;
- his preferences are transitive across the three sums compared;
- the promise is a promise of money;
- the future units are interchangeable (`plan.Homogeneous`, under *The
  conditions*).

{docstring Apodictic.FreeToHoldWithin}

{docstring Apodictic.ActionFrame.TransitiveOn}

{docstring Apodictic.PureInterest.present_sum_preferred_to_less}

*No loan at zero or below, and every rate struck positive.* The last
theorem does not assume that refusing leaves the lender the sum. It
derives this. In place of the refusal condition it takes two others:

- The trade was voluntary (`Trade.Voluntary`).
- His holding before the trade counts as planned
  (`Trade.BeforeCountsAsPlanned`).

{docstring Apodictic.PureInterest.no_loan_at_nonpositive_rate}

{docstring Apodictic.Trade.BeforeCountsAsPlanned}

{docstring Apodictic.PureInterest.struck_rate_positive}

```lean (name := manifestStruck)
#manifest PureInterest.struck_rate_positive
```
```leanOutput manifestStruck
manifest of Apodictic.PureInterest.struck_rate_positive

  praxeological claims:
    timePreference : TimePreference praxis.toDatedFrame exchange.first.agent exchange.first.time
    moreMoney : MoreMoneyPreferredWhenSpent futurePlan spend
    asymmetric : AsymmetricPreference praxis.toActionFrame exchange.first.agent exchange.first.time
    demonstrated : DemonstratedPreference exchange.first

  situational conditions:
    buysSame : BuysSameSatisfaction presentPlan promisedPlan sum money soon late
    pays : PromisePays futurePlan promisedPlan promise money
    sooner : SpentSooner soon late
    count : SameCount sum promise
    promiseIn : promise ⊆ future.units
    repaidIn : repaid ⊆ future.units
    homogeneous : futurePlan.Homogeneous
    alike : RankedAlikeNowOf futurePlan spend promise repaid
    buysMore : BuysMoreThanItsParts futurePlan promise
    isMoney : ∀ unit ∈ promise, praxis.Money unit
    free : FreeToHoldWithin promise
    chain : praxis.TransitiveOn exchange.first.agent exchange.first.time ↑(presentPlan.wouldServe sum)
  ↑(futurePlan.wouldServe promise) ↑(futurePlan.wouldServe repaid)
    voluntary : exchange.first.Voluntary
    before : exchange.first.BeforeCountsAsPlanned presentPlan sum
    after : exchange.first.AfterCountsAsPlanned futurePlan repaid

  vocabulary (what the claims are about):
    praxis : MoneyFrame
    exchange : Exchange praxis.toActionFrame
    present : Stock praxis.toActionFrame exchange.first.agent exchange.first.time
    future : Stock praxis.toActionFrame exchange.first.agent exchange.first.time
    promised : Stock praxis.toActionFrame exchange.first.agent exchange.first.time
    presentPlan : AllocationPlan present
    futurePlan : AllocationPlan future
    promisedPlan : AllocationPlan promised
    sum : Finset praxis.Means
    promise : Finset praxis.Means
    money : Finset praxis.Means
    repaid : Finset praxis.Means
    soon : praxis.End
    late : praxis.End
    spend : praxis.Time

  conditions carried by the vocabulary (not binders: discharged by
  whoever supplies the argument):
    exchange.swap_gives : exchange.second.gets = exchange.first.gives
    exchange.swap_gets : exchange.second.gives = exchange.first.gets
    present.unitsAlike : ∀ unit ∈ present.units,
  ∀ (want : praxis.End), praxis.Believes exchange.first.agent exchange.first.time unit want ↔ want ∈ present.serves
    future.unitsAlike : ∀ unit ∈ future.units,
  ∀ (want : praxis.End), praxis.Believes exchange.first.agent exchange.first.time unit want ↔ want ∈ future.serves
    promised.unitsAlike : ∀ unit ∈ promised.units,
  ∀ (want : praxis.End), praxis.Believes exchange.first.agent exchange.first.time unit want ↔ want ∈ promised.serves
    presentPlan.servesOnlyWhatItCan : ∀ (subStock : Finset praxis.Means), ∀ want ∈ presentPlan.wouldServe subStock, want ∈ present.serves
    futurePlan.servesOnlyWhatItCan : ∀ (subStock : Finset praxis.Means), ∀ want ∈ futurePlan.wouldServe subStock, want ∈ future.serves
    promisedPlan.servesOnlyWhatItCan : ∀ (subStock : Finset praxis.Means), ∀ want ∈ promisedPlan.wouldServe subStock, want ∈ promised.serves

  logical background: [propext, Quot.sound]
```

Four claims carry it: time preference, "more money is preferred",
asymmetry, and demonstrated preference. The last is stated of the
lender's trade. The borrower contributes nothing. The result about
rates *struck* is about each lender. It says nothing about a market.
No borrower who would pay a positive rate is shown to exist.

*What the order of time was asked for.* Nothing, as under *Time
preference*. No proof here uses a property of the relation "before".
None needs a classical step. The one case split is on the size of a
sum.

*The case.* The library builds one frame to show that the theorem is
not empty: all its claims and conditions can hold at once. A lender
has a use for an ounce now. He lends it to be repaid two at the next
date. Every claim and condition of the last theorem holds.

{docstring Apodictic.Model.Loan.struck_rate_positive_applies}

The test is thin, and here is where:

- The lender's ranking does not change with the date. So `RankedAlikeNowOf`
  holds trivially.
- The money promised is the promises' own stock. So `PromisePays` is
  never tried on a promise that might not pay.
- Every unit counts as money, and every sum is free to hold. So
  neither of those conditions is tried (`MoneyFrame.Money`,
  `FreeToHoldWithin`).
- Preference is transitive throughout the frame, not only across the
  three sums.
- The promise is one unit. So `BuysMoreThanItsParts` compares it only
  with no units.
- There is one agent, lender and borrower both.

*What a failure would point at.* Suppose a man lends and is repaid
less. The theorem for a rate not above zero says that, under its
assumptions, such a loan demonstrates no preference for being repaid
over keeping the sum. So if his loan did demonstrate one, not all of
those assumptions held. The list is where to look. These
are the ones a case is likely to land on:

- The money would buy less, or something else, at repayment
  (`BuysSameSatisfaction`).
- He doubted the promise would pay (`PromisePays`).
- He had no use for the sum before the promise paid (`SpentSooner`).
- Refusing would not have left him the sum at full value, because
  keeping cash cost him something (`RefusalKeepsSum`). (In the last theorem this condition
  is derived, not assumed. It comes from the trade being voluntary and
  his holding counting as planned. So there the failure lands on one of
  those.)
- An extra unit of the promise bought nothing more
  (`BuysMoreThanItsParts`).
- He ranked the promise against the repayment differently now than at
  the spending (`RankedAlikeNowOf`).
- The promise was not of money, or not free to hold (`MoneyFrame.Money`,
  `FreeToHoldWithin`).
- His preferences were not transitive across the three sums
  (`TransitiveOn`).
- One of the claims failed.

That theorem's manifest has a few more that a case is less likely to
land on. The
promise and the repayment come from the stock of promises. The promise
is as many units as the sum lent (`SameCount`). The future units are
interchangeable (`Homogeneous`). What he holds after counts as planned
(`Trade.AfterCountsAsPlanned`).

The bank that lends overnight at a negative rate is likely to land on
two of these. One is `SpentSooner`. The bank may have had no use for the money
before repayment, a day later. Then the theorem says nothing more
about the bank. The other is `RefusalKeepsSum`. Refusing would not
have left the bank the sum at full value. A bank that refused kept
the sum as reserves at the central bank, which charged for them. Or it
kept banknotes, which have to be guarded. Either failure takes the
bank outside the theorem. Neither is shown here to be the only way
out.

Rothbard's own terms give an Austrian a reply to part of this. He
never applied it to negative rates. A deposit of present money is like
goods left in a warehouse. Redeeming it "is not the completion
of a transaction or equivalent to a creditor’s calling his loan; it is
a simple repossessing of a man’s own good" (*MES*, p. 800). The man who
deposits goods "pays the owner of the warehouse a certain sum for the
service of storage. He still retains ownership of the property; the
owner of the warehouse is simply guarding it" (*MES*, p. 801). On that
reading, a negative rate on a deposit is a fee for safekeeping. It is
not interest at all. The theorems never applied to it.

The reply does not reach the loan between two banks. That loan is a
promise of money tomorrow: a credit transaction, on Rothbard's own
terms. But the fee does reach the lender's refusal. It is what keeping
the sum would have cost. For banknotes the cost is plainly one of
keeping the sum safe. It is a price for guarding, not for time.

For reserves, it turns on what the central bank's overnight deposit
is. If it is a warehouse, its charge is a fee for safekeeping. If it
is a loan, its charge is a negative rate in its own right. That is
left open here. Nothing rests on it, because the charge did not stop
at that deposit. From June 2014 the same charge also fell on a bank's
excess reserves. These are the reserves it held above the required
minimum, in its ordinary account at the central bank. Those reserves
do not stand for money stored elsewhere. They are the money itself, as
banknotes are. So for them the question of what the deposit is does
not arise. Wherever a bank that refused the overnight loan kept the
sum, keeping it cost something. So `RefusalKeepsSum` fails. All of this
is a reading of the case, not a frame built for it.

Where a man lends at exactly zero, the list is shorter. It drops the
claim that more money is preferred, and five of the six conditions
that come with it. It keeps interchangeable units (`Homogeneous`).

The Christmas club saver lends at zero. The zero-rate theorem does not
reach him, because one of S2's conditions fails at once. A sum counts
for what he would buy with it. The cash in his hand would buy an
impulse. The club pays for what he saves for. Those are not the same
satisfaction. So `BuysSameSatisfaction` fails. It fails between his
cash and any money the club's promise pays in. The library builds him
too, with every claim holding:

{docstring Apodictic.Model.ChristmasClub.zero_rate_with_every_claim}

{docstring Apodictic.Model.ChristmasClub.outside_zero_rate}

In this frame a sum of cash would buy one end, however large. So the
frame cannot show him preferring less cash to more. That case is the
impulse man's, above, who breaks `RankedAlikeNowOf`.
