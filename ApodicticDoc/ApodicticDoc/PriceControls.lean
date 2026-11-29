import VersoManual
import Apodictic

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open Apodictic

set_option pp.rawOnError true
set_option verso.code.warnLineLength 0

#doc (Manual) "Price controls" =>
%%%
file := "Price-controls"
tag := "price-controls"
%%%

*In brief.* Rothbard says that a price below the market's equilibrium
creates an additional shortage, and a price above it a surplus.
The minimum wage is his case of the second. This part rebuilds the
first step of that argument: at or below a price that clears the
market, at least as many buyers are willing as sellers, and more
under one further condition. Lean checks the step. The step carries
no claim: no premise meant to hold of all action. What it needs is in
its conditions and in the shape of the market it speaks of. Both are
set out below.

Terms such as library, docstring, signature, linter, frame and
vocabulary are explained under {ref "reading"}[How to read it].

Rothbard states the conclusion on *MES* p. 118: "Aside from the
universal fact of the scarcity of all goods, a price that is below
the equilibrium price creates an additional shortage of supply for
demanders, while a price above equilibrium creates a surplus of goods
for sale as compared to demands for purchase". He applies it to wages
on p. 897. When a minimum wage imposes "a wage above the market value
of a grade of labor", then "the supply of labor services exceeds the
demand".

His chapter on intervention goes further. A decree forbids sales above
a price, and "some must do without" (p. 893). Under a minimum wage, the
surplus of labor services "means involuntary mass unemployment"
(p. 897). None of that is built here. This part is the static step only: it compares two counts at
one price.

*Rothbard's market.* The running example is his own (*MES*
pp. 112–118). Horses are sold for fish. The horses are "considered by
all parties as homogeneous units of the same good" (p. 112). There are
nine buyers and eight sellers. Each buyer has a maximum buying price,
"based on the valuations on their respective value scales" (p. 112).
Each seller has a minimum selling price (p. 113). Prices are in
barrels of fish:

- Buyers X1 to X9: 100, 98, 95, 91, 89, 88, 86, 85, 83.
- Sellers Z1 to Z8: 81, 83, 85, 88, 89, 90, 92, 96.

From these lists he computes his Table 2 (p. 115). It gives, at each
price from 80 to 101, how many horses would be supplied and how many
demanded. At 89 the two are equal: five horses are offered and five
wanted. Rothbard calls 89 the equilibrium price. At 84, two horses are
offered and eight are wanted.

*The vocabulary.* A market (`Market`) is a finite set of buyers and a
finite set of sellers, at one time. Each seller offers one unit. Each
buyer wants one. The data are limit prices:

- the most a buyer would pay for a seller's unit (`topPrice`);
- the least a seller would take for his unit (`floorPrice`).

{docstring Apodictic.Market}

A buyer is willing at a price if there is some unit on offer he would
pay that much for (`Market.WillingToBuy`). A seller is willing at a
price if his minimum is at or below it (`Market.WillingToSell`). The
quantity demanded at a price is the number of willing buyers
(`Market.demanded`). The quantity supplied is the number of willing
sellers (`Market.supplied`).

{docstring Apodictic.Market.demanded}

{docstring Apodictic.Market.supplied}

Four choices here are the library's:

- A buyer's limit may differ from unit to unit. Rothbard gives each
  buyer one limit. His case is the special case where a buyer's limit
  is the same for every unit.
- Willing to buy means willing for at least one unit on offer. Where
  every buyer's limit is the same for every unit, being willing for at
  least one unit is the same as being willing for a particular unit,
  whichever is picked (`Market.willingToBuy_iff_of_homogeneous`).
- Limits count as met when the price equals them. Rothbard's Table 2
  fits this reading (below). So does his seller Z5, "whose minimum
  selling price is 89", who "is just able to make his sale at 89"
  (p. 117).
- Prices are of any kind that has an order, not only sums of money.
  The order may leave some pairs of prices incomparable (it is a
  preorder).

The first and the last choice widen Rothbard's case: his market is one
instance of each. The second arises only once a buyer's limits can
differ by unit. There it is one of several readings. The third his own
example bears out.

The library builds Rothbard's market and recomputes Table 2 from his
two lists, reading both limits as met at equality. Every row matches:

{docstring Apodictic.Model.HorseMarket.table2_matches}

The market also has a shape. It is built into the vocabulary, and no
theorem names it as a condition:

- One unit per seller and one purchase per buyer. This is Rothbard's
  own setup (pp. 112–113).
- The limit prices are given. They stay the same whatever price the
  buyers and sellers are counted at. Where they come from is not modelled. The frame's
  preferences (`Prefers`) are not used, so nothing ties a limit price
  to what the agent prefers.
- There are finitely many buyers and sellers. Lean needs this to count
  them.
- For any two prices, whether one is at or below the other can be
  decided mechanically (`DecidableRel`). That is what lets the willing
  be counted. For amounts of money it is the ordinary comparison of
  sizes. Nothing says every two prices are comparable. Nothing
  needs it. Apart from counting, the theorems about a general market
  use only given comparisons, one price at or below another, and that
  this order is transitive. Two theorems take a further condition, that
  every buyer's limit is the same for every unit (`Market.Homogeneous`,
  below). They also use the equal limits it states.

*The schedules slope.* As the price rises, quantity demanded does not
rise, and quantity supplied does not fall. This is a theorem, not an
assumption. It follows from the limit prices and the order on prices: a buyer willing at
a price is willing at any lower one, and a seller willing at a price is
willing at any higher one.

{docstring Apodictic.Market.demanded_antitone}

{docstring Apodictic.Market.supplied_monotone}

*Clearing.* A price clears the market (`Market.Clears`) when the two
counts are equal there. Rothbard describes a cleared market three ways:

- The price is "a resting point where the quantity demanded is equal
  to the quantity supplied" (p. 116).
- There is "no incentive for buyers to bid prices up further or for
  sellers to bid prices down" (p. 116).
- "All those buyers and sellers who are willing to make exchanges can
  do so" (p. 117).

The library takes the first, because it needs only the two counts. The
second would need a model of bidding, and the third a pairing of
buyers with sellers. Neither is built. So the library does not show
that the three say the same.

{docstring Apodictic.Market.Clears}

*The static inequality.* Take any price at or below a clearing price.
At that price, the quantity supplied is at most the quantity demanded
(`Market.supplied_le_demanded`). The steps:

- Supply at the price is at most supply at the clearing price, because
  supply does not fall as the price rises.
- Supply at the clearing price equals demand there, because that price
  clears.
- Demand at the clearing price is at most demand at the price, because
  demand does not rise as the price rises.

{docstring Apodictic.Market.supplied_le_demanded}

The library shows it strict under one more condition
(`Market.Between`): some buyer is willing at the price and not at the
clearing price, or some seller is willing at the clearing price and not
at the price. A buyer of that kind makes the demand step strict. He is
counted in demand at the price and not at the clearing price. Every
buyer counted at the clearing price is counted at the price too. A
seller of that kind makes the supply step strict. He is counted in
supply at the clearing price and not at the price. Every seller counted
at the price is counted at the clearing price too.

{docstring Apodictic.Market.Between}

{docstring Apodictic.Market.supplied_lt_demanded}

The manifest below lists what the strict theorem takes, sorted by kind
(see {ref "manifest"}[The manifest]).

```lean (name := manifestPriceControl)
#manifest Market.supplied_lt_demanded
```
```leanOutput manifestPriceControl
manifest of Apodictic.Market.supplied_lt_demanded

  situational conditions:
    clears : market.Clears clearing
    below : p ≤ clearing
    between : market.Between p clearing

  conditions on the data:
    [Preorder Price]
    [DecidableRel fun x1 x2 => x1 ≤ x2]

  vocabulary (what the claims are about):
    praxis : ActionFrame
    now : praxis.Time
    Price : Type
    market : Market praxis now Price
    p : Price
    clearing : Price

  logical background: [propext, Quot.sound]
```

The manifest has no group of claims. No theorem in this part carries a
claim. What the strict theorem takes, besides the market
itself:

- A price clears the market (`clears`). This fails at a price where the
  two counts differ. Where no price makes them equal, as in the
  whole-units market below, it fails at every price.
- The price is at or below the clearing price (`below`). This fails
  where it is above it, or cannot be compared with it.
- Someone is between the two prices (`between`). This fails where no
  buyer is willing at the price and not at the clearing price, and no
  seller is willing at the clearing price and not at the price. Then
  only the weak inequality is shown.
- Prices have an order, and whether one is at or below another can be
  decided. The manifest calls these the conditions on the data. They
  are the preorder among the choices above, and the comparison in the
  shape. They fail for a kind of price with no such order, or one
  whose order cannot be decided.

Rothbard's market meets them all at 84. The price 89 clears it. Buyer
X7, whose maximum is 86, is willing at 84 and not at 89. So the theorem
gives fewer horses offered than wanted at 84:

{docstring Apodictic.Model.HorseMarket.rothbard_shortage}

*The step is arithmetic.* The proof is three steps of comparing
counts. No claim from `Praxeology.lean` enters it. A proof this short
can mean that some premise is stronger than it looks. Here no premise
is a claim. The work is done by the conditions above, and by the
market's shape: fixed limit prices, one unit each, finitely many
people. Each condition in the manifest is said above to fail
somewhere. Whoever applies the theorem to a real market must supply
all of those.

*Whether a clearing price exists.* The theorem assumes one. Rothbard
admits there may be none (p. 116 n. 25): "It is possible that the
equilibrium point will not be uniquely determined at one definite
price". His footnote gives a schedule with supply 5 and demand 6 at
89, and supply 6 and demand 5 at 90. It is not Table 2. Of it he says
"there is no one point of equality". His rescue
is divisible units: "if the units are further divisible, then the price
will be set to clear the market at a point in between". With units that cannot be
divided, the price will be "the closest approach to equilibrium rather
than equilibrium itself". The library has a market of whole units in
which no price clears:

{docstring Apodictic.Model.PriceControl.wholeUnits_never_clears}

In this market prices are whole numbers, from 0 up. At 0, one buyer is willing
and no seller. At 1, one buyer and two sellers. Above 1, no buyer and
two sellers. Supply jumps from none to two at 1, and demand is never
more than one. So a clearing price may not exist in a market of whole
units. Rothbard's horse market is also a market of whole units: it
counts whole horses. His two lists happen to give a clearing price, at
89.

The library builds no market in which divisibility gives a clearing
price.

*Homogeneous units are not needed for the static step.* Rothbard stipulates them. The
library states them as a condition (`Market.Homogeneous`): every buyer
would pay the same for any unit on offer.

{docstring Apodictic.Market.Homogeneous}

`AllocationPlan.Homogeneous` is the condition on a man's plan that the
size form of the law of marginal utility uses (see {ref "finding"}[The finding]).

No theorem of the static inequality takes `Market.Homogeneous`. The
library has a market
whose units are not homogeneous, named `unlike`, and the inequality
applies to it:

{docstring Apodictic.Model.PriceControl.unlike_not_homogeneous}

{docstring Apodictic.Model.PriceControl.unlike_shortage}

What `Market.Homogeneous` does is shown by the two theorems that take
it. Under it, a buyer's willingness does not depend on which unit is asked
about (`Market.willingToBuy_iff_of_homogeneous`). So the count is a count of
buyers of the good, whichever unit is taken:

{docstring Apodictic.Market.demanded_eq_of_homogeneous}

Units, and Rothbard's denial that indifference is shown in action, are
taken up under {ref "finding"}[The finding]. The static step does not
reach that question, because no theorem of the static inequality
takes `Market.Homogeneous`. Whether a
later step does is not built here.

*The minimum wage.* The mirror theorem runs the other way. At a price
at or above a clearing price, the quantity demanded is at most the
quantity supplied. With someone between, it is strictly less. This is
the same condition (`Market.Between`) with the two prices swapped: a
buyer willing at the clearing price and not at the price, or a seller
willing at the price and not at the clearing price.

{docstring Apodictic.Market.demanded_le_supplied}

{docstring Apodictic.Market.demanded_lt_supplied}

Read of labor, the buyers are employers and the sellers are workers. A
unit is one worker's service. A wage floor above the clearing wage, with
someone between the two wages, then gives more workers willing than
employers willing. The library's case is a
small market read this way. Employer A would pay up to 10 and employer
B up to 6. Worker A would take 4 and worker B 8. At 7, one employer and
one worker are willing, so 7 clears. Worker B is between 7 and 9:
willing at 9, not at 7. At a floor of 9, one employer is willing and
two workers:

{docstring Apodictic.Model.PriceControl.jobs_surplus}

Lean sees no difference between this market and a market for goods.
The reading as labor is in the words only. So the theorem says nothing
of labor as such. Whether a market for a grade of labor has the shape
above is for whoever applies it. Rothbard says the principles of price
control "apply to any prices", labor services included (p. 897). He equates the
market value of a grade of labor with "the laborer's discounted
marginal value product". Neither enters the theorem.

Each seller offers one unit. Read of labor, a worker offers one unit
of service, and an employer wants one. So the count of willing workers
is a count of people, not of hours offered. A worker who would offer
more hours still counts once. A surplus here is a surplus of workers.
