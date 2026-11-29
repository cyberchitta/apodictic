import VersoManual
import Apodictic

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open Apodictic

set_option pp.rawOnError true
set_option verso.code.warnLineLength 0

#doc (Manual) "How to read it" =>
%%%
file := "How-to-read-it"
tag := "reading"
%%%

*What this is.* This document rebuilds arguments of Mises and
Rothbard in Lean 4. Lean is a proof assistant: a program that checks
every step of a proof. Each argument has a part of its own: the law
of marginal utility, exchange, time preference, the regression
theorem, interest and price controls. The aim is to find the premises the verbal
arguments leave unstated.

*Terms.* These words are used in every part.

- The library is the Lean code in which every step is checked.
- A docstring is the text attached to a name in the library.
- A praxeological claim, or claim, is a premise meant to hold of all
  action, not only in some situations. In the library each claim is a
  structure. A structure is Lean's name for a named bundle of fields.
  The fields of a claim are the propositions it asserts. Every claim
  is kept in the file `Praxeology.lean`. See {ref "claims"}[The claims].
- A condition says something about the situation, not about action as
  such. Where one fails, the theorem says nothing. Each argument's part
  gives its own. Those of the law of marginal utility are under
  {ref "conditions"}[The conditions].
- A theorem's statement has two parts: what the theorem takes, and
  what it concludes from what it takes. The first part is its
  signature. Lean itself draws no sharp line between the two (see
  {ref "manifest"}[The manifest]). The signature lists everything the theorem takes: its
  claims, its conditions, and the things they speak of, such as a man
  and his stock of some good. A few conditions have no entry of their own.
  They are fields of one of those things, such as the stock. Two are
  shown below.
- The linter (`#lint only unusedArguments`) fails the build when a
  theorem lists anything it never uses. It runs on every build, in
  every file of the library that holds theorems, except
  `Consistency.lean`, the file of small frames (see *frame*, below). It skips
  anything whose name starts with `_`. An author gives an entry that
  mark to record that the entry does no work. Each such entry is a
  finding: the statement asks for more than the proof needs (see
  {ref "manifest"}[The manifest]). The linter also skips most things
  the author left unnamed. It can be switched off for a whole theorem
  (`@[nolint unusedArguments]`). No theorem here is marked so. Its
  limits are under {ref "manifest"}[The manifest].
- A frame (`ActionFrame`) is a world of agents, goods, ends and times,
  with what each agent believes and prefers. The library builds some
  small frames. Some show that the claims and conditions can hold
  together. Others show that some premises do not give a further statement:
  in them, the premises hold and that statement fails.
- The vocabulary is the library's terms, such as a man's stock of
  goods and his plan for it. See {ref "vocabulary"}[The vocabulary].

*How to read it.* Lean will not let a proof skip a step. A premise the
argument needs must be written down, or the proof does not check. It
goes into the theorem's own statement, or into a definition the
statement names. So there is one fixed place to start. Read the
statement, the definitions it names, and the definitions those name in
turn. Every assumption the theorem rests on is there, or in Lean's
logical background, below.

An axiom is a statement Lean accepts without proof. A theorem's
logical background is the list of axioms of Lean's own logic that
its proof depends on. The library adds no axiom of its own. A claim
is not an axiom: a theorem that needs one takes it in its signature
(see {ref "claims"}[The claims]). The small frames the library builds, and every theorem about
them, are in one file (`Consistency.lean`). For every library theorem
outside that file, the list is at most two axioms of ordinary
mathematics (`propext`, `Quot.sound`). That background holds no
claim about economics. Theorems in `Consistency.lean` may also use
a third (`Classical.choice`). No library theorem outside that file
depends on it. Why that matters is under {ref "manifest"}[The manifest].

A theorem's signature can also be printed, as a manifest. The project's
command `#manifest` derives it from the theorem. It sorts what the
signature lists into kinds: the claims, the conditions, and the things
they speak of. Some of those things are structures, such as a man's
stock of some good. A condition can be a field of such a structure, with
no entry in the signature. For each such structure the library
defines, `#manifest` prints the conditions among its fields too. It
goes one level down only. A condition nested deeper, in a definition
that one of those structures names, is not printed. To find it, read
that definition, and the definitions it names in turn.

The law of marginal utility takes a man's stock of some good, and his
plan for it. The stock lists the ends the good can serve, by his
lights. The plan gives the ends he would serve with a given set of
units. Its manifest prints two conditions from their fields:

- He believes each unit of the stock serves exactly the ends on that
  list (`stock.unitsAlike`).
- Every end the plan would serve, whatever units it is asked about, is
  on that list (`plan.servesOnlyWhatItCan`).

A manifest has a line headed _logical background_. It prints that list
for the theorem. See {ref "manifest"}[The manifest].

Each docstring here is taken from the library each time this document
is built. It is shown with the Lean code it is attached to,
such as a theorem's statement. Lean checks that code. It does
not check the docstring's words. Each manifest is printed by Lean
during the same build. The prose around them is not checked by Lean.
