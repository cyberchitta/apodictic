import VersoManual
import ApodicticDoc.Reading
import ApodicticDoc.Claims
import ApodicticDoc.Manifest
import ApodicticDoc.Formalizing
import ApodicticDoc.MarginalUtility
import ApodicticDoc.Exchange
import ApodicticDoc.TimePreference
import ApodicticDoc.Regression
import ApodicticDoc.Interest
import ApodicticDoc.PriceControls
import ApodicticDoc.Vocabulary
import ApodicticDoc.Unused

open Verso.Genre Manual

set_option pp.rawOnError true

/-
The archaeology part was DROPPED (human decision 2026-09-06): its
narrative duplicated `_notes/`, its docstring quotes duplicated
the result part, and its crashes were rationale for an encoding the
library no longer uses. `ApodicticDoc.Rejected` went the same way once
the switch to structures made both crashes unreachable. History lives
in `_notes/`.

One chapter per theorem target (human decision 2026-11-29), each in a
file of its own, with the shared chapters before them and the
reference chapters after.
-/
#doc (Manual) "Apodictic: Machine-Checked Praxeology" =>

Mises claimed that the theorems of praxeology, the general theory of
human action, are "perfectly certain
and incontestable, like the correct mathematical theorems" (*Human
Action*, ch. II, §3). They follow, he held, from the plain fact that
people act, as strictly as a theorem follows from its axioms, and from
that he drew a consequence: they are "not subject to verification or
falsification on the ground of experience and facts" (ch. II, §1). The
consequence holds only if the deduction does. That is what is tested
here — whether the deduction runs from the fact of action alone, and
if not, what else it needs.

Spoken arguments run on enthymemes — steps that leave a premise
unstated because a reader will supply it without noticing. A proof
assistant is a program that checks every step of a proof. It supplies
nothing. Anything the argument passes over in
silence has to be written down before the proof will go through, and
written somewhere a reader can find it.

The test is run on six conclusions of Mises and Rothbard. The argument
for each is rebuilt in Lean 4, a proof assistant, in whole or in part.
Each has a part of its own:

- {ref "marginal-utility"}[Marginal utility]: the law of marginal
  utility, on Rothbard's derivation and on Mises's.
- {ref "exchange"}[Exchange]: Rothbard's doctrine that both parties to
  a voluntary exchange benefit.
- {ref "time-preference"}[Time preference]: two things. One is the
  doctrine that a satisfaction is preferred sooner rather than later.
  Both authors state it as universal. The other is Mises's argument
  that action is impossible without that preference.
- {ref "regression"}[The regression theorem]: Mises's account of where
  a medium of exchange can come from.
- {ref "interest"}[Interest]: Rothbard's argument that a pure rate of
  interest can never be zero or negative.
- {ref "price-controls"}[Price controls]: the first step of Rothbard's
  argument that a price below the market's equilibrium creates an
  additional shortage, and a price above it a surplus.

Four parts come before them. {ref "reading"}[How to read it] explains
the terms every part uses, and where to look for what a theorem
assumes. {ref "claims"}[The claims] lists every premise meant to hold
of all action, with the theorems that rest on it.
{ref "manifest"}[The manifest] shows how to read the list of what a
theorem takes, and how far to trust it.
{ref "formalizing-findings"}[Findings about the formalizing] gives what
the formalizing itself turned up, across the parts.

Two parts of reference come after. {ref "vocabulary"}[The vocabulary]
gives the definitions that the theorems and the claims are written
in.
{ref "unused-claims"}[Claims no theorem uses] sets out the one
statement at the centre of the doctrine that no theorem here carries:
that there is any action at all.

{include 1 ApodicticDoc.Reading}

{include 1 ApodicticDoc.Claims}

{include 1 ApodicticDoc.Manifest}

{include 1 ApodicticDoc.Formalizing}

{include 1 ApodicticDoc.MarginalUtility}

{include 1 ApodicticDoc.Exchange}

{include 1 ApodicticDoc.TimePreference}

{include 1 ApodicticDoc.Regression}

{include 1 ApodicticDoc.Interest}

{include 1 ApodicticDoc.PriceControls}

{include 1 ApodicticDoc.Vocabulary}

{include 1 ApodicticDoc.Unused}
