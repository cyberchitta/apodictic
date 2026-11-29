# CLAUDE.md — apodictic project brief

## What this project is

Machine-checked formalization of Austrian praxeology (Mises, Rothbard)
in Lean 4. We take Mises's claim that praxeological theorems carry
"apodictic certainty" like mathematical theorems, and audit it with a
proof assistant.

The core method is **axiom archaeology**: the verbal deductions in
*Human Action* and *Man, Economy, and State* contain suppressed
premises. Lean refuses enthymemes, so every hidden assumption must
surface as a named, documented axiom. The research output is the
minimal axiom list under each theorem (`#print axioms <thm>`), plus
the documented archaeology of where each axiom came from.

The aim behind the audit (stated 2026-09-04): Austrian conclusions
fail to match reality in known cases, so some assumption is off,
and we want to POINT AT WHICH ONE in any given situation. Two
consequences for encoding. Cut assumptions as finely as reality can
pull them apart — a compressed axiom that fails explains nothing.
And sort by kind of claim: claimed-universal facts about action are
`axiom`s (on the manifest; if false, praxeology is wrong), while
situational applicability conditions are named, documented
hypotheses in the theorem statement (the theorem does not apply
where they fail). The Austrian defence "the conditions didn't
hold" then becomes checkable rather than unfalsifiable.

## Division of labor — read this first

The human is the principal investigator and interrogator. Claude
drafts encodings, axioms, and proofs. The human must understand and
approve every axiom and every design decision. Therefore:

- NEVER silently choose an encoding that makes a proof easier. If two
  encodings differ in philosophical commitment, present the choice
  with trade-offs and STOP, unless a chartered sprint delegates it:
  then the sprint continues on the recommended branch in the draft
  library where the choice is local, and stops the dependent chain
  where it is not.
- Work alternates between sprints Claude runs alone and chunks worked
  together (human decision 2026-09-24), under a sprint charter: the
  targets, what is delegated, the hard stops. Outside a chartered
  sprint, every escalation trigger is stop-and-ask.
- Standing rules (human decision 2026-11-25). The human keeps a short
  numbered list of standing rules. A design decision one of them
  reaches is settled by the rule and recorded as made by standing
  rule, not by the human. A claim about action is never settled that
  way.
- An easy proof is a warning sign, not a success. If a theorem goes
  through suspiciously fast, check whether an axiom is stronger than
  its praxeological pedigree justifies, and raise it.
- Every `axiom` declaration carries a /-- docstring -/ with three
  required fields: `Source:` (citation to Mises/Rothbard, or "tacit"),
  `Status:` (explicit-in-tradition / suppressed-premise /
  our-reconstruction), and `Does not say:` (the nearby stronger
  claims it omits). Suppressed-premise: their argument, as written,
  uses the claim as stated here, and they never state it.
  Our-reconstruction: the claim as stated here is ours (a form, a
  separation or a premise they did not state in this shape), whether
  or not their argument needs something like it (human decision
  2026-11-27). Pedigree lives in the docstring, not in a
  separate hand-authored catalog — the axiom-by-axiom catalog is the
  source itself plus the Verso document. Docstrings are PEDIGREE
  ONLY (human decision 2026-09-04): no dates, no note paths, no
  "was tried before", no commit hashes. History lives in the lab notebook;
  the result part quotes
  docstrings live and must read as verdicts. A docstring in
  `Praxeology.lean` changes only to a wording the human has ruled;
  or by the smallest correction that makes a ruled wording true of
  the Lean; or by a clarification that a cold read confirms leaves
  its meaning unchanged (an antecedent named, a pronoun resolved).
  Either is reported to the human, before and after, and in the
  commit message. Any other rewording of one is a proposal to the
  human (human decision 2026-11-27).
- When Lean forces a decision the verbal tradition never made
  (totality? transitivity? divisibility into units?), that is a
  FINDING. Log it in the lab notebook in the session it happens; it is
  promoted to the findings chapter of the Verso document at editorial
  cadence.
- Three-tier record. The lab notebook is the contemporaneous record,
  kept outside this repository: every design decision, rejected
  alternative, dead end, and open question gets a dated entry there
  IN THE SESSION IT HAPPENS — low ceremony, no quality bar, never
  refactored for elegance. Only those four kinds (human decision
  2026-09-05): an explainer or an assessment that changes no decision
  and answers no open question stays in chat. Docstrings carry
  per-declaration pedigree (above). The Verso document is the curated
  argument, written FROM the notes at editorial cadence — it may lag
  the notebook, never contradict it. Rejected encodings enter the
  document as type-checked Lean code with the argument for their
  rejection.
- Prefer ugly proofs that compile over elegant proofs. Probative
  value is identical; refactoring is a later luxury.

## Philosophical constraints (non-negotiable)

The formalization must honor what praxeology actually claims, or the
result is a strawman Austrians can rightly dismiss:

- Ordinal preference only. No cardinal utility, no real-valued
  utility functions, not even as a convenience.
- Preference is over ends; action demonstrates preference. Keep the
  latent ranking and the choice function distinct; any bridge between
  them is a PRAXEOLOGICAL CLAIM to be flagged (Rothbard's
  demonstrated-preference doctrine, formalized).
- Time is explicit in the action framework from the start.
- No given ends–means data hanging free: means–ends links go through
  the agent's beliefs.
- Known trap ahead: marginal utility needs homogeneous units, but
  Rothbard denies indifference is demonstrable in action. Do NOT
  paper over this — it is likely the first publishable finding.

## Structure

Two lake packages in this repo:

- **Apodictic/** — the library: axioms, action framework, theorems.
  Depends on mathlib ONLY. This package must ALWAYS build standalone
  with `lake build`. It is the trusted artifact; nothing may ever
  block it.
  - Apodictic/Praxeology.lean — the COMPLETE set of claims about
    action. Nothing assertion-like anywhere else, except unruled
    claims in the draft library (below). Auditable at a
    glance. The library declares NO `axiom` (2026-09-06): a claim is
    a structure, carried by a theorem as a named hypothesis.
  - Apodictic/Consistency.lean — the consistency ledger, in Lean: a
    toy frame satisfying every axiom's statement plus asymmetry and
    the theorems' hypotheses. Evidence, not theory; nothing depends
    on it; its proofs may be classical.
  - The other modules — the vocabulary and one file per theorem
    target — are not listed here: the directory is the inventory.
    Only a file that carries a rule gets an entry.
  - ApodicticDraft — the draft library, a second `lean_lib` in the
    same lake package, created at first use and NOT a default
    target: `lake build` builds the trusted library alone, and
    `lake build ApodicticDraft` builds the draft. It imports the
    library and nothing imports it — not the library, not the
    document. Unruled claims and provisional encodings live here
    during a sprint, under the same rules as the library (constructive,
    linted, docstrings in the three fields). A ruling promotes a claim
    into `Praxeology.lean` and its theorems into the library; a claim
    ruled out stays as a rejected encoding or is deleted, as ruled.
- **ApodicticDoc/** — a Verso document package, depending on the
  Apodictic library. The connected essay lives here: the vocabulary,
  the claim, the hypotheses, the theorems and the manifest — the
  human's review surface, and the only part
  emitted to the site. It is written from the lab notebook at editorial
  cadence
  (human decision 2026-09-04) and may lag the Lean, never
  contradict it. The human reviews it in large chunks, not part by
  part (human decision 2026-09-18). Before writing or changing its
  prose, or rewording a docstring it shows, load the `document-prose`
  skill and read `ApodicticDoc/CLAUDE.md`. A part is pushed once the
  checkers are green and two fresh-agent reads have been applied: a
  cold read against the Lean and the sources, and a follow-the-page
  read by an agent given only the page's rendered text, which restates
  each step and flags any it cannot follow (human decision
  2026-11-27); the
  claims, conditions, encodings and readings of the sources in it are
  ruled beforehand, in discussion. Any library change is followed by
  a sweep for document text it made false. `generate-doc` does NOT produce Verso's own HTML:
  `ApodicticDoc/Emit/Eleventy.lean` replaces Verso's page layer and
  writes an Eleventy input tree (`lake exe generate-doc --output
  ../site/verso`, run after any document change; the tree is
  committed). It does NOT delete pages that leave the document:
  dropping or renaming a part needs a manual sweep of
  `site/verso/pages/`.
- **site/** — the doc site: an Eleventy consumer of Supramental Gold
  (wired per SG `wire-consumer`; ch-ai-tanya is the analog) that
  renders `site/verso/` into one page per Verso part. `bun run serve`
  to view; `.github/workflows/pages.yml` deploys to GitHub Pages
  without a Lean toolchain. Versions (human decision 2026-11-29): a
  new chapter is a minor bump, a rewrite of the document's prose a
  patch bump, each its own `chore:` commit before the push
  (`site/package.json`, and an entry in `site/_data/site.json`'s
  `updates`). That list keeps every minor version and only the latest
  patch, which stays last: Supramental Gold shows the last entry's
  version and date.

Invariant: if Verso lags a Lean toolchain bump, the document waits;
never downgrade the library's toolchain to accommodate the document.
Proofs over prose, always.

Plus the lab notebook, outside both packages and outside this
repository: the contemporaneous record, private, with the worklist, the
open questions and the source editions. Claude edits it as part of the
work.

## Conventions

- Lean 4 + mathlib. `lake build` in the library package must pass
  before any commit; the doc package builds when Verso supports the
  library's toolchain.
- Use mathlib order-theory vocabulary (Preorder/PartialOrder/
  LinearOrder) but do NOT reach for a stronger typeclass than the
  praxeological argument licenses just to close a goal.
- Praxeological claims are honest and legible: every universal claim
  is a named structure in Praxeology.lean and appears in the signature of
  every theorem that uses it. None may be folded into a field of the
  vocabulary, where no signature shows it. The manifest IS the
  signature, and `#lint only unusedArguments` — mandatory, never
  silenced without a recorded reason — keeps it tight. `_`-prefixing
  a hypothesis is how "this does no work" is recorded, and each such
  case is a finding. A condition that can fail becomes a named
  hypothesis wherever the linter allows; it stays a field of the
  vocabulary only where no proof uses it (human decision 2026-11-27).
  A condition no proof uses stays a field if and only if it does work
  in the vocabulary (it fixes what a claim speaks of); otherwise it is
  dropped (human decision 2026-11-27, made iff 2026-11-28). "No proof"
  here means no proof outside `Consistency.lean`: a proof in the
  ledger does not keep a field (human decision 2026-11-28).
- Praxeological claims enter at point of first use. Nothing lives in
  Praxeology.lean unless some theorem's signature carries it; doctrinally
  central axioms no theorem yet needs are parked with their
  pedigree in the lab notebook. (Human
  decision 2026-09-04: no reviewing axioms that do no work.)
- Constructive by default (human decision 2026-09-04). No
  `Classical.choice` on a theorem's manifest. When a proof stalls
  for want of a case split, ask whether the split is praxeological
  content (then it is a named praxeological claim) or logical background;
  never let mathlib's classical lemmas answer that question
  silently. Check with `#print axioms` — on a library theorem it
  must print `[propext, Quot.sound]` and nothing else.
- Consistency lives in Lean, not in notes (human decision
  2026-09-04): every praxeological claim is satisfied by the toy frame in
  `Consistency.lean`, together with the properties we intend to add
  (asymmetry) and the theorems' hypotheses (non-vacuity). It is an
  INSTANCE: `toy_law_applies` hands the toy plan to the law itself,
  so no transcription step stands between the model and what the
  theorems consume.
- Universal claims about "the agent's X" must not quantify over
  the TYPE of X-shaped structures: given one, rivals are definable
  and a claim about all of them is refutable by construction.
  Assert the claim OF the structure a theorem is handed, and let
  uniqueness be a theorem where it holds.
- Tactic style: plain tactics (intro/apply/exact/cases/constructor/
  simp). No heavy automation (no `decide`/`polyrith`-style closes)
  on philosophically load-bearing steps — the proof should be
  readable enough to audit which axioms did the work.
- Each commit message notes any change to Praxeology.lean.

## Night runs

The `unattended-run` skill has the ritual; this is what is specific
here (human decision 2026-10-13).

- A night run is a sprint: the sprint charter's delegation and hard
  stops apply to every brief.
- It works on a `run/<UTC date>-<brief>` branch in the main checkout, not a
  worktree — a worktree has a cold mathlib build and may fetch no
  cache. So no other session runs in this repo while one is going.
- The gate for each brief that touches Lean, run from `Apodictic/`:
  `lake build`, `lake build ApodicticDraft`, and
  `check-draft-isolation.sh` (which leaves the draft unbuilt — build
  it again after). There is no slower full check to hold for the end.
- Nothing under `Apodictic/Apodictic/`, `ApodicticDoc/` or `site/`
  changes unattended. New Lean goes in `Apodictic/ApodicticDraft/`.

## Current state

Not here. The worklist, the open questions and the session handoff
are in the lab notebook. This file is instructions only: it should
change when a RULE changes, not from session to session.

## Sources of record

Mises, *Human Action* (esp. chs. 1–7); Rothbard, *Man, Economy, and
State* (esp. ch. 1). When citing, verify wording against the Mises
Institute editions — do not quote from memory. The editions are
copyrighted and are not in this repository.
