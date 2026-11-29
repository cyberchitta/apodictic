import Apodictic.Praxeology

/-!
# Time preference — Rothbard's universal, his durability corollary,
and Mises's regress

## What is proved, and what it costs

- `less_durable_preferred`: Rothbard's durability corollary (*MES*
  pp. 16–17, n. 16), for two goods whose services differ in one date.
  It costs `TimePreference` and one condition his sentence never shows
  — that preferring the sooner service carries up to the whole stream
  (`LiftsOverRest`). Only the one-slot case: more slots would chain
  preferences, and that needs transitivity of
  `Prefers`, which nothing here asserts.
- `consumption_reveals`: an act of consuming now what could have been
  had on the morrow shows a preference for now, at that date. It is
  `DemonstratedTimePreference`, applied.
- `consumption_refutes_no_preference`: the same act, under the weaker
  `NoConsumingWithoutPreference`, refutes the absence of that
  preference. It does not give the preference.
- `noConsuming_of_demonstrated` and
  `demonstrated_of_noConsuming_of_decided`: the strong claim gives the
  weak one, and the weak gives the strong back where each preference
  in question either holds or does not. The two differ by excluded
  middle on those preferences and by nothing else.
- `regress`: Mises's regress. An act of consuming that refutes the
  absence of a preference for the sooner, with no preference carrying
  from each date to the next, refutes "no preference for the sooner at
  the first date". The regress adds exactly one thing to
  `consumption_refutes_no_preference`: it carries the conclusion BACK
  to the first date. It needs only the weak claim, not
  `DemonstratedTimePreference`. Neither delivers the universal — a
  preference at one date, for one sequence, is all either reaches.
- `valuation_reading_is_free`: the rejected encoding. Define "the same
  satisfaction" from the ranking, as n. 15 does, and the
  never-prefers-later half of time preference holds in every frame,
  with no claim at all.

## What `Before` is asked for

Nothing. No theorem here uses a property of `Before`: "sooner" enters
every statement as a label on a pair of dates, never as something an
argument turns on.
-/

namespace Apodictic
namespace TimePreference

/-- **The less durable good is preferred** (*MES* pp. 16–17, n. 16: "if the
actor values the total service rendered by two consumers' goods
equally, he will, because of time preference, choose the less durable
good"), in its smallest case.

Two goods render the same shared services, called `rest`, plus one
service more. The first renders that service at the earlier date.
That dated service is called `soon`. The second renders it at the
later date. That one is called `late`. The first is read as the less
durable good, since that one service of it comes sooner. "Values the
total service equally" is read as two things. The two services are
the same satisfaction. And everything else is the same `rest`.

The conclusion is a preference, not a choice. No claim in the library
runs from the ranking to which of two goods the agent picks. -/
theorem less_durable_preferred
    {praxis : DatedFrame} {agent : praxis.Agent} {now : praxis.Time}
    (rest : Set praxis.End) (soon late : praxis.End)
    (timePreference : TimePreference praxis agent now)
    (same : praxis.SameSatisfaction agent soon late)
    (sooner : praxis.Before (praxis.attained soon) (praxis.attained late))
    (notPast : ¬ praxis.Before (praxis.attained soon) now)
    (lifts : praxis.LiftsOverRest agent now rest soon late) :
    praxis.Prefers agent now (insert soon rest) (insert late rest) :=
  lifts (timePreference.sooner soon late same sooner notPast)

/-- **Consuming reveals a preference for now, at that date.** -/
theorem consumption_reveals
    {praxis : DatedFrame} {agent : praxis.Agent}
    (morrows : Morrows praxis agent) (n : ℕ)
    (act : Action praxis.toActionFrame)
    (consumes : morrows.ConsumesAt n act)
    (sameAlternative : morrows.SameAlternative)
    (demonstrated : DemonstratedTimePreference act) :
    praxis.PrefersEnd agent (morrows.date n)
      (morrows.offer n) (morrows.offer (n + 1)) := by
  obtain ⟨hagent, htime, hchosen, hforgone⟩ := consumes
  subst hagent
  have hsame : praxis.SameSatisfaction act.agent act.chosen (morrows.offer (n + 1)) := by
    rw [hchosen]
    exact sameAlternative n
  have hbefore : praxis.Before (praxis.attained act.chosen)
      (praxis.attained (morrows.offer (n + 1))) := by
    rw [hchosen, morrows.dated n, morrows.dated (n + 1)]
    exact morrows.successive n
  have h := demonstrated.demonstrates _ hforgone hsame hbefore
  rw [htime, hchosen] at h
  exact h

/-- **Consuming refutes the absence of a preference, at that date.**
The weak counterpart of `consumption_reveals`: the same hypotheses
with `NoConsumingWithoutPreference` in place of
`DemonstratedTimePreference`, and the conclusion a double negation. -/
theorem consumption_refutes_no_preference
    {praxis : DatedFrame} {agent : praxis.Agent}
    (morrows : Morrows praxis agent) (n : ℕ)
    (act : Action praxis.toActionFrame)
    (consumes : morrows.ConsumesAt n act)
    (sameAlternative : morrows.SameAlternative)
    (noConsuming : NoConsumingWithoutPreference act) :
    ¬ ¬ praxis.PrefersEnd agent (morrows.date n)
      (morrows.offer n) (morrows.offer (n + 1)) := by
  obtain ⟨hagent, htime, hchosen, hforgone⟩ := consumes
  subst hagent
  have hsame : praxis.SameSatisfaction act.agent act.chosen (morrows.offer (n + 1)) := by
    rw [hchosen]
    exact sameAlternative n
  have hbefore : praxis.Before (praxis.attained act.chosen)
      (praxis.attained (morrows.offer (n + 1))) := by
    rw [hchosen, morrows.dated n, morrows.dated (n + 1)]
    exact morrows.successive n
  have h := noConsuming.refutes _ hforgone hsame hbefore
  rw [htime, hchosen] at h
  exact h

/-- **The strong claim gives the weak one.** An act that demonstrates
the preference refutes its absence. -/
theorem noConsuming_of_demonstrated
    {praxis : DatedFrame} {act : Action praxis.toActionFrame}
    (demonstrated : DemonstratedTimePreference act) :
    NoConsumingWithoutPreference act :=
  ⟨fun later hforgone hsame hbefore none =>
    none (demonstrated.demonstrates later hforgone hsame hbefore)⟩

/-- **The weak claim gives the strong one where the preference is
decided.** If each preference the claim speaks of either holds or does
not, refuting its absence produces it. The hypothesis `decided` is
excluded middle for those preferences, which the library does not
assume. So the two claims differ by excluded middle on those
preferences and by nothing else. -/
theorem demonstrated_of_noConsuming_of_decided
    {praxis : DatedFrame} {act : Action praxis.toActionFrame}
    (noConsuming : NoConsumingWithoutPreference act)
    (decided : ∀ later ∈ act.forgone,
      praxis.PrefersEnd act.agent act.time act.chosen later ∨
        ¬ praxis.PrefersEnd act.agent act.time act.chosen later) :
    DemonstratedTimePreference act :=
  ⟨fun later hforgone hsame hbefore =>
    match decided later hforgone with
    | Or.inl prefers => prefers
    | Or.inr lacks => absurd lacks (noConsuming.refutes later hforgone hsame hbefore)⟩

/-- No preference for the sooner at the first date, carried forward,
is no preference at any date of the sequence. -/
theorem no_preference_at_every_date
    {praxis : DatedFrame} {agent : praxis.Agent}
    (morrows : Morrows praxis agent)
    (none : ¬ praxis.PrefersEnd agent (morrows.date 0)
      (morrows.offer 0) (morrows.offer 1))
    (carries : morrows.NoPreferenceCarries) :
    ∀ n, ¬ praxis.PrefersEnd agent (morrows.date n)
      (morrows.offer n) (morrows.offer (n + 1)) := by
  intro n
  induction n with
  | zero => exact none
  | succ k ih => exact carries k ih

/-- **Mises's regress** (*Human Action*, ch. XVIII, §2): "If he were
not to prefer satisfaction in a nearer period of the future to that in
a remoter period, he would never consume and so satisfy wants. ... He
would not consume today, but he would not consume tomorrow either, as
the morrow would confront him with the same alternative."

It is stated from the act. Take an act of consuming at any date of the
sequence (`Morrows.ConsumesAt`). Say the act refutes the agent's
having no preference for the sooner at that date
(`NoConsumingWithoutPreference`). Then the argument refutes "no
preference for the sooner at the first date". What the argument spends
is in the signature:

- the claim that the act refutes the absence of that preference
  (from Mises's first sentence: without the preference, "he would
  never consume");
- that the act consumes at that date;
- that each day's offer is the same satisfaction as the next (his "the
  same alternative");
- that the absence of preference carries from date to date.

The conclusion is a double negation. The argument refutes the absence
of a preference at the first date. It does not produce the preference.
That follows from how Mises words the step. He carries the ABSENCE of a
preference forward ("he would not consume tomorrow either"). So does
`NoPreferenceCarries`. Getting the preference itself back from that
needs excluded middle: at the first date he either prefers the sooner
or does not. No library theorem depends on excluded middle, outside
the file of small frames (`Consistency.lean`). Suppose the condition
were carried the other way instead, as a preference passed back from
each date to the one before. Suppose too that the act showed the
preference itself (`DemonstratedTimePreference`). Then the argument
would reach the preference at the first date directly. No theorem
here takes that route.

The regress as built does not need the act to show the preference
itself. Mises's
"reveals", in the same section (`DemonstratedTimePreference`), says
that the act does show the preference. That claim gives the one used here
(`noConsuming_of_demonstrated`), but the regress does not need the
extra. What it carries forward from the first date is the absence of
the preference. So the act has only to refute that absence at its own
date. -/
theorem regress
    {praxis : DatedFrame} {agent : praxis.Agent}
    (morrows : Morrows praxis agent) (n : ℕ)
    (act : Action praxis.toActionFrame)
    (consumes : morrows.ConsumesAt n act)
    (sameAlternative : morrows.SameAlternative)
    (noConsuming : NoConsumingWithoutPreference act)
    (carries : morrows.NoPreferenceCarries) :
    ¬ ¬ praxis.PrefersEnd agent (morrows.date 0)
      (morrows.offer 0) (morrows.offer 1) :=
  fun none =>
    consumption_refutes_no_preference morrows n act consumes sameAlternative noConsuming
      (no_preference_at_every_date morrows none carries n)

/-- "The same satisfaction", fixed by the ranking: the later is not
preferred to the sooner. This is the reading of *MES* pp. 15–16, n. 15.
Ice in summer "provides different (and greater) satisfactions" than ice
in winter. So the two are different goods. REJECTED as the library's
encoding. It is stated so that the rejection is checked. -/
def SameByValuation (praxis : DatedFrame) (agent : praxis.Agent)
    (now : praxis.Time) (soon late : praxis.End) : Prop :=
  ¬ praxis.PrefersEnd agent now late soon

/-- **On the valuation reading, time preference's negative half is
free.** Take any frame, agent and date. Take two ends that are the
same satisfaction by valuation. Then the later is never preferred. No
claim is carried: the signature has none. That is because the sentence
was made true by what "same" was allowed to mean.

On this reading the strict half, that the sooner IS preferred, is
NOT free. Take two ends, neither preferred to the other. The valuation
reading counts them the same satisfaction. Time preference then asserts
a preference that is not there. So on this reading the claim says one
thing. Take two ends, one before the other, the sooner not yet past.
If the later is not preferred to the sooner, then the sooner is
preferred to the later. So the pair is never left unranked. That is a
form of comparability, and neither author argues for it. -/
theorem valuation_reading_is_free (praxis : DatedFrame)
    (agent : praxis.Agent) (now : praxis.Time) :
    ∀ soon late : praxis.End,
      SameByValuation praxis agent now soon late →
        ¬ praxis.PrefersEnd agent now late soon :=
  fun _ _ same => same

#print axioms less_durable_preferred
#print axioms consumption_reveals
#print axioms consumption_refutes_no_preference
#print axioms noConsuming_of_demonstrated
#print axioms demonstrated_of_noConsuming_of_decided
#print axioms regress
#print axioms valuation_reading_is_free

end TimePreference
end Apodictic

#lint only unusedArguments
