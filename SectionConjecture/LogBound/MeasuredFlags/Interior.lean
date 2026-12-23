import SectionConjecture.LogBound.MeasuredFlags.FiniteStage

/-!
# Strict simultaneous tests at ordinary indices

Theorem 19.1 (`thm:pair5`) and §23.8. At a boundary of a
rational box convergence of the discrepancies on the outer filter
does not imply the required implication of strict tests. Restrict
the stage filter to the interior *before* projecting to ordinary
indices. Use equality at the standard part of each retained stage.
-/

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence.PeriodBounds
open Nonstandard Grid ValuedLattice
open scoped Alphabet
open Filter Topology

namespace SectionConjecture.LogBound.MeasuredFlags

noncomputable section

open Flags DigitBlocks Active Active.Stage

variable {u v w : ℕ → ℕ} {c h d : ℕ}

namespace Box

variable {L : Filter (Stage u v c)} (hL : Tendsto Stage.world L World.good)

/-- A strict rational bound on each sampled standard part gives the
same strict bound on the original sequence at the projected indices.
This also works for a stage filter restricted to a single test. -/
theorem coordinate {a r : ℚ} {f : ℕ → ℝ}
    (h : ∀ᶠ q in L, q.bounded f ∧ |q.read f - (a : ℝ)| < (r : ℝ)) :
    ∀ᶠ i in indices hL, |f i - (a : ℝ)| < (r : ℝ) := by
  have lo : {i | ((a - r : ℚ) : ℝ) < f i} ∈ indices hL := by
    rw [mem]
    filter_upwards [h, hL.eventually (lower_test (a - r) f)] with q hq htest
    let : World := q.world
    apply (htest q.i).mpr
    by_contra! he
    have hs : q.read f ≤ ((a - r : ℚ) : ℝ) := by
      have hz := Limited.st_mono hq.1 (Limited.ratCast _) he
      rw [st_ratCast] at hz
      exact hz
    rw [Rat.cast_sub] at hs
    linarith only [hs, (abs_lt.mp hq.2).1]
  have hi : {i | f i < ((a + r : ℚ) : ℝ)} ∈ indices hL := by
    rw [mem]
    filter_upwards [h, hL.eventually (upper_test (a + r) f)] with q hq htest
    let : World := q.world
    apply (htest q.i).mpr
    by_contra! he
    have hs : ((a + r : ℚ) : ℝ) ≤ q.read f := by
      have hz := (Limited.ratCast _).st_mono hq.1 he
      rw [st_ratCast] at hz
      exact hz
    rw [Rat.cast_add] at hs
    linarith only [hs, (abs_lt.mp hq.2).2]
  filter_upwards [lo, hi] with i hl hu
  simp only [Rat.cast_sub, Rat.cast_add] at hl hu
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

end Box

variable {U : Ultrafilter (Stage u v c)}
variable {p : Diagram h d} [∀ k, Alphabet (p.A k)] [∀ k, Alphabet (p.B k)]
variable {a : ℕ → Registers} [∀ k, Alphabet (a k).A] [∀ k, Alphabet (a k).B]
variable {P : States p.r w u v c} {Q : States a w u v c}

namespace Charts

/-- Agreement for the two coordinates at each retained stage.
The equality is on standard parts, so infinitesimal errors are allowed. -/
structure Reads (z : Charts p P Q U) (t : ℕ) (f : ℕ → Targets h d) : Prop where
  anchor : ∀ ν j, ∀ᶠ q in U.toFilter,
    q.bounded (fun i => (f i).anchor ν j) ∧
    q.read (fun i => (f i).anchor ν j) = (z.raw ν j t q).anchorSq
  geometric : ∀ ν j, ∀ᶠ q in U.toFilter,
    q.bounded (fun i => (f i).geometric ν j) ∧
    q.read (fun i => (f i).geometric ν j) = (z.raw ν j t q).rms

variable {z : Charts p P Q U} {t : ℕ} {f : ℕ → Targets h d}

/-- Pull the *same* tuple of targets through every strict rational
box. The comparison test can use the whole tuple and can involve
both lists, the original rotation and the cloud. -/
theorem Reads.local_of_eventually (read : z.Reads t f)
    (hU : Tendsto Stage.world U.toFilter World.good)
    {ok : ℕ → Targets h d → ℝ → Prop}
    (ho : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in indices hU, ok i (f i) ε) :
    z.Local t ok := by
  intro ε hε b r _hr
  let inside := {q : Stage u v c | b.inside (fun ν j => z.raw ν j t q) r}
  let L := U.toFilter ⊓ 𝓟 inside
  have sub : L ≤ U.toFilter := inf_le_left
  have hL := hU.mono_left sub
  have hs : ∀ᶠ q in L, b.inside (fun ν j => z.raw ν j t q) r :=
    eventually_inf_principal.mpr (.of_forall fun _ hq => hq)
  have hh : ∀ᶠ i in indices hL, b.accepts (f i) r := by
    refine eventually_all.mpr fun ν => eventually_all.mpr fun j => ?_
    refine (Box.coordinate hL ?_).and (Box.coordinate hL ?_)
    · filter_upwards [(read.anchor ν j).filter_mono sub, hs] with q hq hbox
      exact ⟨hq.1, by rw [hq.2]; exact (hbox ν j).1⟩
    · filter_upwards [(read.geometric ν j).filter_mono sub, hs] with q hq hbox
      exact ⟨hq.1, by rw [hq.2]; exact (hbox ν j).2⟩
  have hsub : indices hL ≤ indices hU :=
    fun _ he => (mem hL).mpr (((mem hU).mp he).filter_mono sub)
  have ht : {i | ∃ y, b.accepts y r ∧ ok i y ε} ∈ indices hL :=
    (hh.and ((ho ε hε).filter_mono hsub)).mono fun i he => ⟨f i, he⟩
  exact eventually_inf_principal.mp ((mem hL).mp ht)

end Charts

end
end SectionConjecture.LogBound.MeasuredFlags
