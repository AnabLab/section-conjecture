import SectionConjecture.LogBound.FlagLimits.Run

/-!
# Geometric measurements at the ordinary indices

Lemma 15.2 (`lem:source`) and Theorem 19.1 (`thm:pair5`). Pass
back to integer positions without changing the outer filter.
-/

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence.PeriodBounds
open Nonstandard Grid ValuedLattice
open scoped Alphabet
open Filter Topology

namespace SectionConjecture.LogBound.FlagLimits

noncomputable section

open FlagMetric Ranks Active Active.Stage

variable {A : ℕ → Type} [∀ k, AddCommGroup (A k)] [∀ k, Alphabet (A k)]

variable {u v : ℕ → ℕ} {c n : ℕ}
variable {Y : ℕ → Restrictions A}

variable {D : Register.Ensemble A u v c} {U : Ultrafilter (Stage u v c)}

/-- An ordinary sequence of measurements agrees with the sampled
ones up to an error tending to zero. -/
structure Tracks (U : Ultrafilter (Stage u v c)) (f : ℕ → ℝ)
    (z : Stage u v c → ℝ) : Prop where
  bounded : ∀ᶠ q in U.toFilter, q.bounded f
  error : Tendsto (fun q => q.read f - z q) U.toFilter (𝓝 0)

/-- The limit at the genuine integer indices. -/
theorem Tracks.tendsto (hU : Tendsto Stage.world U.toFilter World.good)
    {f : ℕ → ℝ} {z : Stage u v c → ℝ} (h : Tracks U f z) {r : ℝ}
    (hz : Tendsto z U.toFilter (𝓝 r)) : Tendsto f (indices hU) (𝓝 r) := by
  refine (limit_iff hU).mpr ⟨h.bounded, ?_⟩
  simpa only [sub_add_cancel, zero_add] using h.error.add hz

/-- Measured flag calculation at fixed time in the form required
by §§17 and 23. The target sequences may be chosen before the
geometric limit is taken. -/
theorem Run.ordinary {P : Sampling D U} (r : Run P Y n)
    (hU : Tendsto Stage.world U.toFilter World.good) (hn : 0 < n)
    {N : ℝ} (hc : ∀ᶠ q in U.toFilter, Register.Fits (M := q.world) u A q.i N)
    {d : ℕ} (hd : n ≤ d) {m : ℕ → ℝ}
    (hm : ∀ j < n, Tendsto (Register.reading D (Y j)) U.toFilter (𝓝 (m j)))
    (t : ℕ) {α β : ℕ → ℝ}
    (ha : Tracks U α fun q => (r.target t q).anchorSq)
    (hb : Tracks U β fun q => (r.target t q).rms) :
    let C := ((d : ℝ)^2 + 1) * N
    let M := ∑ j ∈ Finset.range n, m j
    0 ≤ M ∧ ∃ g : Reading, g.anchorSq ≤ (t : ℝ)^2 * C ∧
      Nonempty (Flags.Geometric t C M g) ∧ Tendsto α (indices hU) (𝓝 g.anchorSq) ∧
      Tendsto β (indices hU) (𝓝 g.rms) := by
  obtain ⟨h, g, h₁⟩ := r.geometry hU hn hc hd hm
  obtain ⟨hs, hg, hₐ, hᵦ⟩ := h₁ t
  exact ⟨h, g t, hs, hg, ha.tendsto hU hₐ, hb.tendsto hU hᵦ⟩

end
end SectionConjecture.LogBound.FlagLimits
