import SectionConjecture.LogBound.ProductDisks.Factors

/-!
# Error allocation for the finitely many scalar lines

Addendum Proposition 15, (P2) and the nested preparations
of Proposition 35. Assemble binary products with a shared
signal. Every occurrence of a given line counts separately.
-/

namespace SectionConjecture.LogBound.ProductDisks

noncomputable section

open Filter Topology MeasureTheory OAI.Analysis.Harmonic
open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit ShiftedLattice CAT
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost
open Construction JointPlan Flags Flags.PhaseTests

local instance : InterpolationSystem := recovery.sky

variable {P d n m : ℕ}

open Schanuel.Window VolumeComparison
variable {r : Regime} {k o ε a b : ℝ}

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℝ}

/-- Nonnegativity and the second moment at an intermediate node. -/
theorem moments (h : Expression μ ε f n) :
    (∀ z, 0 ≤ f z) ∧ Integrable (fun z => f z ^ 2) μ := by
  cases h with
  | leaf _ hp hi _ => exact ⟨hp, hi⟩
  | node _ hp hi => exact ⟨hp, hi⟩

/-- Join two subtrees, retaining the measured error of their
combination under the same phase law. -/
theorem pair (hf : Expression μ ε f n) (hg : Expression μ ε g m) {u : Ω → ℝ}
    (hm : AEMeasurable u μ) (hp : ∀ z, 0 ≤ u z) (hu : ∀ z, u z ≤ f z + g z) :
    Expression μ ε u (n + m) := by
  have hi := integrable (moments hf).2 (moments hg).2 hm hp hu
  have tree : Expression μ ε u (∑ i : Fin 2, ![n, m] i) := by
    refine .node u hp hi ![f, g] ![n, m] ?_ ?_
    · intro i
      fin_cases i
      · exact hf
      · exact hg
    · intro z
      simpa [Fin.sum_univ_two] using hu z
  simpa [Fin.sum_univ_two] using tree

/-- An actual tensor product of scalar states in (P2) adds the
occurrence counts. The two phase maps may share coordinates. -/
theorem line {ι : Type} {F : Pod ι} {c : Pitch F} {s v u : c.Stock}
    (h : Couple s v u) {X Y : Safe F.C.mood}
    {x x' : Ω → s.P X} {y y' : Ω → v.P Y} {R : ℝ} (hr : 0 < R)
    (hx : Expression μ ε (fun z => dist (x z) (x' z) / R) n)
    (hy : Expression μ ε (fun z => dist (y z) (y' z) / R) m)
    (hm : AEMeasurable (fun z =>
      dist (h.tensor (x z) (y z)) (h.tensor (x' z) (y' z)) / R) μ) :
    Expression μ ε (fun z =>
      dist (h.tensor (x z) (y z)) (h.tensor (x' z) (y' z)) / R) (n + m) := by
  refine pair hx hy hm (fun _ => div_nonneg dist_nonneg hr.le) fun z => ?_
  rw [← add_div]
  exact div_le_div_of_nonneg_right (addCost ..) hr.le

/-- Use one scalar test for all the lines after assembling them. -/
def lines (q : Roots d m) {f : (Fin m → Circle) → ℝ}
    (h : Expression (hue (Fin m)) ε f n) : Scalar d :=
  ⟨m, q, f, (moments h).1, (moments h).2⟩

/-- Dividing by the fixed number of lines suffices, even when they
are not centered. With no lines the error is zero. -/
theorem lines_rms (q : Roots d m) {f : (Fin m → Circle) → ℝ} (he : 0 ≤ ε)
    (h : Expression (hue (Fin m)) (ε / n) f n) :
    (lines q h).rms ≤ ε := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨he, (h.estimate (by positivity)).trans
    (pow_le_pow_left₀ (by positivity) ?_ _)⟩
  by_cases hn : n = 0
  · simpa only [hn, Nat.cast_zero, zero_mul] using he
  · rw [mul_div_cancel₀ _ (by exact_mod_cast hn : (n : ℝ) ≠ 0)]

section

variable [IsProbabilityMeasure μ] {ω : ℝ}

/-- Start a new level of the preparation with a single contribution
after paying for all occurrences in the preceding level. -/
theorem repack (h : Expression μ ε f n) (he : 0 ≤ ε) (hb : n * ε ≤ b) :
    Expression μ b f 1 :=
  .leaf f (moments h).1 (moments h).2 ((h.estimate he).trans
    (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) he) hb 2))

/-- Proposition 35. The two outer estimates at ω/4 reserve one
half for the remaining tree of n occurrences. With this division
the entire error stays within ω in root mean square. -/
theorem nested (hω : 0 ≤ ω) (outer : Expression μ (ω / 4) f 2)
    (inner : Expression μ (ω / 2 / n) g n) {u : Ω → ℝ} (hm : AEMeasurable u μ)
    (hp : ∀ z, 0 ≤ u z) (hu : ∀ z, u z ≤ f z + g z) :
    Expression μ ω u 1 := by
  have hf : Expression μ (ω / 2) f 1 :=
    repack outer (by positivity) (by push_cast; linarith)
  have hg : Expression μ (ω / 2) g 1 := by
    refine repack inner (by positivity) ?_
    by_cases hn : n = 0
    · rw [hn, Nat.cast_zero, zero_mul]
      positivity
    · rw [mul_div_cancel₀ _ (by exact_mod_cast hn : (n : ℝ) ≠ 0)]
  exact repack (pair hf hg hm hp hu) (by positivity) (by push_cast; linarith)

end

/-- The outer premise of `nested` for the moving and scalar
factors on the common root cover, with no independence hypothesis. -/
theorem outer (M S : Piece d ε) {u : UnitAddTorus (Fin d) × Circle → ℝ}
    (hm : AEMeasurable u ((law d).prod circleMeasure))
    (hp : ∀ x, 0 ≤ u x)
    (hc : ∀ x, u x ≤ M.f (M.roots.read x) + S.f (S.roots.read x)) :
    Expression ((law d).prod circleMeasure) ε u 2 :=
  pair M.estimate S.estimate hm hp hc

end
end SectionConjecture.LogBound.ProductDisks
