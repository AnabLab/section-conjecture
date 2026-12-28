import SectionConjecture.LogBound.TorusExpansion.AnalyticArcTail
import SectionConjecture.LogBound.PointArc.Specialize

/-!
# The ordinary block of the physical arc

The powers of the selected roots read the full analytic point up to the
quadratic tail and the independent error. No estimate on a chosen
complex branch of a root is required for this comparison.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PointArc

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith Real
open PointRoots
open scoped Classical

variable {I J M K F : Type} [Field K] [Field F] [CharZero K] [Fintype M] [Fintype I]
  {N : ℕ} [NeZero N] {σ : K →+* completedAt none}
  {w : M → completedAt none} {e : M → ℕ+} {g : M → ℝ}
  (ι : I ↪ M) (t : I) (b : J → I) (n : ℕ) (φ : F →+* K) (X : J → PowerSeries F)
  (P : J → K) (hP : ∀ i, P i ≠ 0) (hc : ∀ i, coefficients φ X i 0 ≠ 0)
  (ha : ∀ j, ‖w j‖ < rad e g j)
  (hp : ∀ i, Priced (coefficients φ X i) ι t (b i) n none σ N g)

theorem arc_power_error {θ : ℂ} (ht : w (ι t) ^ (e (ι t) : ℕ) = θ)
    (hP₀ : ∀ i, P i ^ N = coefficients φ X i 0)
    {E : ℝ} (i : J) (herr : ‖w (ι (b i)) ^ (e (ι (b i)) : ℕ)‖ ≤ exp (-E))
    {y : ℂ} (htail : ‖y - (PowerSeries.trunc (n + 1) (X i)).eval₂ (σ.comp φ) θ‖ ≤ exp (-E)) :
    ‖(((arc ι t b n (coefficients φ X) P hP hc ha hp).roots (RingHom.id ℂ) i ^ N : ℂˣ) : ℂ) -
      y‖ ≤ 2 * exp (-E) := by
  let err := fun j => w (ι (b j)) ^ (e (ι (b j)) : ℕ)
  rw [Sample.power, RingHom.id_apply,
    arc_value ι t b n (coefficients φ X) P hP hc ha hp ht (err := err) (fun _ => rfl) hP₀,
    truncation, add_sub_right_comm, two_mul]
  exact (norm_add_le ..).trans (add_le_add ((norm_sub_rev ..).le.trans htail) herr)

end SectionConjecture.LogBound.PointArc
