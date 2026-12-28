import SectionConjecture.LogBound.PeriodFlags.Tilt
import SectionConjecture.LogBound.PeriodFlags.BuiltTate

/-!
# The shifted moving panel is generated, with the original connection

The rational permutation dropping the singleton coordinate is constant
in the de Rham frame. Its derivative vanishes in the comparison square.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PeriodFlags

open OAI.NumberTheory.Transcendence MatrixApprox Groups PeriodBounds MarkedSystems FormalFlags
open Matrix KummerPanel
open scoped Kronecker

variable {H : Hall} {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
    {h : ℕ} {X : Panel 2 H I} {Y : Panel 2 H J}
    {y : Fin h → H.Aˣ} {z : Fin h → C(H.Mark, ℂ)}

/-- No additional generator is required for the common shift. -/
theorem Built.tilt_of_kummer (hz : ∀ j s, Complex.exp (z j s) = H.eval s (y j))
    (hh : 0 < h) (b : Built Y (fun j => fourPanel (hz j)) X) (R : ℕ) :
    Built Y (fun j => fourPanel (hz j)) (tilt X R) := by
  have e := tilt_comparison X R
  exact Built.quot e.map e.epi (Built.tensor (built_tate_neg Y hz hh R) b)

variable {K : Type} [Field K] [CharZero K]

private theorem basisMap_deriv (e : I ≃ J) (δ : Derivation ℚ K K) :
    (basisMap K e).map δ = 0 := by
  ext i j
  simp only [Matrix.map_apply, basisMap_apply, Matrix.zero_apply]
  split <;> simp

set_option maxHeartbeats 400000 in
/-- The shifted carrier uses exactly the same differential equation. -/
theorem tilt_matrix (sound : X.Sound) (R : ℕ) (φ : H.A →+* K) :
    (tilt X R).matrix φ = X.matrix φ := by
  have : GeometricPeriods.Tin := GeometricPeriods.Tin.holds
  have : Clarity := Clarity.holds
  have : HorizontalClosure := HorizontalClosure.of_prerequisites
  have e := tilt_comparison X R
  have t := Panel.Sound.powers 2 H Unit (-(R : ℤ))
  have s := t.tensor sound
  have g := Panel.Sound.epi e.map e.epi s
  funext δ
  have sq := e.map.commutes s g φ δ
  rw [Panel.ReindexedSystem.map_dR, basisMap_map, basisMap_deriv, add_zero,
    Panel.tensor_matrix t sound, Panel.tate, Panel.powers_matrix,
    Matrix.zero_kronecker, zero_add] at sq
  exact Groups.mat_cancel_right (mbij_basisMap (R := K) (Equiv.punitProd I)).2
    (sq.trans (ReindexedEntries.unit (X.matrix φ δ)).square)

end SectionConjecture.LogBound.PeriodFlags
