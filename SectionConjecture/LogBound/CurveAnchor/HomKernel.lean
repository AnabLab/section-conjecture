import SectionConjecture.LogBound.CurveAnchor.HomBasis
import SectionConjecture.LogBound.KummerPanel.Panel

/-!
# The first two inertia kernels in the Kummer weight filtration

Write T = 1 + N for the positive meridian and U for conjugation by
its inverse. On a vector X killed by (U - 1)² the first difference
commutes with N. Multiplying the difference on the two sides by N
gives opposite values of NXN, so NX has square zero.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.CurveAnchor.Legendre

open OAI.AlgebraicGeometry.ZilberPink.Coefficients.LegendreFamily
open Matrix KummerPanel

variable {R : Type} [CommRing R]

/-- Both trace rows are invariant under simultaneous inertia. -/
lemma trace_fixed (N : Square R) (T : GL Ix R) (ht : T.val = 1 + N) :
    tracePair N * (action T⁻¹ T⁻¹).val = tracePair N := by
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  obtain ⟨X,rfl⟩ := flat_surj v
  have comm : T.val * N = N * T.val := by
    rw [ht, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one]
  rw [← mulVec_mulVec, action_apply, inv_inv, tracePair_apply, tracePair_apply]
  unfold quotient
  rw [← Matrix.mul_assoc N _ T.val, trace_mul_comm _ T.val, ← Matrix.mul_assoc,
    comm, Matrix.mul_assoc N, ← Matrix.mul_assoc T.val T⁻¹.val, Units.mul_inv,
    Matrix.one_mul, trace_mul_cycle, Units.mul_inv, Matrix.one_mul]

private lemma difference_commutes (N : Sq) (T : GL Ix ℂ) (ht : T.val = 1 + N)
    (X : Sq) (h : ((action T⁻¹ T⁻¹).val - 1)^2 *ᵥ flat X = 0) :
    let D := T⁻¹.val * X * T.val - X
    D * N = N * D := by
  let D := T⁻¹.val * X * T.val - X
  rw [sq, ← mulVec_mulVec, sub_mulVec _ _ (flat X), one_mulVec, action_apply, inv_inv] at h
  change ((action T⁻¹ T⁻¹).val - 1) *ᵥ flat D = 0 at h
  rw [sub_mulVec, one_mulVec, action_apply, inv_inv, sub_eq_zero] at h
  have H : T.val * (T⁻¹.val * D * T.val) = T.val * D :=
    congrArg _ (flat_inj h)
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul,
    ht, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one] at H
  exact add_left_cancel H

private lemma sandwich (N : Sq) (T : GL Ix ℂ) (ht : T.val = 1 + N)
    (hn : N * N = 0) (X : Sq)
    (h : ((action T⁻¹ T⁻¹).val - 1)^2 *ᵥ flat X = 0) : N * X * N = 0 := by
  have hi : T⁻¹.val = 1 - N := by
    apply T.isUnit.mul_right_inj.mp
    rw [Units.mul_inv, ht, Matrix.mul_sub, Matrix.mul_one, Matrix.add_mul, Matrix.one_mul,
      hn, add_zero, add_sub_cancel_right]
  have h₁ : N * T⁻¹.val = N := by rw [hi, Matrix.mul_sub, Matrix.mul_one, hn, sub_zero]
  have h₂ : T.val * N = N := by rw [ht, Matrix.add_mul, Matrix.one_mul, hn, add_zero]
  have H := difference_commutes N T ht X h
  dsimp only at H
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc _ T.val N, h₂,
    ← Matrix.mul_assoc N, ← Matrix.mul_assoc N T⁻¹.val, h₁,
    hi, ht, Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_one,
    sub_right_comm, sub_self, zero_sub, add_sub_cancel_left] at H
  ext i j
  exact neg_eq_self.mp (congrArg (fun Y : Sq => Y i j) H)

/-- The image of the second inertia kernel is contained in the path line. -/
theorem kernel_line (N : Sq) (T : GL Ix ℂ) (ht : T.val = 1 + N) (hn : N * N = 0)
    (v : PairIx → ℂ) (h : ((action T⁻¹ T⁻¹).val - 1)^2 *ᵥ v = 0) :
    tracePair N *ᵥ v ∈ lineW := by
  obtain ⟨X,rfl⟩ := flat_surj v
  have hh : IsNilpotent (N * X) := by
    refine ⟨2, ?_⟩
    rw [sq, ← Matrix.mul_assoc, sandwich N T ht hn X h, Matrix.zero_mul]
  rw [tracePair_apply, mem_lineW]
  exact (Matrix.isNilpotent_trace_of_isNilpotent hh).eq_zero

end SectionConjecture.LogBound.CurveAnchor.Legendre
