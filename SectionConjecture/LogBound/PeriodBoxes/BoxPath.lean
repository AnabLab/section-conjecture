import SectionConjecture.LogBound.PeriodBoxes.TraceBasis
import SectionConjecture.LogBound.PathLifts.Odd
import SectionConjecture.LogBound.Markings.Torus
import SectionConjecture.LogBound.PathCoordinates.Twist

/-!
# A working-box marking compared with all nominated paths

Lemma 14.1 and trperiod 1077–1089, trmark 426–434. A branch of
the logarithm is supplied in the Lie coordinates of the working
box. The nominated cycle basis may differ by an arbitrary invertible
matrix modulo the level. Compare the two finite markings on the
whole fibre, including the origin corresponding to the odd splitting.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PeriodBoxes

open SAV OAI.NumberTheory.Transcendence
open Vertical Marking PathCoordinates

/-- One analytic marking for every branch, independent of
the subsequent choice of nominated path and cycle basis. -/
def BoxPathGoal : Prop :=
  ∀ {F : Type} [Field F] [Algebra F ℂ] {A : AbVar F} {g n : ℕ} [NeZero n]
    (c : Coordinates A (2 * g))
    (v : Trace.Space g ≃ₗ[ℂ] (model A).Lie (Vertical.base F ℂ))
    {Y : A.Point ℂ} (z : Trace.Space g),
    (model A).exp (Vertical.base F ℂ) (v z) = points A ℂ Y →
    let B := (c.periods v).choose
    ∃ b : Mark (2 * g) n Y,
      b.basis = (Marking.Basis.standard (2 * g) n).transport c.loc.symm ∧
      (∀ (a : Mark (2 * g) n Y) (x : Records (2 * g) n) (u : Fin (2 * g) → ℤ),
        b.pull a x = reduce n u ↔
          (model A).exp (Vertical.base F ℂ) (v ((n : ℝ)⁻¹ • (z - Trace.period B u))) =
            points A ℂ (a.point x)) ∧
      ∀ (M : ℕ), n.Coprime M → ∀ m : Fin (2 * g) → ℤ, Trace.period B m = M • z →
        ∀ a : Mark (2 * g) n Y,
          a.root = PathLifts.split M n Y ↔ M • b.shift a = reduce n m

/-- Dividing by the nonzero level and multiplying back is the identity
in the real vector space of Lie coordinates. -/
private theorem nsmul_inv_smul {g : ℕ} (n : ℕ) [NeZero n] (z : Trace.Space g) :
    n • ((n : ℝ)⁻¹ • z) = z := by
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne n)), one_smul]

/-- The standard n-torsion basis transported to the box reads the
period of an integral vector divided by the level. -/
theorem Coordinates.points_transport_reduce {F : Type} [Field F] [Algebra F ℂ] {A : AbVar F}
    {g n : ℕ} [NeZero n] (c : Coordinates A (2 * g))
    (v : Trace.Space g ≃ₗ[ℂ] (model A).Lie (Vertical.base F ℂ)) (u : Fin (2 * g) → ℤ) :
    points A ℂ (((Marking.Basis.standard (2 * g) n).transport c.loc.symm).map (reduce n u)) =
      (model A).exp (Vertical.base F ℂ)
        (v ((n : ℝ)⁻¹ • Trace.period (c.periods v).choose u)) := by
  rw [← (c.periods v).choose_spec]
  change c.point ((Marking.Basis.standard (2 * g) n).map (reduce n u)) = _
  rw [Marking.Basis.standard_reduce]
  congr 1
  funext j
  change (((u j : ℝ) / n : ℝ) : AddCircle (1 : ℝ)) =
    (((c.periods v).choose.symm ((n : ℝ)⁻¹ • Trace.period (c.periods v).choose u) j : ℝ) :
      AddCircle (1 : ℝ))
  rw [Trace.period, map_smul, ContinuousLinearEquiv.symm_apply_apply, Pi.smul_apply,
    smul_eq_mul, div_eq_inv_mul]

/-- A pulled-back label is determined by its point in the old marking. -/
private theorem pull_eq_iff {G : Type} [AddCommGroup G] {h n : ℕ} {Y : G}
    (b a : Mark h n Y) (x w : Records h n) : b.pull a x = w ↔ b.point w = a.point x := by
  constructor
  · rintro rfl
    exact b.point_pull a x
  · intro hw
    exact b.injective ((b.point_pull a x).trans hw.symm)

/-- If M times the root of `b` is the torsion point of the record `m`,
then a second root is the coprime splitting exactly when the shift
between the two markings is `m` divided by M. -/
private theorem root_eq_split_iff {G : Type} [AddCommGroup G] {h n M : ℕ} {Y : G}
    (hM : n.Coprime M) (b a : Mark h n Y) (m : Records h n)
    (hb : M • b.root = b.basis.map m) :
    a.root = PathLifts.split M n Y ↔ M • b.shift a = m := by
  have hY : M • Y = 0 := by
    rw [← b.projects, smul_comm, hb, b.basis.annihilate]
  have ha : M • a.root = b.basis.map (m - M • b.shift a) := by
    rw [map_sub, map_nsmul, ← hb, ← b.shift_eq a, smul_add, add_sub_cancel_right]
  have h0 : M • a.root = 0 ↔ M • b.shift a = m := by
    rw [ha, ← map_zero b.basis.map, b.basis.inj.eq_iff, sub_eq_zero, eq_comm]
  constructor
  · intro h
    rw [← h0, h]
    exact (PathLifts.split_spec hM hY).2
  · intro h
    exact PathLifts.split_unique hM a.projects (h0.mpr h)

/-- The analytic marking with root the image of `z / n` and the
transported standard basis compares with every nominated marking. -/
theorem boxPathGoal : BoxPathGoal := by
  intro F _ _ A g n _ c v Y z hz B
  let β := (Marking.Basis.standard (2 * g) n).transport c.loc.symm
  have key (u : Fin (2 * g) → ℤ) : points A ℂ (β.map (reduce n u)) =
      (model A).exp (Vertical.base F ℂ) (v ((n : ℝ)⁻¹ • Trace.period B u)) :=
    c.points_transport_reduce v u
  have hroot : n • (points A ℂ).symm
      ((model A).exp (Vertical.base F ℂ) (v ((n : ℝ)⁻¹ • z))) = Y := by
    apply (points A ℂ).injective
    rw [map_nsmul, AddEquiv.apply_symm_apply, ← hz,
      ← map_nsmul ((model A).exp (Vertical.base F ℂ)), ← map_nsmul v, nsmul_inv_smul]
  let b : Mark (2 * g) n Y := ⟨_, hroot, β⟩
  have hpoint (u : Fin (2 * g) → ℤ) : points A ℂ (b.point (reduce n u)) =
      (model A).exp (Vertical.base F ℂ) (v ((n : ℝ)⁻¹ • (z - Trace.period B u))) := by
    change points A ℂ ((points A ℂ).symm _ - β.map (reduce n u)) = _
    rw [map_sub, AddEquiv.apply_symm_apply, key, smul_sub, map_sub, map_sub]
  refine ⟨b, rfl, fun a x u => ?_, fun M hM m hm a => ?_⟩
  · rw [pull_eq_iff, ← hpoint, (points A ℂ).injective.eq_iff]
  · refine root_eq_split_iff hM b a (reduce n m) ?_
    change M • (points A ℂ).symm _ = β.map (reduce n m)
    apply (points A ℂ).injective
    rw [map_nsmul, AddEquiv.apply_symm_apply, key, hm, smul_comm ((n : ℝ)⁻¹) M z, map_nsmul v,
      map_nsmul ((model A).exp (Vertical.base F ℂ))]

end SectionConjecture.LogBound.PeriodBoxes
