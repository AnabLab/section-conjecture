import OAI.AlgebraicGeometry.Quotients.FiniteDescent.GeometricCubeIs

/-!
# Consequences of the theorem of the cube (Mumford §6, Cor. 2–3)

Over an algebraically closed field, for a proper smooth geometrically connected commutative
group `A` and a line bundle `L` on `A` (OAI's `HilbertConstruction` line bundles, i.e.
invertible sheaves of modules), write `v a = a^* [L]` in the Picard group of `T`.

* `cube_eq_one`: the cube class of `L` along any `a b c : T ⟶ A` is trivial
  (OAI's `GeometricCubeClass.universal_class`, pulled back along `(a, b, c)`).
* `value_two`: `[2]^* L ≅ L^3 ⊗ [-1]^* L`.
* `value_mul_mul_value_mul_inv`: `v(a b) v(a b⁻¹) = v(a)^2 v(b) v(b⁻¹)`.
-/

open CategoryTheory AlgebraicGeometry
open scoped MonObj

namespace SectionConjecture.AV.CubeAlgebra

open OAI.AlgebraicGeometry.Quotients.FiniteDescent

universe u

variable {K : Type u} [Field K] [IsAlgClosed K] (A : Over (Spec (.of K))) [GrpObj A]
  [IsCommMonObj A] [IsProper A.hom] [Smooth A.hom] [GeometricallyConnected A.hom]
  (L : OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Line.Bundles.LineBundle A.left)
  {T : Over (Spec (.of K))}

local notation "v" => CubePicardValue.Construction.CubePicardClass.value A L

/-- The theorem of the cube along arbitrary maps `a b c : T ⟶ A`. -/
theorem cube_eq_one (a b c : T ⟶ A) :
    CubePicardValue.Construction.CubePicardClass.cube A L a b c = 1 := by
  have h := congrArg (PicardPullbackId.Construction.PicardPullback.map
      (CubeProductEq.Construction.CubeProductLift.hom A a b c).left)
    (GeometricCubeUniversal.Construction.GeometricCubeClass.universal_class A L)
  rw [map_one, CubePicardValue.Construction.CubePicardClass.pullback,
    CubeProductEq.Construction.CubeProductLift.first_eq,
    CubeProductEq.Construction.CubeProductLift.second_eq,
    CubeProductEq.Construction.CubeProductLift.third_eq] at h
  exact h

/-- The cube relation `v(abc) v(a) v(b) v(c) = v(ab) v(ac) v(bc)`. -/
theorem cube_relation (a b c : T ⟶ A) :
    v (a * b * c) * v a * v b * v c = v (a * b) * v (a * c) * v (b * c) :=
  div_eq_one.mp (cube_eq_one A L a b c)

/-- `[2]^* L ≅ L^3 ⊗ [-1]^* L`, as an identity of classes on `T` along `a : T ⟶ A`. -/
theorem value_two (a : T ⟶ A) : v (a * a) = v a ^ 3 * v a⁻¹ := by
  have h := cube_relation A L a a a⁻¹
  rw [mul_inv_cancel_right, mul_inv_cancel, CubePicardValue.Construction.CubePicardClass.value_one,
    mul_one, mul_one] at h
  rw [← h, pow_three']

/-- `v(a b) v(a b⁻¹) = v(a)^2 v(b) v(b⁻¹)`. -/
theorem value_mul_mul_value_mul_inv (a b : T ⟶ A) :
    v (a * b) * v (a * b⁻¹) = v a ^ 2 * v b * v b⁻¹ := by
  have h := cube_relation A L a b b⁻¹
  rw [mul_inv_cancel_right, mul_inv_cancel, CubePicardValue.Construction.CubePicardClass.value_one,
    mul_one] at h
  rw [← h, sq]

end SectionConjecture.AV.CubeAlgebra
