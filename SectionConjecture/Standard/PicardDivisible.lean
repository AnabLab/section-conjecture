import Mathlib.AlgebraicGeometry.Group.Smooth
import OAI.AlgebraicGeometry.Quotients.FiniteDescent.GeometricCubeIs
import OAI.ArithmeticGeometry.OrdinaryLocus.Openness.FieldMultiplicationFlat
import OAI.ArithmeticGeometry.OrdinaryLocus.Openness.ProperPointLifting
import SectionConjecture.Foundations.CurveJacobian
import SectionConjecture.Standard.AbelJacobiTheorem

/-!
# Divisibility of `Pic⁰` of a function field over an algebraically closed field

Input of `WeilPairing.exists_nsmul_eq`. For a function field `F` over an algebraically closed
field `k` and `m ≠ 0`, every degree-zero divisor is linearly equivalent to `m` times a
degree-zero divisor:

* `SAV.AbVar.nsmul_surjective_of_isAlgClosed`: multiplication by `m ≠ 0` is onto on the
  `k`-points of an abelian variety, in every characteristic. It is finite (openai/math's cube
  identity), hence surjective, and a proper surjection has `k`-points in every fibre;
* `exists_smoothProjCurve_of_isAlgClosed`: `F` is the function field of a smooth projective
  curve over `k`, from `IsCurveFunctionField.exists_smoothProjCurve` in characteristic zero;
* `exists_principal_eq_sub_nsmul`: the divisibility, from Abel's theorem and Jacobi inversion
  (`JacobianData.abel_jacobi`) for the Jacobian of that curve, applied with `E = L = F`.
-/

namespace SectionConjecture.PicardDivisible

open AlgebraicGeometry CategoryTheory MonoidalCategory AbelKummer ConstantExtension
open IntermediateField OAI.AlgebraicGeometry.Quotients.FiniteDescent
open OAI.ArithmeticGeometry.OrdinaryLocus.Openness
open scoped MonObj TensorProduct

/-- Multiplication by `m ≠ 0` is surjective on the `k`-points of an abelian variety over an
algebraically closed field `k`, in every characteristic. -/
theorem _root_.SAV.AbVar.nsmul_surjective_of_isAlgClosed {k : Type} [Field k] [IsAlgClosed k]
    (A : SAV.AbVar k) {m : ℕ} (hm : m ≠ 0) :
    Function.Surjective (fun x : A.Point k ↦ m • x) := by
  have : Smooth A.sch.hom :=
    @smooth_of_grpObj k _ _ A.sch.hom inferInstance (inferInstanceAs (GrpObj A.sch))
      inferInstance
  have : GeometricallyConnected A.sch.hom :=
    ⟨fun _ _ y _ fst snd h ↦ by
      have := GeometricallyIrreducible.geometrically_irreducibleSpace (f := A.sch.hom) y fst snd h
      infer_instance⟩
  have hfin : IsFinite ((𝟙 A.sch : A.sch ⟶ A.sch) ^ m).left :=
    CubicalMultiplicationIs.Construction.CubicalMultiplication.isFinite A.sch
      (GeometricCubeIs.Construction.GeometricCubeIdentity.isCubical A.sch) m
      (Nat.pos_of_ne_zero hm)
  have : Surjective ((𝟙 A.sch : A.sch ⟶ A.sch) ^ m).left :=
    (FieldMultiplicationFlat.Construction.surjective_flat_multiplication_of_isFinite A.sch m).1
  have : IsProper ((𝟙 A.sch : A.sch ⟶ A.sch) ^ m).left := by
    have : IsProper (((𝟙 A.sch : A.sch ⟶ A.sch) ^ m).left ≫ A.sch.hom) := by
      rw [Over.w]
      infer_instance
    exact IsProper.of_comp _ A.sch.hom
  let e : SAV.spec k k ≅ 𝟙_ (Over (Spec (.of k))) :=
    Over.isoMk (Iso.refl _) (by simp)
  intro s
  obtain ⟨a, ha⟩ :=
    ProperPointLifting.Construction.exists_point_lift_of_proper_surjective
      ((𝟙 A.sch : A.sch ⟶ A.sch) ^ m) (e.inv ≫ Additive.toMul s)
  refine ⟨Additive.ofMul (e.hom ≫ a), Additive.toMul.injective ?_⟩
  change (e.hom ≫ a) ^ m = Additive.toMul s
  rw [← Category.comp_id (e.hom ≫ a), ← MonObj.comp_pow, Category.assoc, ha,
    Iso.hom_inv_id_assoc]

/-- Over an algebraically closed field, a TauCeti function field is a curve function field. -/
theorem isCurveFunctionField_of_isAlgClosed {k F : Type} [Field k] [IsAlgClosed k] [Field F]
    [Algebra k F] (hF : TauCeti.IsFunctionField k F) : IsCurveFunctionField k F where
  fg := by
    have := hF.essFiniteType
    exact IntermediateField.fg_top k F
  trdeg_eq_one := hF.trdeg_eq_one
  algClosed x hx := by
    have := IntermediateField.isAlgebraic_adjoin_simple hx.isIntegral
    have h := IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic k⟮x⟯
    have hx' : x ∈ (⊥ : IntermediateField k F) := h ▸ IntermediateField.mem_adjoin_simple_self k x
    exact IntermediateField.mem_bot.mp hx'

/-- **Standard result.** In characteristic `p > 0`, a function field `F` of one variable over
an algebraically closed field `k` is the function field of a smooth projective geometrically
integral curve `X/k`, given by its generic point `Spec F → X` (a flat monomorphism). `F` is the
function field of a regular projective curve (Stacks Project, Theorem 53.2.6, Tag 0BY1;
R. Hartshorne, *Algebraic Geometry*, Springer, 1977, Corollary I.6.12), which is smooth because
`k` is perfect (openai/math's `OAI.AlgebraicGeometry.Smooth.smooth_of_regular`) and
geometrically integral because `k` is algebraically closed.

Search: `IsCurveFunctionField.exists_smoothProjCurve` (`Standard/CurveModel.lean`) proves this
in characteristic zero; the openai/math lemmas on the normalization of `ℙ¹` in `F` that it uses
(`OAI/NumberTheory/PiExponent/Geometry/CurveNormalizationDimension.lean`) assume `CharZero`.
Nothing in Mathlib or TauCeti. -/
theorem exists_smoothProjCurve_of_charP {k F : Type} [Field k] [IsAlgClosed k] [Field F]
    [Algebra k F] (p : ℕ) [Fact p.Prime] [CharP k p] (hF : TauCeti.IsFunctionField k F) :
    ∃ (X : SmoothProjCurve k) (ξ : SAV.spec k F ⟶ X.toOver), Flat ξ.left ∧ Mono ξ.left := by
  sorry

/-- A function field over an algebraically closed field is the function field of a smooth
projective geometrically integral curve. -/
theorem exists_smoothProjCurve_of_isAlgClosed {k F : Type} [Field k] [IsAlgClosed k] [Field F]
    [Algebra k F] (hF : TauCeti.IsFunctionField k F) :
    ∃ (X : SmoothProjCurve k) (ξ : SAV.spec k F ⟶ X.toOver), Flat ξ.left ∧ Mono ξ.left := by
  obtain ⟨p, hp⟩ := CharP.exists k
  rcases CharP.char_is_prime_or_zero k p with h | rfl
  · have : Fact p.Prime := ⟨h⟩
    exact exists_smoothProjCurve_of_charP p hF
  · have : CharZero k := CharP.charP_to_charZero k
    exact (isCurveFunctionField_of_isAlgClosed hF).exists_smoothProjCurve

/-- **Divisibility of `Pic⁰`**: over an algebraically closed field `k`, for `m ≠ 0` every
degree-zero divisor `D` is linearly equivalent to `m • E` for a degree-zero divisor `E`.
Take a model `X` of `F` and its Jacobian `J`. Abel's theorem and Jacobi inversion
(`JacobianData.abel_jacobi`, with `E = L = F`) identify `Pic⁰(F)` with `J(k)` by Abel sums, and
multiplication by `m` is onto on `J(k)`. -/
theorem exists_principal_eq_sub_nsmul {k F : Type} [Field k] [IsAlgClosed k] [Field F]
    [Algebra k F] (hF : TauCeti.IsFunctionField k F) {m : ℕ} (hm : m ≠ 0)
    (D : TauCeti.Divisor k F) (hD : TauCeti.Divisor.degree D = 0) :
    ∃ E : TauCeti.Divisor k F, TauCeti.Divisor.degree E = 0 ∧
      ∃ f : Fˣ, TauCeti.Divisor.principal hF f = D - (m : ℤ) • E := by
  obtain ⟨X, ξ, hflat, hmono⟩ := exists_smoothProjCurve_of_isAlgClosed hF
  let _ : Algebra (k ⊗[k] F) F := (Algebra.TensorProduct.lid k F).toRingHom.toAlgebra
  have hlid (z : k ⊗[k] F) : algebraMap (k ⊗[k] F) F z = Algebra.TensorProduct.lid k F z := rfl
  have : IsScalarTower k (k ⊗[k] F) F :=
    IsScalarTower.of_algebraMap_eq (R := k) (S := k ⊗[k] F) (A := F) fun c ↦ by
      rw [hlid, Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.lid_tmul,
        Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_self, RingHom.id_apply]
  have hbij : Function.Bijective (algebraMap (k ⊗[k] F) F) :=
    (Algebra.TensorProduct.lid k F).bijective
  have : IsDomain (k ⊗[k] F) :=
    (Algebra.TensorProduct.lid k F).toMulEquiv.isDomain
  have : IsFractionRing (k ⊗[k] F) F :=
    IsLocalization.of_le_isUnit_of_bijective (fun _ ⟨y, hy, hxy⟩ ↦ by
      rw [← hxy]
      refine (isUnit_iff_ne_zero.mpr ?_)
      rw [Ne, ← map_zero (algebraMap (k ⊗[k] F) F), hbij.injective.eq_iff]
      exact nonZeroDivisors.ne_zero hy) hbij
  obtain ⟨R₀⟩ := TauCeti.Place.nonempty hF
  let 𝒥 := X.jacobianData
  obtain ⟨-, h₂, h₃⟩ := 𝒥.abel_jacobi ξ hflat hmono hF
    (X.rationalPointOfSpec (tensorCentre ξ hF R₀))
  set α := fun R : TauCeti.Place k F ↦
    abelValue (ofTC 𝒥.J) (𝒥.abelJacobi k (X.rationalPointOfSpec (tensorCentre ξ hF R₀)))
      (AlgHom.id k k) (tensorCentre ξ hF R)
  obtain ⟨b, hb⟩ := (ofTC 𝒥.J).nsmul_surjective_of_isAlgClosed hm (abelSum α D)
  obtain ⟨E, hE, rfl⟩ := h₃ b
  refine ⟨E, hE, h₂ _ ?_ ?_⟩
  · rw [TauCeti.Divisor.degree_sub, TauCeti.Divisor.degree_zsmul, hD, hE, mul_zero, sub_zero]
  · rw [map_sub, map_zsmul, ← hb, natCast_zsmul, sub_self]

end SectionConjecture.PicardDivisible
