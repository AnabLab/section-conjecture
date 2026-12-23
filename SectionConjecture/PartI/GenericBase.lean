import SectionConjecture.PartI.IntrinsicDivisor
import SectionConjecture.PartI.DiagonalCentre

/-!
# The generic point after extension to geometric constants

The geometric cover field in Lemma 9.3 (`lem:fibre`) is the fraction field of
the tensor product with the algebraic closure of the ground field. This
presentation identifies the generic point of the base-changed curve.
-/

namespace SectionConjecture.ConstantExtension

open AlgebraicGeometry CategoryTheory SAV
open scoped TensorProduct

noncomputable section

variable {K F : Type} [Field K] [Field F] [Algebra K F]
variable (E : IntermediateField F (Ω F)) [IsScalarTower K E (Ω F)]

/-- The canonical multiplication map from the tensor product to the geometric compositum. -/
def geometricCoverTensorMap :
    (Kbar K F) ⊗[K] E →ₐ[Kbar K F] IntermediateField.adjoin (Kbar K F) (E : Set (Ω F)) := by
  let C := Kbar K F
  let B : IntermediateField C (Ω F) := IntermediateField.adjoin C (E : Set (Ω F))
  have hB (x : E) : (x : Ω F) ∈ B :=
    IntermediateField.subset_adjoin C (E : Set (Ω F)) x.property
  have : IsScalarTower K C B := IsScalarTower.of_algebraMap_eq fun a ↦
    Subtype.ext (IsScalarTower.algebraMap_apply K C (Ω F) a)
  let f : E →ₐ[K] Ω F := IsScalarTower.toAlgHom K E (Ω F)
  let j : E →ₐ[K] B := f.codRestrict (B.toSubalgebra.restrictScalars K) hB
  exact Algebra.TensorProduct.lift (Algebra.ofId C B) j (fun _ _ ↦ mul_comm _ _)

/-- The multiplication map multiplies the two components of a pure tensor in the ambient field. -/
@[simp]
theorem geometricCoverTensorMap_tmul (a : Kbar K F) (b : E) :
    (geometricCoverTensorMap (K := K) E (a ⊗ₜ[K] b) : Ω F) = (a : Ω F) * (b : Ω F) :=
  rfl

/-- The algebra on the geometric cover field induced by tensor multiplication. -/
abbrev geometricCoverTensorAlgebra :
    Algebra ((Kbar K F) ⊗[K] E) (IntermediateField.adjoin (Kbar K F) (E : Set (Ω F))) :=
  (geometricCoverTensorMap (K := K) E).toAlgebra

/-- The induced tensor algebra is compatible with the geometric constants. -/
theorem geometricCoverTensorMap_isScalarTower :
    let B := IntermediateField.adjoin (Kbar K F) (E : Set (Ω F))
    letI : Algebra ((Kbar K F) ⊗[K] E) B := geometricCoverTensorAlgebra (K := K) E
    IsScalarTower (Kbar K F) ((Kbar K F) ⊗[K] E) B := by
  let B := IntermediateField.adjoin (Kbar K F) (E : Set (Ω F))
  let : Algebra ((Kbar K F) ⊗[K] E) B := geometricCoverTensorAlgebra (K := K) E
  exact IsScalarTower.of_algebraMap_eq (R := Kbar K F) (S := (Kbar K F) ⊗[K] E) (A := B)
    fun a ↦ ((geometricCoverTensorMap (K := K) E).commutes a).symm

/-- The multiplication map identifies the fraction field of the tensor product with the
geometric cover field. The tensor product is already a field since the constants are algebraic. -/
theorem geometricCoverTensorMap_isFractionRing [CharZero K] (hE : IsCurveFunctionField K E) :
    let B := IntermediateField.adjoin (Kbar K F) (E : Set (Ω F))
    letI : Algebra ((Kbar K F) ⊗[K] E) B := geometricCoverTensorAlgebra (K := K) E
    IsFractionRing ((Kbar K F) ⊗[K] E) B := by
  let C := Kbar K F
  let B := IntermediateField.adjoin C (E : Set (Ω F))
  let f := IsScalarTower.toAlgHom K E (Ω F)
  have hf : Set.range f = (E : Set (Ω F)) :=
    congrArg (fun A : Subalgebra F (Ω F) ↦ (A : Set (Ω F))) E.range_val
  refine isFractionRing_tensor_of_adjoin hE f B (by rw [hf])
    (geometricCoverTensorMap (K := K) E) fun x ↦ ?_
  change (geometricCoverTensorMap (K := K) E ((1 : C) ⊗ₜ[K] x) : Ω F) = (x : Ω F)
  simp only [geometricCoverTensorMap_tmul, IntermediateField.coe_one, one_mul]

/-- The inclusion of the original field via the right tensor factor is its given embedding. -/
@[simp]
theorem geometricCoverTensorMap_inc (b : E) :
    let C := Kbar K F
    let B := IntermediateField.adjoin C (E : Set (Ω F))
    letI : Algebra (C ⊗[K] E) B := geometricCoverTensorAlgebra (K := K) E
    (inc (K := K) C B b : Ω F) = (b : Ω F) := by
  change (geometricCoverTensorMap (K := K) E ((1 : Kbar K F) ⊗ₜ[K] b) : Ω F) = (b : Ω F)
  simp

/-- The induced generic point of the curve over the algebraic closure of the constants. -/
abbrev geometricCoverGenericPoint (X : SmoothProjCurve K) (η : spec K E ⟶ X.toOver) :
    spec (Kbar K F) (IntermediateField.adjoin (Kbar K F) (E : Set (Ω F))) ⟶
      (X.baseChangeModel (Kbar K F)).toOver := by
  let B := IntermediateField.adjoin (Kbar K F) (E : Set (Ω F))
  let : Algebra ((Kbar K F) ⊗[K] E) B := geometricCoverTensorAlgebra (K := K) E
  have := geometricCoverTensorMap_isScalarTower (K := K) E
  exact tensorGenericPoint (k := Kbar K F) (L := B) η

/-- The generic morphism of the geometric cover is flat and monic, and its source is a curve
function field over the extended constants. -/
theorem geometricCoverGenericPoint_properties [CharZero K] (hE : IsCurveFunctionField K E)
    (X : SmoothProjCurve K) (η : spec K E ⟶ X.toOver) (hflat : Flat η.left) (hmono : Mono η.left) :
    IsCurveFunctionField (Kbar K F) (IntermediateField.adjoin (Kbar K F) (E : Set (Ω F))) ∧
      Flat (geometricCoverGenericPoint E X η).left ∧ Mono (geometricCoverGenericPoint E X η).left := by
  let B := IntermediateField.adjoin (Kbar K F) (E : Set (Ω F))
  let : Algebra ((Kbar K F) ⊗[K] E) B := geometricCoverTensorAlgebra (K := K) E
  have := geometricCoverTensorMap_isScalarTower (K := K) E
  have := geometricCoverTensorMap_isFractionRing (K := K) E hE
  exact ⟨isCurve_geometric_cover_adjoin E hE,
    tensorGenericPoint_flat (k := Kbar K F) (L := B) η hflat,
    tensorGenericPoint_mono (k := Kbar K F) (L := B) η hmono⟩

end

end SectionConjecture.ConstantExtension
