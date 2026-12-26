import SectionConjecture.LogBound.PlaneAnchor.ReversePrimitive
import SectionConjecture.LogBound.PlaneAnchor.OrdinateEquation
import SectionConjecture.LogBound.PlaneAnchor.TwoOrdinates

/-! # The equations of the chosen finite plane projection

The first chart has coordinates x = s₂/s₁ and y = s₀/s₁, and the other
has u = s₁/s₂ and z = s₀/s₂. Both finite algebras are coordinate rings
on the original curve, including over the collisions.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.JoiningSection

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Polynomial

variable {K : Type} [Field K] {C : SchFT K} {P Q : C.ratPt} {n : ℕ}
    {J : JoiningSection C P Q n} [Fintype J.ι] {c d : (Fin n → J.ι) → K}
    (hX : (J.L ^ n).Generates (J.axisPair c d))
    (hP : (J.L ^ n).Generates (J.planeTriple c d))

/-- The homogeneous leading coefficients come from the same source on
the second chart, with no new choice of a projection or of a basis. -/
theorem axis_degrees [Infinite K] (aff : IsAffineOpen (J.axisOpen c))
    (aff' : IsAffineOpen (J.axisOpen d)) :
    let := (axisAlgebraMap hX).toAlgebra
    let := (axisAlgebraMap (reverse_axis hX)).toAlgebra
    ∀ [Module.Finite K[X] (J.axisRing c)] [Module.Free K[X] (J.axisRing c)]
      [Module.Finite K[X] (J.axisRing d)] [Module.Free K[X] (J.axisRing d)],
      ChartDegrees (Module.finrank K[X] (J.axisRing c))
        (Algebra.lmul K[X] (J.axisRing c) (axisOrdinate hP)).charpoly
        (Algebra.lmul K[X] (J.axisRing d)
          (axisOrdinate (plane_of_axis (reverse_axis hX)))).charpoly := by
  let hU := reverse_axis hX
  let hQ := plane_of_axis hU
  intro a b _ _ _ _
  let W := J.axisOpen c ⊓ J.axisOpen d
  have l : W ≤ J.axisOpen c := inf_le_left
  have r : W ≤ J.axisOpen d := inf_le_right
  let := (axisRes l).toAlgebra
  let := (axisRes r).toAlgebra
  have : IsLocalization.Away (algebraMap K[X] (J.axisRing c) X) Γ(C.X, W) :=
    axis_localization hX aff l rfl
  have : IsLocalization.Away (algebraMap K[X] (J.axisRing d) X) Γ(C.X, W) :=
    axis_localization hU aff' r (inf_comm _ _)
  exact two_ordinates (W := Γ(C.X, W)) (axis_constants hX hU l r)
    (axis_xu hX hU l r) (axisOrdinate hP) (axisOrdinate hQ) (axis_yxz hX hP hQ l r)

/-- A generically primitive ordinate gives the full ideal of relations
before inverting any function on the axis. -/
theorem axis_kernel [AlgebraicGeometry.IsIntegral C.X] [Nonempty (J.axisOpen c)]
    (aff : IsAffineOpen (J.axisOpen c))
    (hi : Function.Injective (axisAlgebraMap hX))
    (prim : ∀ [Algebra (FractionRing K[X]) C.X.functionField],
      (∀ r, ∃ t : FractionRing K[X],
        algebraMap (J.axisRing c) C.X.functionField (axisAlgebraMap hX r) =
          algebraMap (FractionRing K[X]) C.X.functionField t) →
      IntermediateField.adjoin (FractionRing K[X])
        {algebraMap (J.axisRing c) C.X.functionField (axisOrdinate hP)} = ⊤) :
    let := (axisAlgebraMap hX).toAlgebra
    ∀ [Module.Finite K[X] (J.axisRing c)] [Module.Free K[X] (J.axisRing c)]
      (f : K[X][X]), aeval (axisOrdinate hP) f = 0 ↔
        (Algebra.lmul K[X] (J.axisRing c) (axisOrdinate hP)).charpoly ∣ f := by
  intro ax _ _
  let := ((algebraMap (J.axisRing c) C.X.functionField).comp (axisAlgebraMap hX)).toAlgebra
  have : IsScalarTower K[X] (J.axisRing c) C.X.functionField := .of_algebraMap_eq' rfl
  have := functionField_isFractionRing_of_isAffineOpen C.X (J.axisOpen c) aff
  have : FaithfulSMul K[X] C.X.functionField :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr
      ((IsFractionRing.injective (J.axisRing c) C.X.functionField).comp hi)
  let := FractionRing.liftAlgebra K[X] C.X.functionField
  have := FractionRing.isScalarTower_liftAlgebra K[X] C.X.functionField
  obtain ⟨hd, hr⟩ := rank_of_axis (R := K[X]) (B := J.axisRing c) (L := C.X.functionField)
  have hg := prim fun r =>
    ⟨algebraMap K[X] (FractionRing K[X]) r,
      IsScalarTower.algebraMap_apply K[X] (FractionRing K[X]) C.X.functionField r⟩
  exact (ordinate_equation (IsFractionRing.injective K[X] (FractionRing K[X]))
    hr (axisOrdinate hP) hg).2

/-- Both coordinate ideals and the coefficient identities relating the two charts. -/
def HasChartEquations : Prop :=
    let := (axisAlgebraMap hX).toAlgebra
    let := (axisAlgebraMap (reverse_axis hX)).toAlgebra
    ∃ (m : ℕ) (H G : K[X][X]), 0 < m ∧ ChartDegrees m H G ∧ ChartDegrees m G H ∧
      (∀ f, aeval (axisOrdinate hP) f = 0 ↔ H ∣ f) ∧
      (∀ f, aeval (axisOrdinate (plane_of_axis (reverse_axis hX))) f = 0 ↔ G ∣ f)

/-- Two defining equations for the very same projection. The opposite
chart retains its entire kernel, including at the fibre over infinity. -/
theorem axis_equations [Infinite K] [Smooth C.π] [IsProjective C.π] [IrreducibleSpace C.X]
    (hd : ∀ z, C.π.rdim z = 1) (hn : 0 < n)
    (U : (planeMap hP).hom.image.Opens) (hΩ : (U : Set (planeMap hP).hom.image).Nonempty)
    [IsIso ((planeMap hP).hom.toImage ∣_ U)] :
    HasChartEquations hX hP := by
  let hU := reverse_axis hX
  let hQ := plane_of_axis hU
  unfold HasChartEquations
  intro a b
  have := C.π.isIntegral_of_smooth
  obtain ⟨aff, hc, dom, hi, fin, free⟩ := axisChart_finite_free hX hd hn
  obtain ⟨aff', hd', dom', hi', fin', free'⟩ := axisChart_finite_free hU hd hn
  have e := axis_degrees hX hP aff aff'
  have r := axis_degrees hU hQ aff' aff
  refine ⟨_, _, _, Module.finrank_pos, e, ?_, axis_kernel hX hP aff hi ?_,
    axis_kernel hU hQ aff' hi' ?_⟩
  · rw [← e.2.2.2.1, r.2.2.1]
    exact r
  · exact fun hx => axisOrdinate_primitive hX hP hx U hΩ
  · exact fun hx => reverse_primitive hX hP hU hQ hx U hΩ

end SectionConjecture.LogBound.PlaneAnchor.JoiningSection
