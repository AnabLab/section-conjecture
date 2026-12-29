import SectionConjecture.LogBound.PlaneAnchor.AxisOverlap
import SectionConjecture.LogBound.PlaneAnchor.AxisPrimitive

/-! # The primitive element at infinity

The first chart has coordinates x = s₂/s₁ and y = s₀/s₁, and the other
has u = s₁/s₂ and z = s₀/s₂. Use the same open isomorphism onto the image for both charts.
Over the generic point x = u⁻¹ and y = xz.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.JoiningSection

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Polynomial

variable {K : Type} [Field K] {C : SchFT K} {P Q : C.ratPt} {n : ℕ}
    {J : JoiningSection C P Q n} [Fintype J.ι] {c d : (Fin n → J.ι) → K}
    (hX : (J.L ^ n).Generates (J.axisPair c d))
    (hP : (J.L ^ n).Generates (J.planeTriple c d))

variable [AlgebraicGeometry.IsIntegral C.X] [Nonempty (J.axisOpen c)]
    [Nonempty (J.axisOpen d)]
    (hU : (J.L ^ n).Generates (J.axisPair d c))
    (hQ : (J.L ^ n).Generates (J.planeTriple d c))

private theorem generic_res {W : C.X.Opens} (e : W ≤ J.axisOpen c)
    (h : genericPoint C.X ∈ W) (s : J.axisRing c) :
    C.X.germOs W (genericPoint C.X) h (axisRes e s) =
      algebraMap (J.axisRing c) C.X.functionField s :=
  C.X.germOs_res (homOfLE e) _ h s

include hX in
/-- The other ordinate is primitive over the reversed parameter.
We need generic degree one only for the original plane map. -/
theorem reverse_primitive {F : Type} [Field F] [Algebra F C.X.functionField]
    (hu : ∀ r, ∃ t : F, algebraMap (J.axisRing d) C.X.functionField (axisAlgebraMap hU r) =
      algebraMap F C.X.functionField t)
    (U : (planeMap hP).hom.image.Opens) (hΩ : (U : Set (planeMap hP).hom.image).Nonempty)
    [IsIso ((planeMap hP).hom.toImage ∣_ U)] :
    IntermediateField.adjoin F
      {algebraMap (J.axisRing d) C.X.functionField (axisOrdinate hQ)} = ⊤ := by
  let W := J.axisOpen c ⊓ J.axisOpen d
  have l : W ≤ J.axisOpen c := inf_le_left
  have r : W ≤ J.axisOpen d := inf_le_right
  have hz : genericPoint C.X ∈ W := by
    constructor
    · exact ((genericPoint_spec C.X).mem_open_set_iff (J.axisOpen c).isOpen).mpr
        (by simpa using (inferInstance : Nonempty (J.axisOpen c)))
    · exact ((genericPoint_spec C.X).mem_open_set_iff (J.axisOpen d).isOpen).mpr
        (by simpa using (inferInstance : Nonempty (J.axisOpen d)))
  let φ : Γ(C.X, W) →+* C.X.functionField := C.X.germOs W _ hz
  have ec (s) : φ (axisRes l s) = algebraMap (J.axisRing c) C.X.functionField s :=
    generic_res l hz s
  have ed (s) : φ (axisRes r s) = algebraMap (J.axisRing d) C.X.functionField s :=
    generic_res r hz s
  have h := congrArg φ (axis_xu hX hU l r)
  rw [map_mul, map_one, ec, ed] at h
  obtain ⟨t, ht⟩ := hu X
  rw [ht] at h
  have hx : ∀ p, ∃ b : F, algebraMap (J.axisRing c) C.X.functionField (axisAlgebraMap hX p) =
      algebraMap F C.X.functionField b := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      obtain ⟨a, ha⟩ := hp
      obtain ⟨b, hb⟩ := hq
      exact ⟨a + b, by rw [map_add, map_add, ha, hb, map_add]⟩
    | monomial m a =>
      obtain ⟨b, hb⟩ := hu (Polynomial.C a)
      have e := congrArg φ (axis_constants hX hU l r a)
      rw [ec, ed, hb] at e
      refine ⟨b * (t⁻¹) ^ m, ?_⟩
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow, e,
        map_mul, map_pow, map_inv₀, eq_inv_of_mul_eq_one_left h]
  have e := congrArg φ (axis_yxz hX hP hQ l r)
  rw [map_mul, ec, ec, ed] at e
  apply top_unique
  rw [← axisOrdinate_primitive hX hP hx U hΩ, IntermediateField.adjoin_simple_le_iff, e]
  obtain ⟨a, ha⟩ := hx X
  rw [ha]
  exact mul_mem (IntermediateField.algebraMap_mem _ _)
    (IntermediateField.mem_adjoin_simple_self _ _)

end SectionConjecture.LogBound.PlaneAnchor.JoiningSection
