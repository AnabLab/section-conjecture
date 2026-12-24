import SectionConjecture.PartI.AbelGraph
import SectionConjecture.PartI.PointedRestriction
import SectionConjecture.PartI.PointField

/-!
# A common field of definition for a geometric function and a point

In the comparison of marked residue graphs in §8, enlarge the constants until the
chosen function descends and there is a rational place to use as an Abel map base point.
-/

namespace SectionConjecture.PartI

attribute [local instance] MarkedConstantExtension.field MarkedConstantExtension.algebra

section

variable {K F L : Type} [Field K] [Field F] [Algebra K F] [Field L]

/-- A point defined over the coefficients restricts to a rational place on
the chosen constant extension in draft §8, `lem:graph`. -/
theorem MarkedConstantExtension.exists_rational_place [CharZero L]
    {j : L →+* Kbar K F} (B : MarkedConstantExtension j)
    (W : ValuationSubring (Ω F)) (hW : PointDefinedOver W j) :
    ∃ P : Place L B.fieldType, P.IsRational ∧
      LiesOver L B.fieldType (W.comap B.e.symm.toRingHom) P := by
  let m := B.e.symm.toRingHom.comp (algebraMap B.fieldType (Ω B.fieldType))
  have hm : m.fieldRange =
      ((Kbar K F).val.toRingHom.comp j).fieldRange ⊔ (algebraMap F (Ω F)).fieldRange := by
    simpa only [m, RingHom.map_fieldRange] using B.base_range
  have hc (a : L) : m (algebraMap L B.fieldType a) = (j a : Ω F) := by
    apply B.e.injective
    change B.e (B.e.symm (algebraMap B.fieldType (Ω B.fieldType)
      (algebraMap L B.fieldType a))) = B.e (j a)
    rw [B.e.apply_symm_apply, B.e_constants, B.w_base]
    exact ((IsScalarTower.algebraMap_apply L B.fieldType (Ω B.fieldType) a).symm).trans
      (IsScalarTower.algebraMap_apply L (Kbar L B.fieldType) (Ω B.fieldType) a)
  obtain ⟨hK, hn, hres⟩ := hW
  have hk (a : L) : m (algebraMap L B.fieldType a) ∈ W := by
    rw [hc]
    exact hK (j a)
  have hnon : ∃ a : B.fieldType, m a ∉ W := by
    obtain ⟨x, hx⟩ := hn
    have hm' : algebraMap F (Ω F) x ∈ m.fieldRange := hm ▸ le_sup_right
      (α := Subfield (Ω F)) ⟨x, rfl⟩
    obtain ⟨a, ha⟩ := hm'
    exact ⟨a, ha ▸ hx⟩
  have hrs (x : B.fieldType) (hx : m x ∈ W) :
      ∃ a : L, W.valuation (m x - m (algebraMap L B.fieldType a)) < 1 := by
    have hx' : m x ∈ ((Kbar K F).val.toRingHom.comp j).fieldRange ⊔
        (algebraMap F (Ω F)).fieldRange := hm ▸ ⟨x, rfl⟩
    obtain ⟨d, hd⟩ := hres (m x) hx' hx
    obtain ⟨a, ha⟩ := d.property
    change (j a : Ω F) = (d : Ω F) at ha
    exact ⟨a, by rwa [hc, ha]⟩
  obtain ⟨P, hP, hval, _⟩ := exists_rational_place_of_residue B.curve m W hk hnon hrs
  exact ⟨P, hP, fun x ↦ (hval x).trans P.mem_valuationSubring_iff⟩

end

variable {K F : Type} [Field K] [NumberField K] [Field F] [Algebra K F]

/-- For Lemma 8.2 (`lem:graph`), a common field of definition of one geometric function
and a geometric point gives a constant extension containing that function and having a
rational place. -/
theorem exists_markedConstantExtension_of_mem_geomField (hF : IsCurveFunctionField K F)
    {x : Ω F} (hx : x ∈ geomField K F) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (j : K →+* L)
      (i : L →+* Kbar K F), (∀ a, i (j a) = algebraMap K (Kbar K F) a) ∧
        ∃ B : MarkedConstantExtension i,
          (∃ y : B.fieldType, B.e x = algebraMap B.fieldType (Ω B.fieldType) y) ∧
          ∃ P : Place L B.fieldType, P.IsRational := by
  classical
  obtain ⟨W, hWc, hWn⟩ := exists_geometric_place hF
  obtain ⟨S, hS, hW⟩ := exists_point_support hF W hWc hWn
  obtain ⟨T, hT⟩ := exists_geomField_support ({x} : Finset (Ω F)) (K := K) (by simpa using hx)
  obtain ⟨L, _, _, _, j, i, hi, hL⟩ := exists_common_galois_field (S ∪ (T : Set (Kbar K F)))
    (hS.union T.finite_toSet)
  obtain ⟨B⟩ := exists_markedConstantExtension hF j i hi
  obtain ⟨P, hP, -⟩ := B.exists_rational_place W (hW L j i hi fun t ht ↦ hL t (.inl ht))
  have hxB := hT ((Kbar K F).val.toRingHom.comp i).fieldRange
    (fun t ht ↦ by
      obtain ⟨a, rfl⟩ := hL t (.inr ht)
      exact ⟨a, rfl⟩) x (Finset.mem_singleton_self x)
  rw [← B.base_range] at hxB
  obtain ⟨_, ⟨y, rfl⟩, hy⟩ := Subfield.mem_map.mp hxB
  exact ⟨L, inferInstance, inferInstance, j, i, hi, B,
    ⟨y, (congrArg B.e hy).symm.trans (B.e.apply_symm_apply _)⟩, P, hP⟩

end SectionConjecture.PartI
