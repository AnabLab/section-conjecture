import OAI.NumberTheory.Transcendence.Geo.Proj.Chart
import SectionConjecture.Standard.NormalizationCurve

/-!
# The point of `ℙ¹_O` given by a function

For N1a.2 (#1977, `Standard/NormalModelRealize.lean`): for `O ⊆ K ⊆ F` and `f ∈ F` nonzero, the
point `Spec F → ℙ¹_O` with coordinate `f`. `ℙ¹_O` is `Spec O ⨯ PSpace Bool`, with the standard
charts `PSpace.relChart` of openai/math; their rings of functions are polynomial rings over `O`
(`PSpace.relChartSpecEquiv`).

* `exists_point`: the point; it lies in the chart `false`, whose coordinate has the value `f`.
* `exists_evalAt_inv`: it lies in the chart `true`, whose coordinate has the value `f⁻¹`.
* `evalAt_C`: the values of the constants.
-/

noncomputable section

namespace SectionConjecture.Normalization

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

/-- The coordinates of a chart of `ℙ¹` have exactly one index. -/
scoped instance uniqueIndex (i : Bool) : Unique {j : Bool // j ≠ i} where
  default := ⟨!i, by simp⟩
  uniq := fun ⟨j, hj⟩ => Subtype.ext (Bool.eq_not_of_ne hj)

variable {K F : Type} [Field K] [Field F] [Algebra K F]

/-- The two coordinates `x₁/x₀` and `x₀/x₁` of `ℙ¹` are inverse to each other. -/
theorem res_ratio_mul (i j : Bool) :
    (PSpace Bool).presheaf.map (homOfLE inf_le_left :
        PSpace.chart i ⊓ PSpace.chart j ⟶ PSpace.chart i).op (PSpace.ratio i j) *
      (PSpace Bool).presheaf.map (homOfLE inf_le_right :
        PSpace.chart i ⊓ PSpace.chart j ⟶ PSpace.chart j).op (PSpace.ratio j i) = 1 := by
  refine TopCat.Presheaf.section_ext (PSpace Bool).sheaf _ _ _ fun x hx => ?_
  have h := PSpace.germ_ratio_mul i j i x hx.1 hx.2
  rw [PSpace.ratio_self, map_one] at h
  change (PSpace Bool).presheaf.germ _ x hx (_ * _) = (PSpace Bool).presheaf.germ _ x hx 1
  rw [map_mul, map_one]
  refine Eq.trans ?_ h
  congr 1
  · exact TopCat.Presheaf.germ_res_apply _ _ _ _ _
  · exact TopCat.Presheaf.germ_res_apply _ _ _ _ _

variable (O : ValuationSubring K)

/-- The point of `ℙ¹_O` with coordinate `f`. -/
theorem exists_point (f : F) : ∃ g : Spec (.of F) ⟶ Spec (.of O) ⨯ PSpace Bool,
    g ≫ prod.fst = Spec.map (CommRingCat.ofHom ((algebraMap K F).comp (algebraMap O K))) ∧
    ∃ h : ⊤ ≤ g ⁻¹ᵁ PSpace.relChart (Spec (.of O)) false,
      evalAt g _ h (PSpace.relRatio (Spec (.of O)) false true) = f := by
  obtain ⟨g, h, hg, hv⟩ := PSpace.exists_hom_relChart (S := Spec (.of O)) false
    (Spec.map (CommRingCat.ofHom ((algebraMap K F).comp (algebraMap O K))))
    (fun _ => (Scheme.ΓSpecIso (.of F)).inv f)
  refine ⟨g, hg, h, ?_⟩
  have := congrArg (Scheme.ΓSpecIso (.of F)).hom (hv default)
  refine Eq.trans ?_ (this.trans ?_)
  · rfl
  · exact congr(($((Scheme.ΓSpecIso (.of F)).inv_hom_id)).hom f)

variable {O}

omit [Algebra K F] in
/-- A point with nonzero coordinate `f` in the chart `i` lies in the other chart, where its
coordinate is `f⁻¹`. -/
theorem exists_evalAt_inv {f : F} (hf : f ≠ 0) {g : Spec (.of F) ⟶ Spec (.of O) ⨯ PSpace Bool}
    {i : Bool} (h : ⊤ ≤ g ⁻¹ᵁ PSpace.relChart (Spec (.of O)) i) (j : Bool)
    (hg : evalAt g _ h (PSpace.relRatio (Spec (.of O)) i j) = f) :
    ∃ h' : ⊤ ≤ g ⁻¹ᵁ PSpace.relChart (Spec (.of O)) j,
      evalAt g _ h' (PSpace.relRatio (Spec (.of O)) j i) = f⁻¹ := by
  have hunit : IsUnit (g.appLE _ ⊤ h (PSpace.relRatio (Spec (.of O)) i j)) := by
    have hu : IsUnit (evalAt g _ h (PSpace.relRatio (Spec (.of O)) i j)) :=
      hg ▸ isUnit_iff_ne_zero.mpr hf
    exact (MulEquiv.isUnit_map (Scheme.ΓSpecIso (.of F)).commRingCatIsoToRingEquiv).mp hu
  have hb : ⊤ ≤ g ⁻¹ᵁ (PSpace.relChart (Spec (.of O)) i ⊓ PSpace.relChart (Spec (.of O)) j) := by
    rw [← PSpace.basicOpen_relRatio, Scheme.preimage_basicOpen]
    have := Scheme.basicOpen_of_isUnit _ hunit
    rw [Scheme.Hom.appLE, CommRingCat.comp_apply, Scheme.basicOpen_res] at this
    exact this.ge.trans inf_le_right
  have h' : ⊤ ≤ g ⁻¹ᵁ PSpace.relChart (Spec (.of O)) j := hb.trans fun _ hx => hx.2
  refine ⟨h', eq_inv_of_mul_eq_one_left ?_⟩
  let y : Spec (.of F) ⟶ PSpace Bool := g ≫ prod.snd
  have hy : ⊤ ≤ y ⁻¹ᵁ (PSpace.chart i ⊓ PSpace.chart j) := hb
  have hi : ⊤ ≤ y ⁻¹ᵁ PSpace.chart i := h
  have hj : ⊤ ≤ y ⁻¹ᵁ PSpace.chart j := h'
  have e1 : evalAt g _ h (PSpace.relRatio (Spec (.of O)) i j) =
      evalAt y (PSpace.chart i) hi (PSpace.ratio i j) := (evalAt_comp g prod.snd _ hi _).symm
  have e2 : evalAt g _ h' (PSpace.relRatio (Spec (.of O)) j i) =
      evalAt y (PSpace.chart j) hj (PSpace.ratio j i) := (evalAt_comp g prod.snd _ hj _).symm
  rw [← hg, e1, e2, mul_comm, ← evalAt_map y inf_le_left hy, ← evalAt_map y inf_le_right hy,
    ← map_mul, res_ratio_mul, map_one]

/-- The value of a constant function of the chart `i`. -/
theorem evalAt_C {g : Spec (.of F) ⟶ Spec (.of O) ⨯ PSpace Bool}
    (hg : g ≫ prod.fst = Spec.map (CommRingCat.ofHom ((algebraMap K F).comp (algebraMap O K))))
    (i : Bool) (h : ⊤ ≤ g ⁻¹ᵁ PSpace.relChart (Spec (.of O)) i) (x : O) :
    evalAt g _ h (PSpace.relChartSpecEquiv (.of O) i (MvPolynomial.C x)) = algebraMap K F x := by
  refine (congrArg _ (PSpace.relChartSpecEquiv_C (.of O) i x)).trans ?_
  refine (evalAt_appLE g prod.fst le_top h le_top _).trans ?_
  simp only [hg]
  exact evalAt_specMap _ le_top x

end SectionConjecture.Normalization
