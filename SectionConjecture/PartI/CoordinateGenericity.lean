import SectionConjecture.PartI.Main

/-!
# Genericity of the first coordinate in Lemma 7.1

This gives the nonconstancy of the embedding from `MarkDescent.exists_coordEmb` used in
`MarkDescent.exists_separates` (draft §7, `layerfinite.tex` l.25–37).
-/

namespace SectionConjecture.PartI.MarkDescent

open IsDedekindDomain AlgebraicGeometry CategoryTheory SAV AV
open scoped _root_.NumberField
variable {K F : Type} [Field K] [Field F] [Algebra K F] [NumberField K]

/-- A coordinate of a nondegenerate locus is generic over the algebraic constants
(draft §7, before Lemma 7.1, `lem:separate`). The dominant coordinate gives an embedding of
`K̄ F` with image `coordField η ι` acting by `ι.aut` on constants. A transcendental element of
`F` cannot map to a constant by injectivity. -/
theorem adjoin_coordEmb_ne_bot {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F} {f : GK K F → Pi1 K F}
    {E : IntermediateField ℚ K} (hF : IsCurveFunctionField K F) (D : MarkDescent φ f E)
    {s : Coord K F E → Bool} {η : PrimeSpectrum (ChartRing K F E s)} (hη : Nondegenerate η)
    {ι : Coord K F E} {j : D.FE →ₐ[E] Twist (ι : E →+* Kbar K F).toRatAlgHom (LocusField η)}
    (hjf : (IntermediateField.adjoin (Kbar K F)
      (Set.range fun a ↦ (j a : (LocusField η)))).toSubfield = coordField η ι) :
    IntermediateField.adjoin (Kbar K F) (Set.range fun a ↦ (j a : (LocusField η))) ≠ ⊥ := by
  intro hbot
  -- the coordinate `ι` on `K̄ F`, the fraction field of the chart
  obtain ⟨g, -, hc, hrange⟩ := exists_geomField_hom hF η ι (hη.1 ι)
  have hk : (Kbar K F).toSubfield ≤ geomField K F := le_sup_left
  -- the coordinate field consists of constants
  have hsub : coordField η ι = (algebraMap (Kbar K F) η.asIdeal.ResidueField).fieldRange := by
    have h := hjf.symm.trans (congrArg IntermediateField.toSubfield hbot)
    exact h
  -- the coordinate of a transcendental element `t` of `F` is a constant `c`
  have : WeilCurves.FunctionField.IsFunctionField K F := hF.isFunctionField
  obtain ⟨t, ht⟩ := WeilCurves.FunctionField.exists_transcendental K F
  have htG : algebraMap F (Ω F) t ∈ geomField K F :=
    (le_sup_right : (algebraMap F (Ω F)).fieldRange ≤ geomField K F) ⟨t, rfl⟩
  obtain ⟨c, hcg⟩ : g ⟨algebraMap F (Ω F) t, htG⟩ ∈
      (algebraMap (Kbar K F) η.asIdeal.ResidueField).fieldRange := by
    rw [← hsub, ← hrange]
    exact ⟨_, rfl⟩
  -- it is also the coordinate of the constant `ι.aut⁻¹ c`, so `t` is a constant
  have hc' := hc (ι.aut.symm c) (hk (ι.aut.symm c).property)
  rw [RingEquiv.apply_symm_apply] at hc'
  have hval : ((ι.aut.symm c : Kbar K F) : Ω F) = algebraMap F (Ω F) t := by
    have h := congrArg Subtype.val (g.injective (hc'.trans hcg))
    exact h
  have halg : IsAlgebraic K (algebraMap F (Ω F) t) := by
    rw [← hval]
    exact mem_algebraicClosure_iff.mp (ι.aut.symm c).property
  exact ht ((isAlgebraic_algebraMap_iff (algebraMap F (Ω F)).injective).mp halg)

end SectionConjecture.PartI.MarkDescent
