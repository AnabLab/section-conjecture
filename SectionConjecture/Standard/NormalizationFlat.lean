import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.FlatMono
import SectionConjecture.Standard.NormalizationCurve

/-!
# Finiteness, normality and flatness of a relative normalization

For a morphism `q : X → P`, the normalization `q.normalization` of `P` in `X` has the charts
`Spec C_U`, with `C_U` the integral closure of `Γ(P, U)` in `Γ(X, q⁻¹ U)`, for `U ⊆ P` affine open.
For N1a.2 (#1977, `Standard/NormalModelRealize.lean`), this file reads off properties of
`q.normalization` from the rings `C_U`.

* `isFinite_fromNormalization`: it is finite over `P` if the `C_U` are finite over `Γ(P, U)`.
* `stalkwiseNormal_normalization`: it is normal if the `C_U` are integrally closed.
* `flat_of_isDominant`: an integral scheme over a discrete valuation ring `O` with a dominant point
  over the generic point of `Spec O` is flat over `O`.
-/

noncomputable section

namespace SectionConjecture.Normalization

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

variable {X P : Scheme.{0}} (q : X ⟶ P) [QuasiCompact q] [QuasiSeparated q]

/-- The normalization of `P` in `X` is finite over `P` if this holds for the integral closures on
a cover of `P` by affine opens. -/
theorem isFinite_fromNormalization
    (H : ∀ x : P, ∃ U : P.Opens, x ∈ U ∧ IsAffineOpen U ∧
      letI := (q.app U).hom.toAlgebra
      Module.Finite Γ(P, U) (integralClosure Γ(P, U) Γ(X, q ⁻¹ᵁ U))) :
    IsFinite q.fromNormalization := by
  rw [IsFinite.iff_isIntegralHom_and_locallyOfFiniteType]
  refine ⟨inferInstance, (HasRingHomProperty.iff_exists_appLE (P := @LocallyOfFiniteType)
    (RingHom.finiteType_stableUnderComposition.stableUnderCompositionWithLocalizationAway
      RingHom.finiteType_holdsForLocalizationAway).1).mpr fun y => ?_⟩
  obtain ⟨U, hxU, hU, hfin⟩ := H (q.fromNormalization y)
  refine ⟨⟨U, hU⟩, ⟨q.fromNormalization ⁻¹ᵁ U, hU.preimage _⟩, hxU, le_rfl, ?_⟩
  let _ := (q.app U).hom.toAlgebra
  have h : (q.fromNormalization.app U).hom.Finite := by
    rw [Scheme.Hom.fromNormalization_app q hU, CommRingCat.hom_comp]
    exact (RingHom.Finite.of_surjective _
      (ConcreteCategory.bijective_of_isIso (q.normalizationObjIso hU).inv).2).comp
      (RingHom.finite_algebraMap.mpr hfin)
  rw [← Scheme.Hom.app_eq_appLE]
  exact h.finiteType

/-- The normalization of `P` in an integral scheme `X` is normal if the integral closures on a
cover of `P` by affine opens are integrally closed. -/
theorem stalkwiseNormal_normalization [IsIntegral X]
    (H : ∀ x : P, ∃ U : P.Opens, x ∈ U ∧ IsAffineOpen U ∧
      letI := (q.app U).hom.toAlgebra
      IsIntegrallyClosed (integralClosure Γ(P, U) Γ(X, q ⁻¹ᵁ U))) :
    OAI.NumericalDimensionOne.StalkwiseNormal q.normalization where
  integrallyClosed_stalk y := by
    obtain ⟨U, hxU, hU, hn⟩ := H (q.fromNormalization y)
    let _ := (q.app U).hom.toAlgebra
    have hV : IsAffineOpen (q.fromNormalization ⁻¹ᵁ U) := hU.preimage _
    have : Nonempty (q.fromNormalization ⁻¹ᵁ U) := ⟨⟨y, hxU⟩⟩
    have : IsIntegrallyClosed Γ(q.normalization, q.fromNormalization ⁻¹ᵁ U) :=
      IsIntegrallyClosed.of_equiv (q.normalizationObjIso hU).commRingCatIsoToRingEquiv.symm
    let y' : (q.fromNormalization ⁻¹ᵁ U : q.normalization.Opens) := ⟨y, hxU⟩
    let _ := TopCat.Presheaf.algebra_section_stalk q.normalization.presheaf y'
    have := hV.isLocalization_stalk y'
    exact isIntegrallyClosed_of_isLocalization _
      (hV.primeIdealOf y').asIdeal.primeCompl
      (Ideal.primeCompl_le_nonZeroDivisors _)

/-- An integral scheme over a Dedekind domain `O`, with a dominant point `x : Spec F → N` over the
generic point of `Spec O`, is flat over `O`. -/
theorem flat_of_isDominant {O F : Type} [CommRing O] [IsDedekindDomain O] [Field F]
    {N : Scheme.{0}} [IsIntegral N] (π : N ⟶ Spec (.of O)) (x : Spec (.of F) ⟶ N) [IsDominant x]
    (φ : O →+* F) (hφ : Function.Injective φ) (hx : x ≫ π = Spec.map (CommRingCat.ofHom φ)) :
    Flat π := by
  refine (HasRingHomProperty.iff_of_iSup_eq_top (P := @Flat) (fun V : N.affineOpens => V)
    (iSup_affineOpens_eq_top N)).mpr fun V => ?_
  let ψ : O →+* Γ(N, V.1) := ((Scheme.ΓSpecIso (.of O)).inv ≫ π.appLE ⊤ V le_top).hom
  have hψ : (π.appLE ⊤ V le_top).hom = ψ.comp (Scheme.ΓSpecIso (.of O)).hom.hom := by
    rw [← CommRingCat.hom_comp, Iso.hom_inv_id_assoc]
  rw [hψ]
  refine RingHom.Flat.comp (RingHom.Flat.of_bijective
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of O)).hom)) ?_
  let _ := ψ.toAlgebra
  change Module.Flat O Γ(N, V.1)
  rcases isEmpty_or_nonempty V.1 with hV | hV
  · have hbot : V.1 = ⊥ := by
      ext z
      exact ⟨fun hz => (hV.false ⟨z, hz⟩).elim, fun hz => hz.elim⟩
    have : Subsingleton Γ(N, V.1) :=
      CommRingCat.subsingleton_of_isTerminal (N.sheaf.isTerminalOfEqEmpty hbot)
    infer_instance
  have hxV : ⊤ ≤ x ⁻¹ᵁ V.1 := fun z _ => by
    obtain ⟨z', hz'⟩ := x.denseRange.exists_mem_open V.1.isOpen
      (by simpa [Set.nonempty_coe_sort] using hV)
    rwa [Subsingleton.elim z z']
  have hinj : Function.Injective ψ := by
    have h : (evalAt x V.1 hxV).comp ψ = φ := by
      ext a
      have h' : ⊤ ≤ (x ≫ π) ⁻¹ᵁ ⊤ := le_top
      refine (evalAt_appLE x π le_top hxV h' ((Scheme.ΓSpecIso (.of O)).inv a)).trans ?_
      simp only [hx]
      exact evalAt_specMap φ le_top a
    exact Function.Injective.of_comp (f := evalAt x V.1 hxV) (by
      rw [← RingHom.coe_comp, h]; exact hφ)
  have : FaithfulSMul O Γ(N, V.1) := (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  have : IsDomain Γ(N, V.1) := inferInstance
  infer_instance

end SectionConjecture.Normalization
