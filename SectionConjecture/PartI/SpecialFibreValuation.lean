import SectionConjecture.PartI.GenericValuation
import SectionConjecture.PartI.SpecialFibreStalk

/-!
# The good model supplies the valuation of the special fibre (#1031)

For a good model `𝒳` of `X` over `𝒪_{ℂ_p}` and a flat monomorphism `η : Spec F → X`, where
`F / ℂ_p` is a function field in one variable, `exists_isSpecialFibreValuation` gives the
valuation subring `O_Y` of `F` with `𝒳.IsSpecialFibreValuation η O_Y`, together with `hF0` of D3.8:
the residue field of `O_Y` is a function field over `κ`.

The argument is `SpecialFibreStalk.exists_valuationSubring`. Here `𝒳` is integral because its
generic fibre is (`smooth_model_integral_of_integral_generic`), the special fibre is connected
since `𝒳 → Spec 𝒪_{ℂ_p}` is geometrically connected, and `Spec F → 𝒳` is a flat monomorphism
since `Spec ℂ_p → Spec 𝒪_{ℂ_p}` is one.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

namespace SectionConjecture

namespace SmoothProjCurve.GoodModel

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra ℂ_[p] F] {X : SmoothProjCurve ℂ_[p]}

open OAI.ArithmeticGeometry.Models.SpreadingOut.SmoothGeometricIntegrality.Construction in
/-- **The valuation of the generic point of the special fibre** (#1031, item 2). For a good
model `𝒳` of `X` over `𝒪_{ℂ_p}` and the generic point `η : Spec F → X`, the local ring of `𝒳` at
the generic point of the special fibre is a valuation subring `O_Y` of `F` over `𝒪_{ℂ_p}`
(`IsSpecialFibreValuation`), and its residue field is a function field in one variable over
`κ = 𝒪_{ℂ_p}/𝔪` (`hF0` of D3.8). -/
theorem exists_isSpecialFibreValuation (hF : TauCeti.IsFunctionField ℂ_[p] F)
    (𝒳 : X.GoodModel (PadicComplexInt p)) (η : SAV.spec ℂ_[p] F ⟶ X.toOver)
    (hη : Flat η.left ∧ Mono η.left) :
    ∃ OY : OverInt p F, 𝒳.IsSpecialFibreValuation η OY ∧
      TauCeti.IsFunctionField (κ p) (ResidueField OY.1) := by
  obtain ⟨_, _⟩ := hη
  let O := PadicComplexInt p
  let ι := Spec.map (CommRingCat.ofHom (algebraMap O ℂ_[p]))
  -- `Spec ℂ_p → Spec 𝒪_{ℂ_p}` is a flat monomorphism, so the generic point of `𝒳` is one.
  have : Module.Flat O ℂ_[p] := IsLocalization.flat ℂ_[p] (nonZeroDivisors O)
  have : Flat ι := Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  have : Epi (CommRingCat.ofHom (algebraMap O ℂ_[p])) := CommRingCat.epi_iff_epi.mpr inferInstance
  have : Mono ι := Functor.map_mono Scheme.Spec (CommRingCat.ofHom (algebraMap O ℂ_[p])).op
  have : IsIso 𝒳.generic.inv.left := inferInstanceAs (IsIso ((Over.forget _).map 𝒳.generic.inv))
  have : IsIso 𝒳.generic.hom.left := inferInstanceAs (IsIso ((Over.forget _).map 𝒳.generic.hom))
  have : Flat (𝒳.genericPoint η) := by unfold genericPoint; infer_instance
  have : Mono (𝒳.genericPoint η) := by unfold genericPoint; infer_instance
  -- `𝒳` is integral, since its generic fibre `X` is.
  have : IsIntegral X.toOver.left := GeometricallyIntegral.isIntegral_of_subsingleton X.toOver.hom
  have : Nonempty ((genericFibre O).obj 𝒳.sch).left := ⟨𝒳.generic.inv.left (η.left
    (IsLocalRing.closedPoint F))⟩
  have : IsIntegral ((genericFibre O).obj 𝒳.sch).left :=
    isIntegral_of_isOpenImmersion 𝒳.generic.hom.left
  have : IsIntegral 𝒳.sch.left :=
    smooth_model_integral_of_integral_generic
      (algebraMap O ℂ_[p]) Subtype.val_injective 𝒳.sch
  have hg : 𝒳.genericPoint η ≫ 𝒳.sch.hom =
      Spec.map (CommRingCat.ofHom ((algebraMap ℂ_[p] F).comp (algebraMap O ℂ_[p]))) := by
    have h₁ := Over.w 𝒳.generic.inv
    have h₂ := Over.w η
    simp only [Over.pullback_obj_hom] at h₁
    rw [genericPoint, Category.assoc, Category.assoc, pullback.condition, ← Category.assoc
      𝒳.generic.inv.left, h₁, ← Category.assoc, h₂]
    simp [SAV.spec, ← Spec.map_comp]
  let s : Spec (.of O) := IsLocalRing.closedPoint O
  have : ConnectedSpace (𝒳.sch.hom.fiber (IsLocalRing.closedPoint O)) :=
    (inferInstance : ConnectedSpace (𝒳.sch.hom.fiber s))
  obtain ⟨W, hW, φ, h₁, h₂, h₃, _, hres⟩ :=
    SpecialFibreStalk.exists_valuationSubring O 𝒳.sch.hom hF.trdeg_eq_one _ hg
  exact ⟨⟨W, hW⟩, ⟨φ, h₁, h₂, h₃⟩, hres⟩

end SmoothProjCurve.GoodModel

end SectionConjecture
