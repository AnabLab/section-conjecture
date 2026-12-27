import OAI.AlgebraicGeometry.HilbertScheme.Presentations.Proper.CoherentCohomology
import OAI.AlgebraicGeometry.PELModuli.IntegralModel.Proper.FlatSectionBaseChange
import SectionConjecture.Standard.ConnectedFibres.Sections

/-!
# A finite complex computing global functions universally

Let `f : X ⟶ S` be proper and flat over a Noetherian affine scheme. There is a map `d` of finite
projective modules over `Γ(S, ⊤)` such that, for every algebra `B`, the kernel of `d` over `B` is
the module of global functions of `X` over `B` (`exists_sections_model`); see
[EGA III₂, Théorème 6.10.5] and [Stacks, Tag 0B91]. This is the argument of
`OAI.AlgebraicGeometry.PELModuli.IntegralModel.Proper.FlatCech`, which is stated there in the lowest
universe.
-/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct
open AlgebraicGeometry.Scheme.Modules
open OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.Quotients.FiniteDescent
open OAI.AlgebraicGeometry.SheafCohomology.Projective.OrderedBaseCech.Scheme.Modules
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Line.Bundles

universe u

namespace SectionConjecture.Standard.ConnectedFibres

theorem exists_cech_model {X S : Scheme.{u}} [IsAffine S] [IsNoetherianRing Γ(S, ⊤)]
    (f : X ⟶ S) [IsProper f] [Flat f] (L : LineBundle X)
    {ι : Type u} [LinearOrder ι] [Finite ι] (U : ι → X.Opens)
    (hU : iSup U = ⊤) (ha : ∀ i, IsAffineOpen (U i)) :
    ∃ (D : CochainComplex (ModuleCat.{u} Γ(S, ⊤)) ℕ)
      (φ : D ⟶ orderedBaseCechComplex f L.sheaf U),
      QuasiIso φ ∧ (∀ q, Module.Finite Γ(S, ⊤) (D.X q)) ∧
      (∀ q, Module.Projective Γ(S, ⊤) (D.X q)) ∧
      (∀ (Y T : Scheme.{u}) [IsAffine T] (a : Y ⟶ X) (ρ : Y ⟶ T)
        (g : T ⟶ S) (hp : IsPullback a ρ f g),
        QuasiIso (CechModelBaseChange.Construction.CechBaseChangeMap.modelMap
          a f ρ g hp.w L.sheaf U φ)) := by
  have : X.IsSeparated := ⟨by rw [← terminal.comp_from f]; infer_instance⟩
  have : L.sheaf.IsQuasicoherent :=
    LineBundleFree.Construction.LineBundleCoherence.quasicoherent L
  have : L.sheaf.IsFiniteType := by
    let : L.sheaf.IsFinitePresentation :=
      LineBundleFree.Construction.LineBundleCoherence.finitePresentation L
    obtain ⟨p, hp⟩ := SheafOfModules.IsFinitePresentation.exists_quasicoherentData L.sheaf
    refine { exists_localGeneratorsData := ⟨p.localGeneratorsData, ?_⟩ }
    constructor
    intro i
    exact (hp.isFinite_presentation i).isFiniteType_generators
  let : Fintype ι := Fintype.ofFinite ι
  obtain ⟨D, φ, hφ, -, hf, hp, ht⟩ :=
    BoundedProjectiveComplex.Construction.CochainFiniteModel.exists_finite_projective_complex
      (orderedBaseCechComplex f L.sheaf U)
      ⟨Fintype.card ι, orderedBaseCechObject_isZero_of_card_le f L.sheaf U⟩
      (fun q => OrderedCechObject.Construction.OrderedCechFlat.complex f L.sheaf
        (LineBundleFree.Construction.LineBundleCoherence.invertible L) U
        (fun q i => SheafCohomology.Cech.Cochains.IsAffineOpen.cechIntersection U ha q i) q)
      (fun q => by
        let := SheafCohomology.Projective.BaseCechBridge.baseCohomologyModule f L.sheaf q
        open HilbertScheme.Presentations.Proper.CoherentCohomology in
        have := proper_coherent_cohomologyFinite_affine f L.sheaf q
        exact Module.Finite.equiv
          (SheafCohomology.Projective.BaseCechAllDegrees.orderedBaseCechHomologyAffineHLinearEquiv
            f L.sheaf U hU ha q).symm)
  exact ⟨D, φ, hφ, hf, hp, fun Y T _ a ρ g h =>
    CechModelBaseChange.Construction.CechBaseChangeMap.modelMap_quasiIso a f ρ g L.sheaf U φ h
      (fun q i => SheafCohomology.Cech.Cochains.IsAffineOpen.cechIntersection U ha q i.1) ht⟩

/-- The kernel of `d` over isomorphic algebras. -/
theorem exists_ker_congr {R B B' D₀ D₁ : Type u} [CommRing R] [CommRing B] [Algebra R B]
    [CommRing B'] [Algebra R B'] [AddCommGroup D₀] [Module R D₀] [AddCommGroup D₁] [Module R D₁]
    (d : D₀ →ₗ[R] D₁) (σ : B ≃ₐ[R] B') :
    ∃ e : LinearMap.ker (d.baseChange B) ≃+ LinearMap.ker (d.baseChange B'),
      ∀ (b : B) (x), e (b • x) = σ b • e x := by
  let e (D : Type u) [AddCommGroup D] [Module R D] : B ⊗[R] D ≃ₗ[R] B' ⊗[R] D :=
    LinearEquiv.rTensor D σ.toLinearEquiv
  have h1 (x : B ⊗[R] D₀) : d.baseChange B' (e D₀ x) = e D₁ (d.baseChange B x) := by
    induction x with
    | tmul b x => rfl
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  have h2 (b : B) (x : B ⊗[R] D₀) : e D₀ (b • x) = σ b • e D₀ x := by
    induction x with
    | tmul c x =>
      change σ (b * c) ⊗ₜ x = (σ b * σ c) ⊗ₜ x
      rw [map_mul]
    | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]
  refine ⟨{ toFun := fun x => ⟨e D₀ x, ?_⟩, invFun := fun x => ⟨(e D₀).symm x, ?_⟩,
            left_inv := ?_, right_inv := ?_, map_add' := ?_ }, ?_⟩
  · rw [LinearMap.mem_ker, h1, LinearMap.mem_ker.mp x.2, map_zero]
  · rw [LinearMap.mem_ker]
    apply (e D₁).injective
    rw [← h1, LinearEquiv.apply_symm_apply, LinearMap.mem_ker.mp x.2, map_zero]
  · exact fun x => Subtype.ext ((e D₀).symm_apply_apply _)
  · exact fun x => Subtype.ext ((e D₀).apply_symm_apply _)
  · exact fun x y => Subtype.ext (map_add _ _ _)
  · exact fun b x => Subtype.ext (h2 b x)

theorem smul_structureModule {Y T : Scheme.{u}} (ρ : Y ⟶ T) (b : Γ(T, ⊤))
    (y : (SheafCohomology.Cech.SchemeModuleBaseBasic.Scheme.Modules.baseModulePresheaf ρ
      (structureModule Y)).obj (op ⊤)) :
    b • y = (ρ.appTop b * (show Γ(Y, ⊤) from y) : Γ(Y, ⊤)) := by
  change (Y.presheaf.map (𝟙 (op ⊤)) (ρ.appTop b) * (show Γ(Y, ⊤) from y) : Γ(Y, ⊤)) = _
  rw [CategoryTheory.Functor.map_id]
  rfl

/-- Global sections of the pullback of the structure sheaf. -/
theorem exists_pullback_sections {X Y T : Scheme.{u}} (a : Y ⟶ X) (ρ : Y ⟶ T) :
    ∃ e : (SheafCohomology.Cech.SchemeModuleBaseBasic.Scheme.Modules.baseModulePresheaf ρ
      ((Scheme.Modules.pullback a).obj (LineBundle.trivial X).sheaf)).obj (op ⊤) ≃+ Γ(Y, ⊤),
        ∀ (b : Γ(T, ⊤)) (x), e (b • x) = ρ.appTop b * e x := by
  let i := ((SheafCohomology.Cech.SchemeModuleBaseBasic.Scheme.Modules.baseModulePresheafFunctor
    ρ).mapIso (structureModulePullbackIso a)).app (op ⊤)
  refine ⟨i.toLinearEquiv.toAddEquiv, fun b x => (i.toLinearEquiv.map_smul b x).trans ?_⟩
  exact smul_structureModule ρ b _

/-- The kernel of a universal Čech model over the functions of an affine base. -/
theorem exists_kernelSections {X Y S T : Scheme.{u}} (a : Y ⟶ X) (f : X ⟶ S) (ρ : Y ⟶ T)
    (g : T ⟶ S) (h : a ≫ f = ρ ≫ g) {ι : Type u} [LinearOrder ι] (U : ι → X.Opens)
    (hU : iSup U = ⊤) {D : CochainComplex (ModuleCat.{u} Γ(S, ⊤)) ℕ}
    (φ : D ⟶ orderedBaseCechComplex f (LineBundle.trivial X).sheaf U)
    [QuasiIso (CechModelBaseChange.Construction.CechBaseChangeMap.modelMap
      a f ρ g h (LineBundle.trivial X).sheaf U φ)] :
    letI : Algebra Γ(S, ⊤) Γ(T, ⊤) := g.appTop.hom.toAlgebra
    ∃ e : LinearMap.ker ((D.d 0 1).hom.baseChange Γ(T, ⊤)) ≃+ Γ(Y, ⊤),
      ∀ (b : Γ(T, ⊤)) (x), e (b • x) = ρ.appTop b * e x := by
  let : Algebra Γ(S, ⊤) Γ(T, ⊤) := g.appTop.hom.toAlgebra
  let k : LinearMap.ker ((D.d 0 1).hom.baseChange Γ(T, ⊤)) ≃ₗ[Γ(T, ⊤)] _ :=
    CechModelSections.Construction.CechBaseChangeMap.kernelSections a f ρ g h
      (LineBundle.trivial X).sheaf U hU φ
  obtain ⟨e₂, h₂⟩ := exists_pullback_sections a ρ
  exact ⟨k.toAddEquiv.trans e₂, fun b x => (congrArg e₂ (k.map_smul b x)).trans (h₂ b (k x))⟩

/-- The kernel of a universal Čech model over an algebra. -/
theorem exists_kernelSections_algebra {X S : Scheme.{u}} [IsAffine S] (f : X ⟶ S)
    {ι : Type u} [LinearOrder ι] (U : ι → X.Opens)
    (hU : iSup U = ⊤) {D : CochainComplex (ModuleCat.{u} Γ(S, ⊤)) ℕ}
    (φ : D ⟶ orderedBaseCechComplex f (LineBundle.trivial X).sheaf U)
    (hbase : ∀ (Y T : Scheme.{u}) [IsAffine T] (a : Y ⟶ X) (ρ : Y ⟶ T)
        (g : T ⟶ S) (hp : IsPullback a ρ f g),
        QuasiIso (CechModelBaseChange.Construction.CechBaseChangeMap.modelMap
          a f ρ g hp.w (LineBundle.trivial X).sheaf U φ))
    (B : Type u) [CommRing B] [Algebra Γ(S, ⊤) B] {Y : Scheme.{u}}
    (a : Y ⟶ X) (ρ : Y ⟶ Spec (.of B)) (h : IsPullback a ρ f
      (Spec.map (CommRingCat.ofHom (algebraMap Γ(S, ⊤) B)) ≫ S.isoSpec.inv)) :
    ∃ e : LinearMap.ker ((D.d 0 1).hom.baseChange B) ≃+ Γ(Y, ⊤),
      ∀ (b : B) (x), e (b • x) = structureHom ρ b * e x := by
  let g := Spec.map (CommRingCat.ofHom (algebraMap Γ(S, ⊤) B)) ≫ S.isoSpec.inv
  let : Algebra Γ(S, ⊤) Γ(Spec (.of B), ⊤) := g.appTop.hom.toAlgebra
  have := hbase Y _ a ρ g h
  obtain ⟨e₂, h₂⟩ := exists_kernelSections a f ρ g h.w U hU φ
  let σ : B ≃ₐ[Γ(S, ⊤)] Γ(Spec (.of B), ⊤) :=
    { (Scheme.ΓSpecIso (.of B)).symm.commRingCatIsoToRingEquiv with
      commutes' := fun r => by
        have h1 : CommRingCat.ofHom (algebraMap Γ(S, ⊤) B) ≫ (Scheme.ΓSpecIso (.of B)).inv =
            g.appTop := by
          rw [Scheme.Hom.comp_appTop, Scheme.ΓSpecIso_inv_naturality]
          congr 1
          rw [← cancel_mono (S.isoSpec.hom.appTop), ← Scheme.Hom.comp_appTop, Iso.hom_inv_id]
          simp only [Scheme.Hom.id_appTop]
          change _ ≫ S.toSpecΓ.appTop = _
          rw [Scheme.toSpecΓ_appTop]
          exact Iso.inv_hom_id _
        exact congrArg (fun q => q.hom r) h1 }
  obtain ⟨e₁, h₁⟩ := exists_ker_congr (D.d 0 1).hom σ
  exact ⟨e₁.trans e₂, fun b x => (congrArg e₂ (h₁ b x)).trans (h₂ (σ b) (e₁ x))⟩

theorem exists_sections_model {X S : Scheme.{u}} [IsAffine S] [IsNoetherianRing Γ(S, ⊤)]
    (f : X ⟶ S) [IsProper f] [Flat f] :
    ∃ (D₀ D₁ : Type u) (_ : AddCommGroup D₀) (_ : Module Γ(S, ⊤) D₀)
      (_ : Module.Finite Γ(S, ⊤) D₀) (_ : Module.Projective Γ(S, ⊤) D₀)
      (_ : AddCommGroup D₁) (_ : Module Γ(S, ⊤) D₁)
      (_ : Module.Finite Γ(S, ⊤) D₁) (_ : Module.Projective Γ(S, ⊤) D₁)
      (d : D₀ →ₗ[Γ(S, ⊤)] D₁), ∀ (B : Type u) [CommRing B] [Algebra Γ(S, ⊤) B] {Y : Scheme.{u}}
        (a : Y ⟶ X) (ρ : Y ⟶ Spec (.of B)) (_ : IsPullback a ρ f
          (Spec.map (CommRingCat.ofHom (algebraMap Γ(S, ⊤) B)) ≫ S.isoSpec.inv)),
        ∃ e : LinearMap.ker (d.baseChange B) ≃+ Γ(Y, ⊤),
          ∀ (b : B) (x), e (b • x) = structureHom ρ b * e x := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  let L := LineBundle.trivial X
  obtain ⟨k, U', ha', -, hcover⟩ := L.exists_finite_affine_frames
  let U : ULift.{u} (Fin k) → X.Opens := fun i => U' i.down
  have hU : iSup U = ⊤ := by
    apply top_unique
    intro y _
    obtain ⟨i, hi⟩ := hcover y
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨i⟩, hi⟩
  obtain ⟨D, φ, hφ, hfin, hproj, hbase⟩ := exists_cech_model f L U hU fun i => ha' i.down
  exact ⟨D.X 0, D.X 1, (D.X 0).isAddCommGroup, (D.X 0).isModule, hfin 0, hproj 0,
    (D.X 1).isAddCommGroup, (D.X 1).isModule, hfin 1, hproj 1, (D.d 0 1).hom,
    fun B _ _ Y a ρ h => exists_kernelSections_algebra f U hU φ hbase B a ρ h⟩

end SectionConjecture.Standard.ConnectedFibres
