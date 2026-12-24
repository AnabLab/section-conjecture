import SectionConjecture.PartI.GaussValuation
import SectionConjecture.AbelianVarieties.GoodReduction
import OAI.NumberTheory.Transcendence.Deep.RZ.Basic
import OAI.ArithmeticGeometry.Models.SpreadingOut.SmoothGeometricIntegrality
import OAI.AlgebraicGeometry.Foundations.Scheme.AffineOpenSmooth
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.Algebra.Category.Ring.Epi

/-!
# The stalk at the generic point of the special fibre of a smooth proper model (#1031)

Let `R` be a valuation ring with fraction field `K`, and `π : Y → Spec R` smooth, proper and
geometrically connected, with `Y` integral. Let `g : Spec F → Y` be a flat monomorphism over
`Spec R`, where `F / K` has transcendence degree `1`.

* The special fibre `π⁻¹(s)` is smooth and connected over the residue field, hence integral
  (`smooth_connected_scheme_integral`); its generic point `ξ` specializes to all of it.
* On an affine chart `Spec S ∋ ξ`, the prime of `ξ` is minimal over `𝔪_R S`, so the stalk
  `𝒪_{Y,ξ}` is a valuation ring with residue field a function field over that of `R`
  (`GaussValuation.valuationRing_and_isFunctionField`).
* `g` identifies `F` with the function field of `Y`, so the image of `𝒪_{Y,ξ}` in `F` is a
  valuation subring `W` of `F` over `R`, and `Spec W → Spec 𝒪_{Y,ξ} → Y` extends `g`.

`exists_valuationSubring` collects these facts in the form used by
`SmoothProjCurve.GoodModel.IsSpecialFibreValuation`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing TauCeti

universe u

namespace SectionConjecture.SpecialFibreStalk

section Field

open TensorProduct in
/-- A field extension `F / K` that is an epimorphism of rings is trivial. This is
`Algebra.isEpi_iff_surjective_algebraMap_of_finite` without the finiteness: over a field the
tensor square of the nonzero `F / K` is nonzero. -/
theorem surjective_algebraMap_of_isEpi (K F : Type*) [Field K] [Field F] [Algebra K F]
    [Algebra.IsEpi K F] : Function.Surjective (algebraMap K F) := by
  let R' := (Algebra.linearMap K F).range
  rcases subsingleton_or_nontrivial (F ⧸ R') with h | _
  · rwa [Submodule.Quotient.subsingleton_iff, LinearMap.range_eq_top] at h
  have : Subsingleton ((F ⧸ R') ⊗[K] (F ⧸ R')) := by
    refine subsingleton_of_forall_eq 0 fun y ↦ ?_
    induction y with
    | add a b e₁ e₂ => rwa [e₁, zero_add]
    | tmul x y =>
      obtain ⟨x, rfl⟩ := R'.mkQ_surjective x
      obtain ⟨y, rfl⟩ := R'.mkQ_surjective y
      obtain ⟨s, hs⟩ : ∃ s, 1 ⊗ₜ[K] s = x ⊗ₜ[K] y := by
        use x * y
        trans x ⊗ₜ 1 * 1 ⊗ₜ y
        · simp [(Algebra.isEpi_iff_forall_one_tmul_eq K F).mp]
        · simp
      have : R'.mkQ 1 = 0 :=
        (Submodule.Quotient.mk_eq_zero R').mpr ⟨1, map_one (algebraMap K F)⟩
      rw [← map_tmul R'.mkQ R'.mkQ, ← hs, map_tmul, this, zero_tmul]
  cases false_of_nontrivial_of_subsingleton ((F ⧸ R') ⊗[K] (F ⧸ R'))

/-- A ring map of fields whose `Spec` is a monomorphism is surjective. -/
theorem surjective_of_mono_spec {K F : Type u} [Field K] [Field F] (σ : K →+* F)
    [Mono (Spec.map (CommRingCat.ofHom σ))] : Function.Surjective σ := by
  have h1 : Mono (Scheme.Spec.map (CommRingCat.ofHom σ).op) := ‹_›
  have h2 : Mono (CommRingCat.ofHom σ).op := Scheme.Spec.mono_of_mono_map h1
  have h3 : Epi (CommRingCat.ofHom σ) := @unop_epi_of_mono _ _ _ _ _ h2
  let := σ.toAlgebra
  have : Algebra.IsEpi K F := CommRingCat.epi_iff_epi.mp h3
  exact surjective_algebraMap_of_isEpi K F

end Field

section Transfer

/-- Being a function field in one variable is invariant under isomorphism of `k`-algebras. -/
theorem isFunctionField_of_algEquiv {k E E' : Type u} [Field k] [Field E] [Field E']
    [Algebra k E] [Algebra k E'] (e : E ≃ₐ[k] E') (h : IsFunctionField k E) :
    IsFunctionField k E' := by
  have := h.essFiniteType
  have : Algebra.EssFiniteType k E' := (Algebra.EssFiniteType.iff_of_algEquiv e).mp this
  rw [isFunctionField_iff_trdeg_eq_one] at h ⊢
  rw [← e.trdeg_eq, h]

/-- The image of a valuation ring in its fraction field, as a valuation subring. -/
def valuationSubringOfFractionRing (B L : Type*) [CommRing B] [IsDomain B] [ValuationRing B]
    [Field L] [Algebra B L] [IsFractionRing B L] : ValuationSubring L where
  toSubring := (algebraMap B L).range
  mem_or_inv_mem' x := by
    rcases (ValuationRing.iff_isInteger_or_isInteger B L).mp inferInstance x with
      ⟨b, hb⟩ | ⟨b, hb⟩
    exacts [Or.inl ⟨b, hb⟩, Or.inr ⟨b, hb⟩]

/-- A valuation ring is isomorphic to its image in its fraction field. -/
def valuationSubringOfFractionRingEquiv (B L : Type*) [CommRing B] [IsDomain B]
    [ValuationRing B] [Field L] [Algebra B L] [IsFractionRing B L] :
    B ≃+* valuationSubringOfFractionRing B L :=
  RingEquiv.ofBijective
    ((algebraMap B L).codRestrict (valuationSubringOfFractionRing B L) fun b =>
      RingHom.mem_range_self _ b)
    ⟨fun _ _ h => IsFractionRing.injective B L (congrArg Subtype.val h), fun ⟨_, b, hb⟩ =>
      ⟨b, Subtype.ext hb⟩⟩

end Transfer

section Scheme

/-- The morphism `Spec 𝒪_{X,x} → X` induces an isomorphism on the stalks at the closed point. -/
theorem isIso_stalkMap_fromSpecStalk (X : Scheme.{u}) (x : X) :
    IsIso ((X.fromSpecStalk x).stalkMap (closedPoint (X.presheaf.stalk x))) := by
  have : IsIso (Scheme.stalkClosedPointTo (X.fromSpecStalk x)) := by
    rw [Scheme.stalkClosedPointTo_fromSpecStalk]
    infer_instance
  change IsIso (((X.fromSpecStalk x).stalkMap (closedPoint (X.presheaf.stalk x))) ≫
    (stalkClosedPointIso (X.presheaf.stalk x)).hom) at this
  exact IsIso.of_isIso_comp_right _ (stalkClosedPointIso (X.presheaf.stalk x)).hom

/-- A flat morphism from the spectrum of a field to an integral scheme hits the generic
point. -/
theorem base_closedPoint_eq_genericPoint {Y : Scheme.{u}} [IsIntegral Y] {F : Type u} [Field F]
    (g : Spec (.of F) ⟶ Y) [Flat g] : g (closedPoint F) = genericPoint Y := by
  obtain ⟨x, -, hx⟩ := Flat.generalizingMap g
    ((genericPoint_spec Y).specializes (Set.mem_univ (g (closedPoint F))))
  rw [← hx, Subsingleton.elim x (closedPoint F)]

/-- At the generic point `y` of an integral scheme, a ring map `ψ : 𝒪_{Y,y} → F` to a field
for which `Spec F → Spec 𝒪_{Y,y} → Y` is a monomorphism is bijective. -/
theorem bijective_of_mono {Y : Scheme.{u}} [IsIntegral Y] (y : Y) (hy : y = genericPoint Y)
    {F : Type u} [Field F] (ψ : Y.presheaf.stalk y ⟶ .of F)
    (h : Mono (Spec.map ψ ≫ Y.fromSpecStalk y)) : Function.Bijective ψ := by
  subst hy
  let : Field (Y.presheaf.stalk (genericPoint Y)) := inferInstanceAs (Field Y.functionField)
  have : Mono (Spec.map (CommRingCat.ofHom ψ.hom)) := mono_of_mono _ (Y.fromSpecStalk _)
  exact ⟨ψ.hom.injective, surjective_of_mono_spec ψ.hom⟩

/-- The stalk at the generic point of an integral scheme is the fraction field of every
stalk. -/
theorem isFractionRing_stalkSpecializes {Y : Scheme.{u}} [IsIntegral Y] {x y : Y} (h : y ⤳ x)
    (hy : y = genericPoint Y) :
    letI := (Y.presheaf.stalkSpecializes h).hom.toAlgebra
    IsFractionRing (Y.presheaf.stalk x) (Y.presheaf.stalk y) := by
  subst hy
  exact inferInstanceAs (IsFractionRing (Y.presheaf.stalk x) Y.functionField)

open OAI.ArithmeticGeometry.Models.SpreadingOut.SmoothGeometricIntegrality.Construction in
/-- **The generic point of the special fibre.** If `π : Y → Spec R` is smooth and
quasi-compact over a local ring with connected special fibre, then the special fibre has a
point `ξ` specializing to all its points. -/
theorem exists_specializes_fibre {R : Type u} [CommRing R] [IsLocalRing R] {Y : Scheme.{u}}
    (π : Y ⟶ Spec (.of R)) [Smooth π] [QuasiCompact π]
    [ConnectedSpace (π.fiber (closedPoint R))] :
    ∃ ξ : Y, π ξ = closedPoint R ∧ ∀ x : Y, π x = closedPoint R → ξ ⤳ x := by
  have : Smooth (π.fiberToSpecResidueField (closedPoint R)) :=
    inferInstanceAs (Smooth (pullback.snd _ _))
  have : QuasiCompact (π.fiberToSpecResidueField (closedPoint R)) :=
    inferInstanceAs (QuasiCompact (pullback.snd _ _))
  let s : Spec (.of R) := closedPoint R
  have : IsIntegral (π.fiber s) :=
    smooth_connected_scheme_integral
      (K := (Spec (.of R)).residueField s) (π.fiberToSpecResidueField s)
  have hr := π.range_fiberι (closedPoint R)
  refine ⟨π.fiberι _ (genericPoint (π.fiber (closedPoint R))), ?_, fun x hx => ?_⟩
  · have : π.fiberι _ (genericPoint (π.fiber (closedPoint R))) ∈
        Set.range (π.fiberι (closedPoint R)) := ⟨_, rfl⟩
    rw [hr] at this
    exact this
  · obtain ⟨x', rfl⟩ : x ∈ Set.range (π.fiberι (closedPoint R)) := hr ▸ hx
    exact ((genericPoint_spec _).specializes (Set.mem_univ x')).map (π.fiberι _).continuous

end Scheme

section Main

open OAI.AlgebraicGeometry.Foundations.Scheme SpecScalarTransport AffineOpenSmooth
  OAI.NumberTheory.Transcendence

/-- **The local ring at the generic point of the special fibre is a valuation ring.**

Let `O` be a valuation subring of `K`, let `π : Y → Spec O` be smooth and quasi-compact with
`Y` integral and connected special fibre, and let `g : Spec F → Y` be a flat monomorphism over
`Spec O`, with `F / K` of transcendence degree `1`. Then there is a valuation subring `W` of `F`
over `O` and a morphism `φ : Spec W → Y` extending `g`, sending the closed point to the generic
point of the special fibre, inducing an isomorphism of stalks there, and such that the residue
field of `W` is a function field in one variable over that of `O`. -/
theorem exists_valuationSubring {K : Type} [Field K] (O : ValuationSubring K) {Y : Scheme.{0}}
    (π : Y ⟶ Spec (.of O)) [Smooth π] [QuasiCompact π]
    [ConnectedSpace (π.fiber (closedPoint O))] [IsIntegral Y] {F : Type} [Field F]
    [Algebra K F] (htr : Algebra.trdeg K F = 1) (g : Spec (.of F) ⟶ Y) [Flat g] [Mono g]
    (hg : g ≫ π = Spec.map (CommRingCat.ofHom ((algebraMap K F).comp (algebraMap O K)))) :
    ∃ (W : ValuationSubring F) (hW : W.comap (algebraMap K F) = O) (φ : Spec (.of W) ⟶ Y),
      Spec.map (CommRingCat.ofHom (algebraMap W F)) ≫ φ = g ∧
      (∀ x : Y, π.base x = closedPoint O → φ.base (closedPoint W) ⤳ x) ∧
      IsIso (φ.stalkMap (closedPoint W)) ∧
      ∃ _ : IsLocalHom (integralMap hW),
        letI := (ResidueField.map (integralMap hW)).toAlgebra
        IsFunctionField (ResidueField O) (ResidueField W) := by
  classical
  obtain ⟨ξ, hξs, hξ⟩ := exists_specializes_fibre π
  obtain ⟨U, hU, hξU, -⟩ := exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top ξ)
  -- The affine chart `S = Γ(Y, U)` and the prime `q` of `ξ`.
  let S := Γ(Y, U)
  let : Algebra O S := specSectionScalarAlgebra π U
  have : Algebra.Smooth O S := specSectionScalarAlgebra_smooth π U hU
  let P := hU.primeIdealOf ⟨ξ, hξU⟩
  have hPξ : hU.fromSpec P = ξ := hU.fromSpec_primeIdealOf ⟨ξ, hξU⟩
  have hfs (P' : PrimeSpectrum S) :
      π (hU.fromSpec P') = (Spec.map (CommRingCat.ofHom (specSectionScalarMap π U))) P' := by
    rw [specSectionScalarMap_fromSpec π U hU]
    rfl
  have hcomap (P' : PrimeSpectrum S) : π (hU.fromSpec P') = closedPoint O ↔
      P'.asIdeal.comap (algebraMap O S) = maximalIdeal O := by
    rw [hfs]
    constructor
    · intro h
      exact congrArg (fun z : PrimeSpectrum O => z.asIdeal) h
    · intro h
      exact PrimeSpectrum.ext h
  let q := P.asIdeal
  have : q.IsPrime := P.isPrime
  have hqc : q.comap (algebraMap O S) = maximalIdeal O := (hcomap P).mp (hPξ ▸ hξs)
  have hq : (maximalIdeal O).map (algebraMap O S) ≤ q := Ideal.map_le_iff_le_comap.mpr hqc.ge
  have hmin (q' : Ideal S) (hq' : q'.IsPrime) (hle : q' ≤ q)
      (hm : (maximalIdeal O).map (algebraMap O S) ≤ q') : q' = q := by
    have h1 : q'.comap (algebraMap O S) = maximalIdeal O :=
      le_antisymm ((Ideal.comap_mono hle).trans hqc.le) (Ideal.map_le_iff_le_comap.mp hm)
    let P' : PrimeSpectrum S := ⟨q', hq'⟩
    have h2 : ξ ⤳ hU.fromSpec P' := hξ _ ((hcomap P').mpr h1)
    have h3 : hU.fromSpec P' ⤳ ξ :=
      hPξ ▸ ((PrimeSpectrum.le_iff_specializes P' P).mp hle).map hU.fromSpec.continuous
    exact congrArg PrimeSpectrum.asIdeal
      (hU.fromSpec.isOpenEmbedding.injective ((h3.antisymm h2).eq.trans hPξ.symm))
  -- The stalk `B = 𝒪_{Y,ξ}`, the localization of `S` at `q`.
  let B := Y.presheaf.stalk ξ
  let : Algebra S B := (Y.presheaf.germ U ξ hξU).hom.toAlgebra
  have : IsLocalization.AtPrime B q := hU.isLocalization_stalk ⟨ξ, hξU⟩
  let : Algebra O B := ((algebraMap S B).comp (algebraMap O S)).toAlgebra
  have : IsScalarTower O S B := IsScalarTower.of_algebraMap_eq' rfl
  have hlocB : IsLocalHom (algebraMap O B) := by
    refine ((IsLocalRing.local_hom_TFAE _).out 1 5).mpr ?_
    change Ideal.comap ((algebraMap S B).comp (algebraMap O S)) _ = _
    rw [← Ideal.comap_comap]
    have := IsLocalization.AtPrime.under_maximalIdeal B q
    rw [Ideal.under_def] at this
    rw [this, hqc]
  -- The map `ρ : B → F` induced by `g`.
  have hgy := base_closedPoint_eq_genericPoint g
  have hy : g (closedPoint F) ⤳ ξ := hgy ▸ (genericPoint_spec Y).specializes (Set.mem_univ ξ)
  let ψ := Scheme.stalkClosedPointTo g
  have hψ : Function.Bijective ψ := bijective_of_mono _ hgy ψ (by
    rw [Scheme.Spec_stalkClosedPointTo_fromSpecStalk]
    infer_instance)
  let ρ := Y.presheaf.stalkSpecializes hy ≫ ψ
  have hρ : Spec.map ρ ≫ Y.fromSpecStalk ξ = g := by
    rw [Spec.map_comp, Category.assoc, Scheme.SpecMap_stalkSpecializes_fromSpecStalk,
      Scheme.Spec_stalkClosedPointTo_fromSpecStalk]
  let : Algebra B F := ρ.hom.toAlgebra
  have : IsFractionRing B F := by
    let := (Y.presheaf.stalkSpecializes hy).hom.toAlgebra
    have := isFractionRing_stalkSpecializes hy hgy
    exact IsLocalization.isLocalization_of_algEquiv _
      (AlgEquiv.ofRingEquiv (f := RingEquiv.ofBijective ψ.hom hψ) fun b => rfl)
  have key : Spec.map (CommRingCat.ofHom (specSectionScalarMap π U) ≫
      Y.presheaf.germ U ξ hξU ≫ ρ) =
      Spec.map (CommRingCat.ofHom ((algebraMap K F).comp (algebraMap O K))) := by
    rw [Spec.map_comp, Spec.map_comp, specSectionScalarMap_fromSpec π U hU, ← hg, ← hρ,
      ← hU.fromSpecStalk_eq_fromSpecStalk hξU]
    simp only [IsAffineOpen.fromSpecStalk, Category.assoc]
  have hOF (o : O) : ρ.hom (algebraMap O B o) = algebraMap K F o := by
    have := congrArg (fun f => f.hom o) (Spec.map_injective key)
    exact this
  let : Algebra O F := ((algebraMap K F).comp (algebraMap O K)).toAlgebra
  have : IsScalarTower O K F := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower O B F := IsScalarTower.of_algebraMap_eq fun o => (hOF o).symm
  obtain ⟨hBv, hBf⟩ := GaussValuation.valuationRing_and_isFunctionField (R := O) (S := S)
    (B := B) (K := K) (L := F) q hq hmin htr
  -- The valuation subring `W ≅ B` of `F`.
  let W := valuationSubringOfFractionRing B F
  let eB := valuationSubringOfFractionRingEquiv B F
  have hOW (o : O) : ((eB.toRingHom.comp (algebraMap O B) o : W) : F) = algebraMap K F o :=
    hOF o
  have : IsLocalHom eB.toRingHom := ⟨fun a ha => (isLocalHom_equiv eB).map_nonunit a ha⟩
  have hlocW : IsLocalHom (eB.toRingHom.comp (algebraMap O B)) := inferInstance
  have hW : W.comap (algebraMap K F) = O :=
    (RZ.local_iff (algebraMap K F) (eB.toRingHom.comp (algebraMap O B)) hOW).mp hlocW
  have hint : integralMap hW = eB.toRingHom.comp (algebraMap O B) :=
    RingHom.ext fun o => Subtype.ext (hOW o).symm
  let φ : Spec (.of W) ⟶ Y := Spec.map (CommRingCat.ofHom eB.toRingHom) ≫ Y.fromSpecStalk ξ
  have hc : (Spec.map (CommRingCat.ofHom eB.toRingHom)).base (closedPoint W) = closedPoint B :=
    IsLocalRing.comap_closedPoint _
  have hφc : φ.base (closedPoint W) = ξ := by
    change (Y.fromSpecStalk ξ).base ((Spec.map (CommRingCat.ofHom eB.toRingHom)).base
      (closedPoint W)) = ξ
    rw [hc, Scheme.fromSpecStalk_closedPoint]
  refine ⟨W, hW, φ, ?_, fun x hx => hφc ▸ hξ x hx, ?_, hint ▸ hlocW, ?_⟩
  · rw [← hρ, ← Category.assoc, ← Spec.map_comp]
    rfl
  · have : IsIso (CommRingCat.ofHom eB.toRingHom) :=
      inferInstanceAs (IsIso eB.toCommRingCatIso.hom)
    have : ∀ z, z = closedPoint B → IsIso ((Y.fromSpecStalk ξ).stalkMap z) := by
      rintro z rfl
      exact isIso_stalkMap_fromSpecStalk Y ξ
    have h₁ := this _ hc
    let w : Spec (.of W) := closedPoint W
    have h := Scheme.Hom.stalkMap_comp (Spec.map (CommRingCat.ofHom eB.toRingHom))
      (Y.fromSpecStalk ξ) w
    change IsIso (Scheme.Hom.stalkMap
      (Spec.map (CommRingCat.ofHom eB.toRingHom) ≫ Y.fromSpecStalk ξ) w)
    have h₂ : IsIso ((Spec.map (CommRingCat.ofHom eB.toRingHom)).stalkMap w) := inferInstance
    rw [h]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ h₁ h₂
  · have : IsLocalHom (integralMap hW) := hint ▸ hlocW
    let := (ResidueField.map (integralMap hW)).toAlgebra
    refine isFunctionField_of_algEquiv
      (AlgEquiv.ofRingEquiv (f := ResidueField.mapEquiv eB) fun r => ?_) hBf
    obtain ⟨o, rfl⟩ := IsLocalRing.residue_surjective r
    change ResidueField.mapEquiv eB (algebraMap _ _ (residue O o)) =
      ResidueField.map (integralMap hW) (residue O o)
    rw [ResidueField.algebraMap_residue, ResidueField.map_residue, hint]
    rfl

end Main

end SectionConjecture.SpecialFibreStalk
