import SectionConjecture.PartI.LocalGoodModelsExistence
import SectionConjecture.PartI.SplitNear.DiskReduction
import SectionConjecture.PartI.GoodModelsSpecialFibre
import SectionConjecture.PartI.SplitSpecialFibre
import SectionConjecture.Standard.AbelJacobiSystem
import SectionConjecture.Standard.FiniteFieldOfDefinition
import Mathlib.RingTheory.Localization.Finiteness
import OAI.NumberTheory.Transcendence.Modularity.CNL.Regular

/-! # Extending a disk through the Abel map

For §4, `splitlocal.tex` lines 240–277, the regular local extension theorem
applies after embedding the given model into its good Jacobian. The disk
then factors through the curve since the embedding is closed.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace SectionConjecture.SplitLocal

open LocalCover CpExt

/-- A lift through a closed immersion over a dominant map to a reduced scheme extends
across that scheme. -/
theorem exists_extension_of_isClosedImmersion {X Y S T : Scheme.{0}} [IsReduced S]
    (f : X ⟶ Y) [IsClosedImmersion f] (j : T ⟶ S) [IsDominant j]
    (x : T ⟶ X) (y : S ⟶ Y) (h : j ≫ y = x ≫ f) :
    ∃ z : S ⟶ X, j ≫ z = x := by
  let t : T ⟶ pullback f y := pullback.lift x j h.symm
  have ht : t ≫ pullback.snd f y = j := pullback.lift_snd _ _ _
  have : IsDominant (t ≫ pullback.snd f y) := ht.symm ▸ inferInstance
  have : IsDominant (pullback.snd f y) := IsDominant.of_comp t _
  have : Surjective (pullback.snd f y) :=
    surjective_of_isDominant_of_isClosed_range _ (pullback.snd f y).isClosedEmbedding.isClosed_range
  have : IsIso (pullback.snd f y) := isIso_of_isClosedImmersion_of_surjective _
  refine ⟨inv (pullback.snd f y) ≫ pullback.fst f y, ?_⟩
  rw [← ht, Category.assoc, IsIso.hom_inv_id_assoc]
  exact pullback.lift_fst _ _ _

/-- An algebra generated over the fraction field by an embedded power series ring
is the localization at nonzero constants, so embeds into the fraction field of
the power series ring. -/
theorem exists_fraction_embedding {O E D : Type} [CommRing O] [IsDomain O] [Field E]
    [Algebra O E] [IsFractionRing O E] [CommRing D] [Algebra E D]
    (i : PowerSeries O →+* D) (hi : Function.Injective i)
    (hiC : ∀ a : O, i (PowerSeries.C a) = algebraMap E D (algebraMap O E a))
    (hgen : Algebra.adjoin E (Set.range i) = ⊤) :
    ∃ g : D →+* FractionRing (PowerSeries O), Function.Injective g ∧
      g.comp i = algebraMap _ _ := by
  let : Algebra O D := Algebra.compHom D (algebraMap O E)
  have : IsScalarTower O E D := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let j : PowerSeries O →ₐ[O] D := { i with commutes' := hiC }
  let M := (nonZeroDivisors O).map (PowerSeries.C (R := O))
  let : Algebra (PowerSeries O) D := i.toAlgebra
  have : IsLocalization M D := {
    map_units := by
      rintro ⟨_, a, ha, rfl⟩
      change IsUnit (i (PowerSeries.C a))
      rw [hiC]
      exact (IsLocalization.map_units E (⟨a, ha⟩ : nonZeroDivisors O)).map (algebraMap E D)
    surj x := by
      obtain ⟨a, ha⟩ := multiple_mem_adjoin_of_mem_localization_adjoin
        (nonZeroDivisors O) E (Set.range i) x (by rw [hgen]; trivial)
      have h : Algebra.adjoin O (Set.range i) ≤ j.range := Algebra.adjoin_le fun _ h ↦ h
      obtain ⟨s, hs⟩ := h ha
      refine ⟨⟨s, PowerSeries.C (a : O), a, a.property, rfl⟩, ?_⟩
      change x * i (PowerSeries.C (a : O)) = j.toRingHom s
      rw [hs, Submonoid.smul_def, Algebra.smul_def, hiC, mul_comm,
        IsScalarTower.algebraMap_apply O E D]
    exists_of_eq h := ⟨1, by simp [hi h]⟩ }
  let f := algebraMap (PowerSeries O) (FractionRing (PowerSeries O))
  have hu : ∀ m : M, IsUnit (f m) := by
    rintro ⟨_, a, ha, rfl⟩
    exact IsLocalization.map_units _ (⟨PowerSeries.C a,
      mem_nonZeroDivisors_of_ne_zero (fun e ↦ mem_nonZeroDivisors_iff_ne_zero.mp ha
        (PowerSeries.C_injective (e.trans (map_zero _).symm)))⟩ : nonZeroDivisors (PowerSeries O))
  refine ⟨IsLocalization.lift hu, (IsLocalization.lift_injective_iff hu).mpr ?_,
    IsLocalization.lift_comp hu⟩
  intro x y
  exact hi.eq_iff.trans (IsFractionRing.injective _ _).eq_iff.symm

variable {k : Type} [Field k] {Y : SmoothProjCurve k}

/-- Extension of a disk on the generic fibre of a curve embedded in an abelian scheme. -/
theorem exists_extension_of_abel {O : ValuationSubring k}
    (𝒥 : Y.AbelJacobiSystem) (z : Y.Point k) (𝒢 : GoodModels 𝒥 z O)
    [IsClosedImmersion 𝒢.abel.left]
    {R D : Type} [CommRing R] [IsRegularLocalRing R] [CommRing D] [Algebra k D]
    (j : O →+* R) (i : R →+* D) (hi : Function.Injective i)
    (hij : i.comp j = (algebraMap k D).comp (algebraMap O k))
    (g : D →+* FractionRing R) (hg : Function.Injective g)
    (hgi : g.comp i = algebraMap R (FractionRing R))
    (y : SAV.spec k D ⟶ Y.toOver) :
    ∃ δ : Spec (.of R) ⟶ 𝒢.curve.sch.left,
      Spec.map (CommRingCat.ofHom i) ≫ δ = y.left ≫ 𝒢.curve.generic.inv.left ≫ pullback.fst _ _ := by
  let r := Spec.map (CommRingCat.ofHom (algebraMap O k))
  let x : Spec (.of D) ⟶ 𝒢.curve.sch.left :=
    y.left ≫ 𝒢.curve.generic.inv.left ≫ pullback.fst 𝒢.curve.sch.hom r
  have hx : (x ≫ 𝒢.abel.left) ≫ 𝒢.jac.sch.hom = Spec.map (CommRingCat.ofHom (i.comp j)) := by
    rw [Category.assoc, Over.w, hij, CommRingCat.ofHom_comp, Spec.map_comp]
    unfold x
    rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc 𝒢.curve.generic.inv.left]
    change y.left ≫ (𝒢.curve.generic.inv.left ≫ ((genericFibre O).obj 𝒢.curve.sch).hom) ≫ r = _
    rw [Over.w, ← Category.assoc, Over.w]
    rfl
  obtain ⟨u, hu⟩ := exists_extension_of_goodModel 𝒢.jac j i g hg hgi _ hx
  have : IsDominant (Spec.map (CommRingCat.ofHom i)) := by
    refine ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical i).mpr ?_⟩
    rw [(RingHom.injective_iff_ker_eq_bot _).mp hi]
    exact bot_le
  exact exists_extension_of_isClosedImmersion 𝒢.abel.left _ x u hu

variable (p : ℕ) [Fact p.Prime] [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
  [Algebra k ℂ_[p]] [IsScalarTower ℚ_[p] k ℂ_[p]]

/-- For a good model of a positive-genus curve over a p-adic field, the
disk extends by using the closed Abel embedding (draft §4, lines 271–277). -/
theorem exists_extension_of_positive_genus (𝒥 : Y.AbelJacobiSystem) (z : Y.Point k)
    (hg : 0 < 𝒥.J.dim) (𝒴 : Y.GoodModel (placeSubring p (algebraMap k ℂ_[p])))
    (E : IntermediateField k ℂ_[p]) (hE : FiniteDimensional k E)
    {D : Type} [CommRing D] [Algebra E D] [Algebra k D] [IsScalarTower k E D]
    (i : PowerSeries (intSubring p E) →+* D) (hi : Function.Injective i)
    (hiC : ∀ a, i (PowerSeries.C a) = algebraMap E D a)
    (g : D →+* FractionRing (PowerSeries (intSubring p E))) (hgi : Function.Injective g)
    (he : g.comp i = algebraMap _ _) (y : SAV.spec k D ⟶ Y.toOver) :
    ∃ δ : Spec (.of (PowerSeries (intSubring p E))) ⟶ 𝒴.sch.left,
      Spec.map (CommRingCat.ofHom i) ≫ δ = y.left ≫ 𝒴.generic.inv.left ≫ pullback.fst _ _ := by
  have := isDiscreteValuationRing_placeSubring_algebraMap p k
  have := isDiscreteValuationRing_intSubring_of_finiteDimensional p E
  have := OAI.NumberTheory.Transcendence.Modularity.CNL.PowerSeriesAux.regular (intSubring p E)
  have := Standard.perfectField_residueField_placeSubring p (algebraMap k ℂ_[p])
  obtain ⟨𝒢, rfl⟩ := exists_goodModels_for 𝒥 z 𝒴
  have := GoodModels.isClosedImmersion_abel_of_pos 𝒥 z hg 𝒢
  let O := placeSubring p (algebraMap k ℂ_[p])
  let j : O →+* PowerSeries (intSubring p E) :=
    PowerSeries.C.comp (((algebraMap k E).comp O.subtype).codRestrict
      (intSubring p E).toSubring fun a ↦ a.property)
  refine exists_extension_of_abel 𝒥 z 𝒢 j i hi ?_ g hgi he y
  apply RingHom.ext
  intro a
  change i (PowerSeries.C (⟨algebraMap k E a, a.property⟩ : intSubring p E)) = algebraMap k D a
  rw [hiC, IsScalarTower.algebraMap_apply k E D]

end SectionConjecture.SplitLocal
