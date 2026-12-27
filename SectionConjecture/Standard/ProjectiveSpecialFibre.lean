import OAI.AlgebraicGeometry.FormalGeometry.Completion.Projective.Functions
import OAI.NumberTheory.Transcendence.Deep.Et.Integral
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# The special fibre of an integral projective scheme over a henselian local ring is connected

Let `X` be an integral projective scheme over a henselian discrete valuation ring `R`. Then its
closed fibre is connected (`SpecialFibre.isPreconnected_preimage_closedPoint`). If `X` lies over
the closed point, this is clear. Otherwise `X` is flat over `R`. Then the indicator function of an
open and closed part of the closed fibre extends to all thickenings, so by the theorem on formal
functions in degree zero it lifts to a function on `X`. But `Γ(X, 𝒪)` is a domain that is integral
over `R`, hence local, so that the only idempotents in its image are `0` and `1`.

openai/math has the theorem on formal functions for the Čech complex of a flat projective scheme
(`projectiveLiteralCech_formalZeroCycleComparisonSurjective`). Its corollary on connected fibres,
`projective_infinitesimal_connected`, assumes in addition that `Γ(X, 𝒪) = R`.
-/

noncomputable section

namespace SectionConjecture.Standard.SpecialFibre

open CategoryTheory hiding ProjectivePresentation IsPreconnected
open AlgebraicGeometry Limits Opposite
open OAI.AlgebraicGeometry.FormalGeometry.Completion
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Projective.ProjectivePresentations
open Infinitesimal.Neighborhoods.Construction Infinitesimal.ClopenSections.Construction
open Infinitesimal.CompatibleCycles.Construction
open OAI.AlgebraicGeometry.FormalGeometry.Completion.Finite.FiniteModelCompletion.Construction
open OAI.AlgebraicGeometry.Quotients.FiniteDescent.ProjectiveCechAt.Construction

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

variable {R : Type u} [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))

section Cech

variable (I : Ideal R) [X.IsSeparated] {ι : Type u} [LinearOrder ι] [Finite ι] (U : ι → X.Opens)
  (hU : ∀ i, IsAffineOpen (U i)) (hcover : iSup U = ⊤)

/-- The Čech cocycle of the restriction of a global function to a thickening of the closed fibre
is the reduction of the Čech cocycle of the function. -/
theorem zeroCycles_appTop (n : ℕ) (s : Γ(X, ⊤)) :
    (Infinitesimal.CechZeroCycles.Construction.infinitesimalSectionsZeroCyclesEquiv I f U hU
      hcover n ((pullback.fst f (infinitesimalBaseToSpec I n)).appTop s)).val =
        Submodule.Quotient.mk
          (RelativeCechZeroCycles.Construction.relativeStructureGlobalSectionsEquiv
            f U hcover s).val := by
  apply Infinitesimal.ZeroCycleTransitions.Construction.relativeCechReducedCoordinates_ext
    (I ^ (n + 1)) f U 0
  intro a
  let V := ∏ᶜ fun k : Fin 1 => U (a.val k)
  have hV : IsAffineOpen V :=
    OAI.AlgebraicGeometry.SheafCohomology.Cech.Cochains.IsAffineOpen.cechIntersection U hU 0 a.val
  apply (Infinitesimal.ChartModules.Construction.affineInfinitesimalSectionsModuleEquiv
    I f n V hV).injective
  have hc := Infinitesimal.ChartZeroCycles.Construction.infinitesimalSectionsZeroCyclesEquiv_chart
    I f U hU hcover n ((pullback.fst f (infinitesimalBaseToSpec I n)).appTop s) a
  refine hc.trans ?_
  have h1 := (RelativeCechTerms.Construction.relativeStructureCechTermIso_coordinate f U 0
    (RelativeCechZeroCycles.Construction.relativeStructureGlobalSectionsEquiv f U hcover s).val
      a).trans (RelativeCechZeroCycles.Construction.relativeStructureGlobalSectionsEquiv_coordinate
        f U hcover s a)
  have h2 : Infinitesimal.SectionCoordinates.Construction.relativeCechProjection f U 0 a
      (RelativeCechZeroCycles.Construction.relativeStructureGlobalSectionsEquiv f U hcover s).val =
        X.presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op s := h1
  rw [LinearMap.reduceModIdeal_apply, h2,
    Infinitesimal.ChartModules.Construction.affineInfinitesimalSectionsModuleEquiv_mk,
    RelativeStructureSections.Construction.relativeStructureSectionsPullback_apply]
  exact (ConcreteCategory.congr_hom ((pullback.fst f (infinitesimalBaseToSpec I n)).naturality
    (homOfLE (show V ≤ ⊤ from le_top)).op) s).symm

include hU hcover in
/-- If the Čech complex satisfies the theorem on formal functions in degree zero, then each
compatible system of functions on the thickenings has a level-zero term that lifts. -/
theorem exists_appTop_eq_of_cech
    (h : FormalZeroCycleComparisonSurjective I
      (RelativeCechZeroCycles.Construction.relativeStructureCechComplex f U))
    (t : infinitesimalGlobalSections I f) (n : ℕ) :
    ∃ s : Γ(X, ⊤), (pullback.fst f (infinitesimalBaseToSpec I n)).appTop s = t.val n := by
  obtain ⟨z, hz⟩ := h (infinitesimalGlobalSectionsCompatibleCyclesEquiv I f U hU hcover t)
  obtain ⟨k, hk⟩ := Submodule.Quotient.mk_surjective _ (z.val (n + 1))
  obtain ⟨s, rfl⟩ := (RelativeCechZeroCycles.Construction.relativeStructureGlobalSectionsEquiv
    f U hcover).surjective k
  refine ⟨s, (Infinitesimal.CechZeroCycles.Construction.infinitesimalSectionsZeroCyclesEquiv
    I f U hU hcover n).injective (Subtype.ext ?_)⟩
  rw [zeroCycles_appTop]
  have h1 := congrArg (fun w => w.val (n + 1)) hz
  refine Eq.trans ?_ h1
  change _ = LinearMap.reduceModIdeal (I ^ (n + 1)) _ (z.val (n + 1))
  rw [← hk]
  rfl

end Cech

/-- The functions on an integral scheme that is proper over a henselian local ring form a local
ring: they form a domain that is integral over the base. -/
theorem isLocalRing_sections [HenselianLocalRing R] [IsIntegral X] [IsProper f] :
    IsLocalRing Γ(X, ⊤) := by
  have h1 : (f.appTop.hom.comp (Scheme.ΓSpecIso (.of R)).inv.hom).IsIntegral :=
    RingHom.IsIntegral.trans _ _
      (RingHom.isIntegral_of_surjective _
        (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of R)).inv).2)
      (isIntegral_appTop_of_universallyClosed f)
  let := (f.appTop.hom.comp (Scheme.ΓSpecIso (.of R)).inv.hom).toAlgebra
  have : Algebra.IsIntegral R Γ(X, ⊤) := ⟨h1⟩
  exact OAI.NumberTheory.Transcendence.Hensel.local_of_domain R

/-- The closed point is the only point of the closed subset cut out by the maximal ideal. -/
theorem zeroLocus_maximalIdeal [IsLocalRing R] :
    PrimeSpectrum.zeroLocus (IsLocalRing.maximalIdeal R : Set R) = {IsLocalRing.closedPoint R} := by
  have h : IsClosed {IsLocalRing.closedPoint R} :=
    (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mpr
      (inferInstanceAs (IsLocalRing.maximalIdeal R).IsMaximal)
  rw [← h.closure_eq, PrimeSpectrum.closure_singleton]
  rfl

/-- The points of the closed fibre are those of the level-zero thickening. -/
theorem range_fst_zero [IsLocalRing R] :
    Set.range (pullback.fst f (infinitesimalBaseToSpec (IsLocalRing.maximalIdeal R) 0)) =
      f ⁻¹' {IsLocalRing.closedPoint R} := by
  rw [Scheme.Pullback.range_fst]
  refine congrArg (f ⁻¹' ·) ?_
  change Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R ^ (0 + 1))))
    = _
  rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective, Ideal.mk_ker,
    zero_add, pow_one]
  exact zeroLocus_maximalIdeal

/-- **The closed fibre of an integral flat projective scheme over a Noetherian henselian local
ring is connected.** The indicator of an open and closed part of it lifts to a function by the
theorem on formal functions, and the functions form a local ring. -/
theorem isPreconnected_preimage_closedPoint_of_flat [IsNoetherianRing R] [HenselianLocalRing R]
    [IsIntegral X] [Flat f] (P : ProjectivePresentation (Over.mk f)) :
    IsPreconnected (f ⁻¹' {IsLocalRing.closedPoint R}) := by
  have : IsProper f := P.proper
  have : X.IsSeparated := ⟨by rw [← terminal.comp_from f]; infer_instance⟩
  have := isLocalRing_sections f
  let I := IsLocalRing.maximalIdeal R
  suffices h : PreconnectedSpace (infinitesimalNeighborhood I f 0) by
    rw [← range_fst_zero]
    have : PreconnectedSpace (pullback f (infinitesimalBaseToSpec I 0) : Scheme.{u}) := h
    exact isPreconnected_range (pullback.fst f (infinitesimalBaseToSpec I 0)).continuous
  rw [preconnectedSpace_iff_clopen]
  intro V hV
  let U : (infinitesimalNeighborhood I f 0).Opens := ⟨V, hV.isOpen⟩
  have hU : IsClosed (U : Set (infinitesimalNeighborhood I f 0)) := hV.isClosed
  obtain ⟨s, hs⟩ := exists_appTop_eq_of_cech f I
    (ProjectiveCechComplex.cover (Over.mk f) P)
    (ProjectiveCechComplex.affine (Over.mk f) P)
    (ProjectiveCechComplex.covers (Over.mk f) P)
    (Projective.LiteralCycles.Construction.projectiveLiteralCech_formalZeroCycleComparisonSurjective
      f P I) (infinitesimalClopenIndicator I f U hU) 0
  have hs' : (pullback.fst f (infinitesimalBaseToSpec I 0)).appTop.hom s =
    ClopenIdempotents.Construction.clopenIndicator U hU := hs
  have h := IdempotentObstruction.Construction.localRing_image_idempotent_trivial
    (pullback.fst f (infinitesimalBaseToSpec I 0)).appTop.hom s
    (hs' ▸ ClopenIdempotents.Construction.clopenIndicator_isIdempotent U hU)
  rw [hs', ClopenIdempotents.Construction.clopenIndicator_eq_zero_iff,
    ClopenIdempotents.Construction.clopenIndicator_eq_one_iff] at h
  exact h.imp (fun h => congrArg TopologicalSpace.Opens.carrier h)
    (fun h => congrArg TopologicalSpace.Opens.carrier h)

variable [IsDomain R] [IsDiscreteValuationRing R]

omit [IsDomain R] [IsDiscreteValuationRing R] in
/-- An integral affine scheme that dominates the spectrum of a Dedekind domain is flat over it. -/
theorem flat_of_isDominant_affine [IsDedekindDomain R] {A : CommRingCat.{u}}
    (q : Spec A ⟶ Spec (.of R)) [IsDominant q] [IsIntegral (Spec A)] : Flat q := by
  have : IsDomain A := (affine_isIntegral_iff _).mp inferInstance
  obtain ⟨φ, rfl⟩ := Spec.map_surjective q
  let ψ : R →+* A := φ.hom
  have h : DenseRange (PrimeSpectrum.comap ψ) := (Spec.map φ).denseRange
  rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical, nilradical_eq_zero, Ideal.zero_eq_bot,
    le_bot_iff, ← RingHom.injective_iff_ker_eq_bot] at h
  let := ψ.toAlgebra
  have : Module.IsTorsionFree R A := Module.isTorsionFree_iff_algebraMap_injective.mpr h
  exact Flat.SpecMap_iff.mpr (inferInstanceAs (Module.Flat R A))

omit [IsDomain R] [IsDiscreteValuationRing R] in
/-- An integral scheme that dominates the spectrum of a Dedekind domain is flat over it. -/
theorem flat_of_isDominant [IsDedekindDomain R] [IsIntegral X] [IsDominant f] : Flat f := by
  have : IsZariskiLocalAtSource (@Flat.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @Flat) (Q := RingHom.Flat)
  refine (IsZariskiLocalAtSource.iff_of_openCover (P := @Flat) X.affineCover).mpr fun i => ?_
  rcases isEmpty_or_nonempty (X.affineCover.X i) with h | h
  · exact Flat.of_stalkMap _ fun x => isEmptyElim x
  let g := X.affineCover.f i
  have : IsDominant g := ⟨g.opensRange.isOpen.dense (Set.range_nonempty _)⟩
  have := isIntegral_of_isOpenImmersion g
  have hd : IsDominant (g ≫ f) := inferInstance
  exact @flat_of_isDominant_affine R _ _ _ (g ≫ f) hd this

/-- The spectrum of a discrete valuation ring has just the closed and the generic point. -/
theorem eq_closedPoint_or_eq_bot (x : PrimeSpectrum R) : x = IsLocalRing.closedPoint R ∨ x = ⊥ := by
  by_cases h : x.asIdeal = ⊥
  · exact .inr (PrimeSpectrum.ext h)
  · exact .inl (PrimeSpectrum.ext (IsLocalRing.eq_maximalIdeal (x.isPrime.isMaximal h)))

/-- The closed fibre of an integral projective scheme over a henselian discrete valuation ring is
connected (it may be empty or everything). -/
theorem isPreconnected_preimage_closedPoint [HenselianLocalRing R] [IsIntegral X]
    (P : ProjectivePresentation (Over.mk f)) :
    IsPreconnected (f ⁻¹' {IsLocalRing.closedPoint R}) := by
  by_cases h : ∃ x, f x = (⊥ : PrimeSpectrum R)
  · obtain ⟨x, hx⟩ := h
    have : IsDominant f := ⟨by
      refine dense_iff_closure_eq.mpr (Set.eq_univ_of_forall fun y => ?_)
      have h1 : (⊥ : PrimeSpectrum R) ⤳ y := (PrimeSpectrum.le_iff_specializes _ _).mp bot_le
      exact h1.mem_closed isClosed_closure (subset_closure ⟨x, hx⟩)⟩
    have := flat_of_isDominant f
    exact isPreconnected_preimage_closedPoint_of_flat f P
  · push Not at h
    have h1 : f ⁻¹' {IsLocalRing.closedPoint R} = Set.univ :=
      Set.eq_univ_of_forall fun x => (eq_closedPoint_or_eq_bot (f x)).resolve_right (h x)
    rw [h1]
    exact isPreconnected_univ

end SectionConjecture.Standard.SpecialFibre
