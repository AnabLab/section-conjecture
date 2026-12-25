import SectionConjecture.Standard.ProjectiveSpecialFibre
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Noetherian.QuasiProjectiveChowCover
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Projective.ParameterLoci
import OAI.AlgebraicGeometry.FunctionFieldBSD.Resolution.Image
import OAI.ArithmeticGeometry.Models.SpreadingOut.ProperCoproducts

/-!
# Properness over a henselian discrete valuation ring from the special fibre

`SpecialFibre.isProper_of_section`: a separated scheme of finite type over a henselian discrete
valuation ring with a section and a connected generic fibre is proper if its special fibre is.
This is the case needed here of EGA III, Corollaire 5.5.2, together with the argument of
T. Dupuy, J. Rabinoff, arXiv:1705.03034, §1. The proof reduces to quasi-projective schemes by
Chow's lemma (openai/math), and there uses that the closed fibre of an integral projective scheme
is connected (`ProjectiveSpecialFibre.lean`).
-/

noncomputable section

namespace SectionConjecture.Standard.SpecialFibre

open CategoryTheory hiding ProjectivePresentation IsPreconnected
open AlgebraicGeometry Limits
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
open Projective.ProjectivePresentations
open OAI.ArithmeticGeometry.Models.SpreadingOut

variable {R : Type} [CommRing R]

/-- A nonempty closed subset of the spectrum of a local ring contains the closed point. -/
theorem closedPoint_mem_of_isClosed [IsLocalRing R] {C : Set (PrimeSpectrum R)} (hC : IsClosed C)
    (hne : C.Nonempty) : IsLocalRing.closedPoint R ∈ C := by
  obtain ⟨x, hx⟩ := hne
  exact (IsLocalRing.specializes_closedPoint x).mem_closed hC hx

/-- The points of the fibre over the residue field are those over the closed point. -/
theorem range_fst_residue [IsLocalRing R] {Y : Scheme.{0}} (g : Y ⟶ Spec (.of R)) :
    Set.range (pullback.fst g (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))) =
      g ⁻¹' {IsLocalRing.closedPoint R} := by
  rw [Scheme.Pullback.range_fst]
  refine congrArg (g ⁻¹' ·) ?_
  change Set.range (PrimeSpectrum.comap (IsLocalRing.residue R)) = _
  rw [range_comap_of_surjective _ _ IsLocalRing.residue_surjective,
    IsLocalRing.ker_residue]
  exact zeroLocus_maximalIdeal

variable [IsDomain R] [IsDiscreteValuationRing R] [HenselianLocalRing R]

/-- Let `Y` be an integral scheme, immersed in a projective scheme over a henselian discrete
valuation ring, whose special fibre is proper and nonempty. Then `Y` is proper: the special fibre
of `Y` is open and closed in the special fibre of the closure `Z` of `Y`, which is connected, so
that `Z ∖ Y` is a closed subset of a proper scheme without points over the closed point. -/
theorem isProper_of_isImmersion {Y : Scheme.{0}} [IsIntegral Y] {A : Over (Spec (.of R))}
    (P : ProjectivePresentation A) (j : Y ⟶ A.left) [IsImmersion j] [QuasiCompact j]
    (g : Y ⟶ Spec (.of R)) (hg : j ≫ A.hom = g)
    (hs : IsProper (pullback.snd g (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))))
    (y₀ : Y) (hy₀ : g y₀ = IsLocalRing.closedPoint R) : IsProper g := by
  have : IsProper A.hom := P.proper
  have : IsIntegral j.image :=
    OAI.AlgebraicGeometry.FunctionFieldBSD.Resolution.integral_image j
  let p : j.image ⟶ Spec (.of R) := j.imageι ≫ A.hom
  let i := j.toImage
  have hip : i ≫ p = g := by rw [← hg]; exact j.toImage_imageι_assoc _
  let r := Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))
  let c : PrimeSpectrum R := IsLocalRing.closedPoint R
  have hclosed : IsClosed (i '' (g ⁻¹' {c})) := by
    have : IsClosedImmersion r :=
      IsClosedImmersion.spec_of_surjective _ IsLocalRing.residue_surjective
    have : IsProper ((pullback.fst g r ≫ i) ≫ p) := by
      rw [Category.assoc, hip, pullback.condition]; infer_instance
    have : IsProper (pullback.fst g r ≫ i) := IsProper.of_comp _ p
    have h := (pullback.fst g r ≫ i).isClosedMap.isClosed_range
    rwa [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, range_fst_residue] at h
  have hopen : IsOpen (Set.range i) := by
    obtain ⟨O, C, hO, hC, h⟩ := (inferInstance : IsImmersion i).isLocallyClosed_range
    have h1 : C = Set.univ := by
      refine Set.eq_univ_of_univ_subset ?_
      rw [← i.denseRange.closure_range, h]
      exact closure_minimal Set.inter_subset_right hC
    rw [h, h1, Set.inter_univ]; exact hO
  let k : Over.mk p ⟶ A := Over.homMk j.imageι rfl
  have : IsClosedImmersion k.left := inferInstanceAs (IsClosedImmersion j.imageι)
  let P' : ProjectivePresentation (Over.mk p) := P.ofClosedImmersion k
  have hconn : IsPreconnected (p ⁻¹' {c}) := isPreconnected_preimage_closedPoint p P'
  have hfib : p ⁻¹' {c} ⊆ Set.range i := by
    intro z hz
    by_contra hzi
    have hpi (y : Y) : p (i y) = g y := by rw [← hip]; rfl
    obtain ⟨w, hw, ⟨y, rfl⟩, hw2⟩ := hconn (Set.range i) (i '' (g ⁻¹' {c}))ᶜ hopen
      hclosed.isOpen_compl (fun w hw => by
        by_cases h : w ∈ Set.range i
        · exact .inl h
        · exact .inr fun h' => h (Set.image_subset_range _ _ h'))
      ⟨i y₀, (hpi y₀).trans hy₀, y₀, rfl⟩ ⟨z, hz, fun h' => hzi (Set.image_subset_range _ _ h')⟩
    exact hw2 ⟨y, (hpi y).symm.trans hw, rfl⟩
  have hsurj : Set.range i = Set.univ := by
    by_contra h
    have h1 : ((Set.range i)ᶜ).Nonempty := Set.nonempty_compl.mpr h
    obtain ⟨z, hz, hz'⟩ := closedPoint_mem_of_isClosed
      (p.isClosedMap _ hopen.isClosed_compl) (h1.image p)
    exact hz (hfib hz')
  have : IsClosedImmersion j := by
    refine IsClosedImmersion.of_isPreimmersion j ?_
    have h : Set.range j = Set.range j.imageι := by
      conv_lhs => rw [← j.toImage_imageι]
      rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp]
      exact (congrArg _ hsurj).trans Set.image_univ
    rw [h]
    exact j.imageι.isClosedEmbedding.isClosed_range
  rw [← hg]
  infer_instance

/-- **Properness from the special fibre.** Let `X` be a separated scheme of finite type over a
henselian discrete valuation ring with a section, a connected generic fibre and a proper special
fibre. Then `X` is proper.

By Chow's lemma `X` is the union of the images of finitely many integral schemes `Y i`, proper
over `X` and quasi-projective over the base. Each `Y i` is proper or has an empty special fibre.
The images of the two kinds are closed and disjoint, because a proper `Y i` has a point over the
closed point in each nonempty closed subset. The section and the connectedness of the generic
fibre show that the images of the first kind are everything. -/
theorem isProper_of_section {X : Scheme.{0}} (f : X ⟶ Spec (.of R)) [IsSeparated f]
    [LocallyOfFiniteType f] [QuasiCompact f] (s : Spec (.of R) ⟶ X) (hsf : s ≫ f = 𝟙 _)
    (hgen : IsPreconnected (f ⁻¹' {(⊥ : PrimeSpectrum R)}))
    (hs : IsProper (pullback.snd f (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))))) :
    IsProper f := by
  let c : PrimeSpectrum R := IsLocalRing.closedPoint R
  let r := Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))
  have : IsNoetherian X := {
    __ := LocallyOfFiniteType.isLocallyNoetherian f
    __ := QuasiCompact.compactSpace_of_compactSpace f }
  let D := Noetherian.QuasiProjectiveChowCover.NoetherianQuasiProjectiveChowCover.build f
  have := D.finite
  have := D.integral
  have := D.proper
  have := D.immersion
  have := D.quasiCompact
  let g (i : D.index) : D.scheme i ⟶ Spec (.of R) := D.projection i ≫ f
  have hgf (i : D.index) (y : D.scheme i) : f (D.projection i y) = g i y := rfl
  have key (i : D.index) (h : ¬ IsProper (g i)) (y : D.scheme i) : g i y ≠ c := by
    intro hy
    refine h (isProper_of_isImmersion (D.projective i) (D.embedding i) (g i) (D.embedding_base i)
      ?_ y hy)
    have h1 := (IsPullback.of_hasPullback (D.projection i) (pullback.fst f r)).paste_vert
      (IsPullback.of_hasPullback f r)
    have h2 : IsProper (pullback.snd (D.projection i) (pullback.fst f r) ≫ pullback.snd f r) :=
      inferInstance
    rw [← h1.isoPullback_hom_snd] at h2
    exact (MorphismProperty.cancel_left_of_respectsIso @IsProper _ _).mp h2
  let Y : Set X := ⋃ i : {i // IsProper (g i)}, Set.range (D.projection i.1)
  let W : Set X := ⋃ i : {i // ¬ IsProper (g i)}, Set.range (D.projection i.1)
  have hY : IsClosed Y := isClosed_iUnion_of_finite fun i =>
    (D.projection i.1).isClosedMap.isClosed_range
  have hW : IsClosed W := isClosed_iUnion_of_finite fun i =>
    (D.projection i.1).isClosedMap.isClosed_range
  have hcover (x : X) : x ∈ Y ∨ x ∈ W := by
    obtain ⟨i, y, rfl⟩ := D.covers x
    by_cases h : IsProper (g i)
    · exact .inl (Set.mem_iUnion.mpr ⟨⟨i, h⟩, y, rfl⟩)
    · exact .inr (Set.mem_iUnion.mpr ⟨⟨i, h⟩, y, rfl⟩)
  have hWc (x : X) (hx : x ∈ W) : f x ≠ c := by
    obtain ⟨⟨i, h⟩, y, rfl⟩ := Set.mem_iUnion.mp hx
    exact key i h y
  have hdisj (x : X) (hxY : x ∈ Y) (hxW : x ∈ W) : False := by
    obtain ⟨⟨i, h⟩, y, rfl⟩ := Set.mem_iUnion.mp hxY
    obtain ⟨z, hz, hz'⟩ := closedPoint_mem_of_isClosed
      ((g i).isClosedMap _ (hW.preimage (D.projection i).continuous)) ⟨_, y, hxW, rfl⟩
    exact hWc _ hz hz'
  have hWY : W = Yᶜ := by
    ext x
    exact ⟨fun h h' => hdisj x h' h, fun h => (hcover x).resolve_left h⟩
  have hYo : IsOpen Y := by rw [← isClosed_compl_iff, ← hWY]; exact hW
  have hfs (x : PrimeSpectrum R) : f (s x) = x :=
    congrArg (fun q : Spec (.of R) ⟶ Spec (.of R) => q x) hsf
  have hsc : s c ∈ Y := (hcover _).resolve_right fun h => hWc _ h (hfs c)
  have hsη : s (⊥ : PrimeSpectrum R) ∈ Y := by
    have h1 : (⊥ : PrimeSpectrum R) ⤳ c := IsLocalRing.specializes_closedPoint _
    exact (h1.map s.continuous).mem_open hYo hsc
  have hall (x : X) : x ∈ Y := by
    rcases eq_closedPoint_or_eq_bot (f x) with h | h
    · exact (hcover x).resolve_right fun h' => hWc x h' h
    · exact hgen.subset_isClopen ⟨hY, hYo⟩ ⟨_, hfs _, hsη⟩ h
  have hprop (i : D.index) : IsProper (g i) := by
    by_contra h
    obtain ⟨y⟩ : Nonempty (D.scheme i) := inferInstance
    exact hdisj _ (hall _) (Set.mem_iUnion.mpr ⟨⟨i, h⟩, y, rfl⟩)
  have h1 : IsProper (Sigma.desc g) :=
    ProperCoproducts.Construction.proper_finite_sigma_desc R g hprop
  have h2 : Sigma.desc D.projection ≫ f = Sigma.desc g := by
    apply Sigma.hom_ext
    intro i
    simp [g]
  have : UniversallyClosed (Sigma.desc D.projection ≫ f) := by rw [h2]; infer_instance
  have := D.sigmaProjection_surjective
  have : UniversallyClosed f := .of_comp_surjective (Sigma.desc D.projection) f
  exact { }

end SectionConjecture.Standard.SpecialFibre
