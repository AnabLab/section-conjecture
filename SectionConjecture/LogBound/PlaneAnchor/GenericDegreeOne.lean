import OAI.NumberTheory.Transcendence.Geo.Cycle.Count
import OAI.NumberTheory.Transcendence.Geo.PD.Smooth
import OAI.NumberTheory.Transcendence.Geo.Point.Density
import OAI.NumberTheory.Transcendence.Geo.Point.ExtGeom
import OAI.NumberTheory.Transcendence.Geo.Point.Sub
import OAI.NumberTheory.Transcendence.Geo.Scheme.FlatRank
import OAI.NumberTheory.Transcendence.Geo.Scheme.Normalize
import OAI.NumberTheory.Transcendence.Geo.Smooth.Reduced
import OAI.NumberTheory.Transcendence.Geo.Smooth.Shrink

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Projection

open AlgebraicGeometry CategoryTheory

/-- A nonempty open subset of an irreducible scheme is irreducible. -/
private lemma irreducibleSpace_opens {X : Scheme} [IrreducibleSpace X] (U : X.Opens)
    (hU : (U : Set X).Nonempty) : IrreducibleSpace U :=
  Subtype.irreducibleSpace ⟨hU, (IrreducibleSpace.isIrreducible_univ X).isPreirreducible.open_subset
    U.isOpen (Set.subset_univ _)⟩

/-- A point of an open subscheme lying at the generic point of the ambient irreducible scheme is
maximal for the specialization order. -/
private lemma isMax_of_ι_eq_genericPoint {X : Scheme} [IrreducibleSpace X] {U : X.Opens}
    (x : U.toScheme) (hx : U.ι x = genericPoint X) : IsMax x := by
  intro y _
  rw [Scheme.le_iff_specializes]
  have h := genericPoint_specializes (U.ι y)
  rw [← hx] at h
  exact U.ι.isOpenEmbedding.isInducing.specializes_iff.mp h

/-- A surjective morphism of irreducible schemes maps generic point to generic point. -/
private lemma map_genericPoint {X Y : Scheme} [IrreducibleSpace X] [IrreducibleSpace Y]
    (f : X ⟶ Y) (hf : Function.Surjective f) : f (genericPoint X) = genericPoint Y := by
  have h := (genericPoint_spec X).image f.continuous
  rw [Set.image_univ, hf.range_eq, closure_univ] at h
  exact h.eq (genericPoint_spec Y)

/-- The factor of a finite morphism through its scheme-theoretic image is finite. -/
private lemma isFinite_toImage {X Y : Scheme} (f : X ⟶ Y) [IsFinite f] :
    IsFinite f.toImage := by
  have : IsFinite (f.toImage ≫ f.imageι) := by rw [Scheme.Hom.toImage_imageι]; infer_instance
  exact IsFinite.of_comp f.toImage f.imageι

/-- The factor of a finite morphism through its scheme-theoretic image is surjective. -/
private lemma surjective_toImage {X Y : Scheme} (f : X ⟶ Y) [IsFinite f] :
    Surjective f.toImage := by
  have := isFinite_toImage f
  exact Surjective.of_universallyClosed_of_isDominant f.toImage

/-- The scheme-theoretic image of a finite morphism from an irreducible scheme is irreducible. -/
private lemma irreducibleSpace_image {X Y : Scheme} (f : X ⟶ Y) [IsFinite f]
    [IrreducibleSpace X] : IrreducibleSpace f.image :=
  Function.Surjective.irreducibleSpace f.toImage.continuous (surjective_toImage f).surj

/-- In characteristic zero, the factor of a finite map from a smooth irreducible scheme through
its scheme-theoretic image is étale on a dense set: it is étale at the generic point, as one
sees over the smooth locus of the image. -/
private lemma dense_etaleAt_toImage {K : Type} [Field K] [CharZero K]
    {C P : SchFT K} [Smooth C.π] [IrreducibleSpace C.X] (f : C ⟶ P) [IsFinite f.hom] :
    Dense {x | f.hom.toImage.EtaleAt x} := by
  let Y : SchFT K := P.closedSub f.hom.ker
  let g : C ⟶ Y := ⟨f.hom.toImage, by
    change f.hom.toImage ≫ f.hom.imageι ≫ P.π = C.π
    rw [Scheme.Hom.toImage_imageι_assoc, f.over]⟩
  have : IsFinite g.hom := isFinite_toImage f.hom
  have hsurj : Function.Surjective g.hom := (surjective_toImage f.hom).surj
  have : IsReduced C.X := Smooth.isReduced C.π
  have : IsReduced Y.X := IsSchemeTheoreticallyDominant.isReduced f.hom.toImage
  have : IrreducibleSpace Y.X := irreducibleSpace_image f.hom
  have : IsIntegral Y.X := isIntegral_of_irreducibleSpace_of_isReduced _
  let W := Y.π.smoothLocus
  have hW : genericPoint Y.X ∈ W := Y.π.genericPoint_mem_smoothLocus_of_perfectField
  have hgen : g.hom (genericPoint C.X) = genericPoint Y.X := map_genericPoint g.hom hsurj
  have hCW : genericPoint C.X ∈ g.hom ⁻¹ᵁ W := by
    rw [Scheme.Hom.mem_preimage, hgen]
    exact hW
  let g' := g.openSub (g.hom ⁻¹ᵁ W) W le_rfl
  have : Smooth (Y.openSub W).π := by
    rw [← Scheme.Hom.smoothLocus_eq_top_iff]
    change (W.ι ≫ Y.π).smoothLocus = ⊤
    rw [← Scheme.Hom.preimage_smoothLocus_eq]
    exact Scheme.Opens.ι_preimage_self W
  have : IsFinite g'.hom := by
    rw [SFT.Hom.openSub_hom, Scheme.Hom.resLE_eq_morphismRestrict]
    infer_instance
  have h3 : g'.hom ≫ W.ι = (g.hom ⁻¹ᵁ W).ι ≫ g.hom :=
    congrArg SFT.Hom.hom (g.openSub_imm _ W le_rfl)
  let x' : (C.openSub (g.hom ⁻¹ᵁ W)).X := ⟨genericPoint C.X, hCW⟩
  have hx'max : IsMax x' := isMax_of_ι_eq_genericPoint x' rfl
  have hy' : W.ι (g'.hom x') = genericPoint Y.X := by
    rw [← Scheme.Hom.comp_apply, h3, Scheme.Hom.comp_apply]
    exact hgen
  have hy'max : IsMax (g'.hom x') := isMax_of_ι_eq_genericPoint _ hy'
  have hh := Order.height_le_height_apply_of_strictMono _
    g'.hom.strictMono_of_locallyQuasiFinite x'
  have het := (g'.etaleAt_generic hx'max hy'max hh).comp (W.ι.etaleAt _)
  rw [h3] at het
  have hηC : f.hom.toImage.EtaleAt (genericPoint C.X) := het.of_open
  refine dense_iff_closure_eq.mpr (Set.eq_univ_of_forall fun x => ?_)
  exact (genericPoint_specializes x).mem_closed isClosed_closure (subset_closure hηC)

/-- A nonempty open of a smooth irreducible curve contains a point that is not closed. -/
private lemma exists_not_isClosed {K : Type} [Field K] {C : SchFT K} [Smooth C.π]
    [IrreducibleSpace C.X] (hd : ∀ z, C.π.rdim z = 1) (A : C.X.Opens)
    (hA : (A : Set C.X).Nonempty) : ∃ a : A.toScheme, ¬ IsClosed {a} := by
  have hη : genericPoint C.X ∈ A :=
    ((genericPoint_spec C.X).mem_open_set_iff A.isOpen).mpr (by simpa using hA)
  refine ⟨⟨genericPoint C.X, hη⟩, fun hc => ?_⟩
  have h1 : (C.openSub A).π.rdim ⟨genericPoint C.X, hη⟩ = 1 :=
    ((C.openImm A).rdim_π _).trans (hd _)
  have h2 := (((C.openSub A).π.smoothAt _).rdim_eq_of_isMax
    (isMax_of_ι_eq_genericPoint (U := A) ⟨genericPoint C.X, hη⟩ rfl)).trans
    (Scheme.height_of_isClosed hc)
  have h3 : ((1 : ℕ) : ℕ∞) = 0 := by
    rw [← h1]
    exact h2
  simp at h3

/-- If only finitely many pairs of distinct complex points of `C` collide under `f`, then any
map `r` from a nonempty open `A` of `C` that is compatible with `f` has a complex point with a
one-point fibre. The point is chosen over a closed point of `A` outside the finitely many
supports of colliding points. -/
private lemma exists_card_fiber_eq_one {K : Type} [Field K] (σ : K →+* ℂ)
    {C P : SchFT K} [Smooth C.π] [IrreducibleSpace C.X]
    (hd : ∀ z, C.π.rdim z = 1) (f : C ⟶ P)
    (hcoll : Set.Finite {p : C.pt (Sp.pt σ) × C.pt (Sp.pt σ) |
      p.1 ≠ p.2 ∧ f.pt p.1 = f.pt p.2})
    (A : C.X.Opens) (hA : (A : Set C.X).Nonempty) {B : Scheme} (r : A.toScheme ⟶ B)
    (j : B ⟶ P.X) (hrj : r ≫ j = A.ι ≫ f.hom) :
    ∃ y : B.pt ℂ, Nat.card {x // r.pt x = y} = 1 := by
  let T : Set C.X := (fun p : C.pt (Sp.pt σ) × C.pt (Sp.pt σ) => p.1.val.support) ''
    {p | p.1 ≠ p.2 ∧ f.pt p.1 = f.pt p.2}
  have hT : T.Finite := hcoll.image _
  let T' : Set A.toScheme := A.ι ⁻¹' T ∩ closedPoints A.toScheme
  have hT'fin : T'.Finite :=
    (hT.preimage A.ι.isOpenEmbedding.injective.injOn).subset Set.inter_subset_left
  have hT'c : IsClosed T' := by
    rw [← Set.biUnion_of_singleton T']
    exact hT'fin.isClosed_biUnion fun t ht => ht.2
  obtain ⟨a0, ha0⟩ := exists_not_isClosed hd A hA
  have := LocallyOfFiniteType.jacobsonSpace (A.ι ≫ C.π)
  obtain ⟨a, haT, hacl⟩ := nonempty_inter_closedPoints (Z := T'ᶜ) ⟨a0, fun h => ha0 h.2⟩
    hT'c.isOpen_compl.isLocallyClosed
  obtain ⟨x0, hx0⟩ := (A.ι ≫ C.π).exists_geom_of_closed (Sp.pt σ) hacl
  refine ⟨r.pt x0.val, Nat.card_eq_one_iff_exists.mpr ⟨⟨x0.val, rfl⟩, ?_⟩⟩
  rintro ⟨x, hx⟩
  refine Subtype.ext ?_
  have key : f.hom.pt (A.ι.pt x) = f.hom.pt (A.ι.pt x0.val) := by
    rw [← Scheme.pt.pt_comp, ← Scheme.pt.pt_comp, ← hrj, Scheme.pt.pt_comp, Scheme.pt.pt_comp,
      hx]
  have hσ0 : C.π.pt (A.ι.pt x0.val) = Sp.pt σ := by
    rw [← Scheme.pt.pt_comp]
    exact x0.property
  have hσ : C.π.pt (A.ι.pt x) = Sp.pt σ := by
    rw [← f.pt_over, key, f.pt_over, hσ0]
  by_contra hne
  let p1 : C.pt (Sp.pt σ) := ⟨A.ι.pt x0.val, hσ0⟩
  let p2 : C.pt (Sp.pt σ) := ⟨A.ι.pt x, hσ⟩
  have hp : p1 ≠ p2 ∧ f.pt p1 = f.pt p2 :=
    ⟨fun h => hne (A.ι.pt_injective (congrArg Subtype.val h)).symm, Subtype.ext key.symm⟩
  refine haT ⟨⟨(p1, p2), hp, ?_⟩, hacl⟩
  change (A.ι.pt x0.val).support = A.ι a
  rw [Scheme.pt.support_pt, hx0]

/-- A finite morphism to an irreducible scheme that is étale over a nonempty open `V` and has a
one-point geometric fibre over `V` restricts to an isomorphism over `V`. -/
private lemma isIso_morphismRestrict_of_card_eq_one {X Y : Scheme.{0}} [IrreducibleSpace Y]
    (g : X ⟶ Y) [IsFinite g] (V : Y.Opens) (hV : (V : Set Y).Nonempty)
    (het : ∀ x, g x ∈ V → g.EtaleAt x) (y : V.toScheme.pt ℂ)
    (hy : Nat.card {x // (g ∣_ V).pt x = y} = 1) : IsIso (g ∣_ V) := by
  have : Etale (g ∣_ V) := Scheme.Hom.etale_iff_forall_etaleAt.mpr fun x =>
    Scheme.Hom.EtaleAt.baseChange (isPullback_morphismRestrict g V).flip (het _ x.2)
  have : IrreducibleSpace V := irreducibleSpace_opens V hV
  have h1 : (g ∣_ V).finrank y.support = 1 :=
    ((g ∣_ V).finrank_eq_card_pointsFiber y fun x _ => (g ∣_ V).etaleAt _).trans hy
  rw [Scheme.Hom.isIso_iff_finrank_eq]
  funext z
  exact ((g ∣_ V).isLocallyConstant_finrank.apply_eq_of_preconnectedSpace z y.support).trans h1

/-- A finite map from a smooth irreducible curve with only finitely many
collisions over one complex embedding restricts to an isomorphism over
a nonempty open of its scheme-theoretic image over the ground field. -/
theorem generic_degree_one {K : Type} [Field K] [CharZero K] (σ : K →+* ℂ)
    {C P : SchFT K} [Smooth C.π] [IrreducibleSpace C.X]
    (hd : ∀ z, C.π.rdim z = 1) (f : C ⟶ P) [IsFinite f.hom]
    (hcoll : Set.Finite {p : C.pt (Sp.pt σ) × C.pt (Sp.pt σ) |
      p.1 ≠ p.2 ∧ f.pt p.1 = f.pt p.2}) :
    ∃ U : f.hom.image.Opens, (U : Set f.hom.image).Nonempty ∧
      IsIso (f.hom.toImage ∣_ U) := by
  have : IsFinite f.hom.toImage := isFinite_toImage f.hom
  have hsurj := surjective_toImage f.hom
  have : IrreducibleSpace f.hom.image := irreducibleSpace_image f.hom
  have : IsNoetherian f.hom.image := SFT.instIsNoetherianX (P.closedSub f.hom.ker)
  obtain ⟨V, hVd, hV⟩ := f.hom.toImage.shrink_etale (dense_etaleAt_toImage f)
  have hVne : (V : Set f.hom.image).Nonempty := hVd.nonempty
  have hAne : ((f.hom.toImage ⁻¹ᵁ V : C.X.Opens) : Set C.X).Nonempty := by
    obtain ⟨v, hv⟩ := hVne
    obtain ⟨c, rfl⟩ := hsurj.surj v
    exact ⟨c, hv⟩
  obtain ⟨y, hy⟩ := exists_card_fiber_eq_one σ hd f hcoll _ hAne (f.hom.toImage ∣_ V)
    (V.ι ≫ f.hom.imageι) (by rw [morphismRestrict_ι_assoc, Scheme.Hom.toImage_imageι])
  exact ⟨V, hVne, isIso_morphismRestrict_of_card_eq_one _ V hVne hV y hy⟩

end SectionConjecture.LogBound.PlaneAnchor.Projection
