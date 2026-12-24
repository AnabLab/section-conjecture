import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed
import Mathlib.CategoryTheory.Comma.Over.Pullback
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import OAI.AlgebraicGeometry.Picard.ThetaConstruction.UnramifiedFiberStalk
import OAI.AlgebraicGeometry.Picard.ThetaConstruction.UnramifiedStalkNeighborhood

/-!
# Closed immersions are detected on the special fibre

Over a local ring `R`, a morphism `f : X → Y` with `X` universally closed and locally of finite
type and `Y` separated is a closed immersion as soon as it is one on the special fibre. Used for
the Abel map on good models (draft §2, `intnorms.tex` l.3–9).

Following Stacks, Tag 05XA, we first prove that the morphism is unramified.
Its diagonal is then open. Both the unramified locus and the image of the diagonal
contain the respective special fibres, hence are the entire spaces by universal
closedness over the local base. Thus the morphism is a proper monomorphism.
-/

namespace SectionConjecture.Standard

open AlgebraicGeometry CategoryTheory Limits

/-- An open containing the special fibre of a universally closed morphism over a
local ring is the entire source. -/
private theorem open_eq_univ_of_special {R : Type} [CommRing R] [IsLocalRing R] {X : Scheme.{0}}
    (g : X ⟶ Spec (.of R)) [UniversallyClosed g] {U : Set X} (hU : IsOpen U)
    (h : ∀ x : X, g x = IsLocalRing.closedPoint R → x ∈ U) : U = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  by_contra hx
  have hc : IsClosed (g '' Uᶜ) := g.isClosedMap _ hU.isClosed_compl
  obtain ⟨y, hy, hgy⟩ :=
    (IsLocalRing.specializes_closedPoint (g x)).mem_closed hc ⟨x, hx, rfl⟩
  exact hy (h y hgy)

open OAI.AlgebraicGeometry.Picard.ThetaConstruction in
/-- For a locally finite-type morphism from a universally closed scheme over a local
ring, formal unramifiedness on stalks over the closed point suffices. -/
private theorem formallyUnramified_of_special_stalk {R : Type} [CommRing R] [IsLocalRing R]
    {X Y : Scheme.{0}} (g : X ⟶ Spec (.of R)) [UniversallyClosed g]
    (f : X ⟶ Y) [LocallyOfFiniteType f]
    (h : ∀ x : X, g x = IsLocalRing.closedPoint R → (f.stalkMap x).hom.FormallyUnramified) :
    FormallyUnramified f := by
  let U (V : {V : X.Opens // FormallyUnramified (V.ι ≫ f)}) : X.Opens := V.val
  have hU : iSup U = ⊤ := by
    apply SetLike.coe_injective
    change ((iSup U : X.Opens) : Set X) = Set.univ
    apply open_eq_univ_of_special g (iSup U).2
    intro x hx
    obtain ⟨V, hxV, hV⟩ :=
      UnramifiedStalkNeighborhood.Geometric.exists_unramified_of_stalk f x (h x hx)
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨V, hV⟩, hxV⟩
  let : IsZariskiLocalAtSource (@FormallyUnramified : MorphismProperty Scheme.{0}) :=
    @HasRingHomProperty.instIsZariskiLocalAtSource _ RingHom.FormallyUnramified inferInstance
  exact IsZariskiLocalAtSource.of_iSup_eq_top (P := @FormallyUnramified) U hU
    fun V => V.property

/-- The residue-field point above the closed point factors through the special fibre base. -/
private theorem factor_closed_point {R : Type} [CommRing R] [IsLocalRing R] {X : Scheme.{0}}
    (f : X ⟶ Spec (.of R)) (x : X) (hx : f x = IsLocalRing.closedPoint R) :
    ∃ t : Spec (.of (X.residueField x)) ⟶ Spec (.of (IsLocalRing.ResidueField R)),
      X.fromSpecResidueField x ≫ f = t ≫ Spec.map
        (CommRingCat.ofHom (algebraMap R (IsLocalRing.ResidueField R))) := by
  let g := Spec.preimage (X.fromSpecResidueField x ≫ f)
  have hg : Spec.map g = X.fromSpecResidueField x ≫ f := Spec.map_preimage _
  let : IsLocalHom g.hom := (IsLocalRing.isLocalHom_iff_comap_closedPoint _).mpr (by
    change Spec.map g (IsLocalRing.closedPoint (X.residueField x)) = IsLocalRing.closedPoint R
    rw [hg]
    exact (congrArg f (X.fromSpecResidueField_apply x _)).trans hx)
  refine ⟨Spec.map (CommRingCat.ofHom (IsLocalRing.ResidueField.lift g.hom)), ?_⟩
  rw [← hg, ← Spec.map_comp, Spec.map_inj]
  apply CommRingCat.hom_ext
  exact (IsLocalRing.ResidueField.lift_comp_residue g.hom).symm

section Fibre

variable {S T : Scheme.{0}} {X Y : Over S} (f : X ⟶ Y) (b : T ⟶ S)
    (h : Mono ((Over.pullback b).map f).left)

include h

/-- Two points over the fibre agree as soon as their images agree. -/
private theorem eq_of_mono_fibre {Z : Scheme.{0}} (g k : Z ⟶ X.left)
    (t : Z ⟶ T) (hg : g ≫ X.hom = t ≫ b) (he : g ≫ f.left = k ≫ f.left) : g = k := by
  have hk : k ≫ X.hom = t ≫ b := by rw [← hg, ← Over.w f, ← Category.assoc, ← he, Category.assoc]
  have hl : pullback.lift g t hg = pullback.lift k t hk := by
    let m : pullback X.hom b ⟶ pullback Y.hom b :=
      pullback.lift (pullback.fst _ _ ≫ f.left) (pullback.snd _ _) (by simp [pullback.condition])
    have : Mono m := h
    apply (cancel_mono m).mp
    apply pullback.hom_ext
    · simp only [m, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, he]
    · simp only [m, Category.assoc, pullback.lift_snd]
  simpa only [pullback.lift_fst] using congrArg (· ≫ pullback.fst X.hom b) hl

/-- A further base change to any point over the fibre is a monomorphism. -/
private theorem mono_pullback_of_mono_fibre {Z : Scheme.{0}} (y : Z ⟶ Y.left)
    (t : Z ⟶ T) (hy : y ≫ Y.hom = t ≫ b) : Mono (pullback.snd f.left y) := by
  constructor
  intro U g k he
  apply pullback.hom_ext _ he
  apply eq_of_mono_fibre f b h _ _ (g ≫ pullback.snd _ _ ≫ t)
  · rw [Category.assoc, ← Over.w f, ← Category.assoc (pullback.fst _ _),
      pullback.condition, Category.assoc, hy, Category.assoc, Category.assoc]
  · rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc, ← Category.assoc, he]

end Fibre

section Special

variable {R : Type} [CommRing R] [IsLocalRing R] {X Y : Over (Spec (.of R))} (f : X ⟶ Y)
  (h : Mono ((Over.pullback (Spec.map (CommRingCat.ofHom
    (algebraMap R (IsLocalRing.ResidueField R))))).map f).left)

include h

/-- Above the closed point, every pair of points with the same image lies on the diagonal. -/
private theorem mem_diagonal_of_special (x : (pullback f.left f.left : Scheme))
    (hx : (pullback.fst f.left f.left ≫ X.hom) x = IsLocalRing.closedPoint R) :
    x ∈ Set.range (pullback.diagonal f.left) := by
  let Z := pullback f.left f.left
  let g := Z.fromSpecResidueField x
  let a := pullback.fst f.left f.left
  let d := pullback.snd f.left f.left
  obtain ⟨t, ht⟩ := factor_closed_point (a ≫ X.hom) x hx
  have he : g ≫ a = g ≫ d := by
    refine eq_of_mono_fibre f _ h _ _ t (by rw [Category.assoc]; exact ht) ?_
    rw [Category.assoc, Category.assoc, show a ≫ f.left = d ≫ f.left from pullback.condition]
  have hdiag : (g ≫ a) ≫ pullback.diagonal f.left = g := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.diagonal_fst, Category.comp_id]
    · rw [Category.assoc, pullback.diagonal_snd, Category.comp_id, he]
  let q := IsLocalRing.closedPoint (Z.residueField x)
  exact ⟨(g ≫ a) q, (congrArg (fun m ↦ m q) hdiag).trans (Z.fromSpecResidueField_apply x q)⟩

end Special

open OAI.AlgebraicGeometry.Picard.ThetaConstruction in
/-- **Standard result.** Let `R` be a local ring with residue field `κ`, and `f : X → Y` a
morphism of schemes over `Spec R`, with `X → Spec R` universally closed and locally of finite
type and `Y → Spec R` separated. If the base change `X_κ → Y_κ` of `f` to the closed point is a
closed immersion, so is `f`.
By The Stacks Project, Tag 05XA (More on Morphisms of Spaces, Lemma 76.49.3, applied to schemes),
there is an open `W ⊆ Spec R` such that `T → Spec R` factors through `W` exactly when `f_T` is a
closed immersion. Here `W` contains the closed point, so `W = Spec R`, since every point of
`Spec R` specializes to the closed point. For a noetherian local ring this is Tag 0AGM. -/
theorem isClosedImmersion_of_specialFibre {R : Type} [CommRing R] [IsLocalRing R]
    {X Y : Over (Spec (.of R))} (f : X ⟶ Y) [LocallyOfFiniteType X.hom]
    [UniversallyClosed X.hom] [IsSeparated Y.hom]
    (h : IsClosedImmersion ((Over.pullback (Spec.map (CommRingCat.ofHom
      (algebraMap R (IsLocalRing.ResidueField R))))).map f).left) :
    IsClosedImmersion f.left := by
  let b := Spec.map (CommRingCat.ofHom (algebraMap R (IsLocalRing.ResidueField R)))
  have hb : Mono ((Over.pullback b).map f).left := inferInstance
  have : LocallyOfFiniteType (f.left ≫ Y.hom) := by rw [Over.w]; infer_instance
  have : LocallyOfFiniteType f.left := locallyOfFiniteType_of_comp _ Y.hom
  have : UniversallyClosed (f.left ≫ Y.hom) := by rw [Over.w]; infer_instance
  have : UniversallyClosed f.left := UniversallyClosed.of_comp_of_isSeparated _ Y.hom
  -- Check unramifiedness on the special fibre, then use openness of the unramified locus.
  have : FormallyUnramified f.left := by
    refine formallyUnramified_of_special_stalk X.hom f.left ?_
    intro x hx
    obtain ⟨t, ht⟩ := factor_closed_point X.hom x hx
    have := mono_pullback_of_mono_fibre f b hb (X.left.fromSpecResidueField x ≫ f.left) t
      (by rw [Category.assoc, Over.w]; exact ht)
    exact UnramifiedFiberStalk.Geometric.formallyUnramified_stalkMap_of_residueBaseChange f.left x
  -- The open diagonal contains the entire special fibre of the fibre product.
  have : Mono f.left := by
    apply (pullback.isIso_diagonal_iff f.left).mp
    refine (isIso_iff_isOpenImmersion_and_surjective _).mpr ⟨inferInstance, ?_⟩
    have hΔ := open_eq_univ_of_special (pullback.fst f.left f.left ≫ X.hom)
      (pullback.diagonal f.left).isOpenEmbedding.isOpen_range (mem_diagonal_of_special f hb)
    exact ⟨Set.range_eq_univ.mp hΔ⟩
  exact (IsClosedImmersion.iff_isProper_and_mono _).mpr ⟨⟨⟩, inferInstance⟩

end SectionConjecture.Standard
