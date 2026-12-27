import OAI.NumberTheory.Transcendence.Geo.An.GeomTest
import OAI.NumberTheory.Transcendence.Geo.Point.ACRange
import OAI.NumberTheory.Transcendence.Geo.Point.Limits
import OAI.NumberTheory.Transcendence.Geo.Point.Yoneda
import OAI.NumberTheory.Transcendence.Geo.PD.PairPull
import OAI.NumberTheory.Transcendence.MixedTate.DA.GeomPoints
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation

/-!
# Spreading the ordered normalization fibre tests

C2.16 of the plan on issue #2721. Let `i : E ⟶ Z` be a closed immersion, `π : N ⟶ Z` a proper
morphism and `a false`, `a true : E ⟶ N` two lifts of `i`, all over a Noetherian base `S`. Suppose
that over one complex point `s` of `S` the map `π` is bijective on complex points off the image of
`i`, and that every point of `N` above a point `i e` is `a b e` for exactly one label `b`. Then the
same two tests hold over every complex point of an open neighbourhood of the support of `s`.

The tests can fail in four ways, and each failure is a constructible set of an `S`-scheme:

* `ShrinkBranches.missed`, in `Z`: points outside the images of `i` and `π`;
* `ShrinkBranches.doubled`, in `N ×_Z N`: points off the diagonal and outside the image of `i`;
* `ShrinkBranches.unlabelled`, in `N`: points above the image of `i` on neither branch;
* `ShrinkBranches.crossed`, in `N`: points on both branches.

The shrinking lemma for constructible sets is the hypothesis `avoid` of the theorem.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology

namespace ShrinkBranches

variable {S : Scheme.{0}} {X Y Z N E : SFT S} {t : S.pt ℂ}

/-- Over a Noetherian base, the image of a morphism of separated schemes of finite type is
constructible (Chevalley). -/
lemma isConstructible_range [AlgebraicGeometry.IsNoetherian S] (f : X ⟶ Y) :
    IsConstructible (Set.range f.hom) := by
  have : IsLocallyNoetherian Y.X := LocallyOfFiniteType.isLocallyNoetherian Y.π
  have : CompactSpace Y.X := QuasiCompact.compactSpace_of_compactSpace Y.π
  have : LocallyOfFinitePresentation f.hom := inferInstance
  rw [← Set.image_univ]
  exact f.hom.isConstructible_image .univ

/-- A monomorphism of schemes over `S` is injective on the points over a given base point. -/
lemma pt_injective (i : E ⟶ Z) [Mono i.hom] : Function.Injective (i.pt (s := t)) :=
  fun _ _ h => Subtype.ext (i.hom.pt_injective (congrArg Subtype.val h))

/-- The two projections separate the points of a fibre product. -/
lemma pullback_pt_ext {f : X ⟶ Z} {g : Y ⟶ Z} {p q : (pullback f g).pt t}
    (h₁ : (pullback.fst f g).pt p = (pullback.fst f g).pt q)
    (h₂ : (pullback.snd f g).pt p = (pullback.snd f g).pt q) : p = q :=
  Subtype.ext ((SFT.pullback_hom f g).pt_ext (congrArg Subtype.val h₁) (congrArg Subtype.val h₂))

/-- Two points with the same image come from a point of the fibre product. -/
lemma exists_pullback_pt {f : X ⟶ Z} {g : Y ⟶ Z} {x : X.pt t} {y : Y.pt t}
    (h : f.pt x = g.pt y) :
    ∃ p : (pullback f g).pt t, (pullback.fst f g).pt p = x ∧ (pullback.snd f g).pt p = y := by
  have pb := SFT.pullback_hom f g
  have e : f.hom.pt x.val = g.hom.pt y.val := congrArg Subtype.val h
  refine ⟨⟨pb.ptLift _ _ e, ?_⟩, Subtype.ext (pb.ptLift_fst _ _ e),
    Subtype.ext (pb.ptLift_snd _ _ e)⟩
  rw [← (pullback.fst f g).pt_over, pb.ptLift_fst]
  exact x.property

/-- The diagonal of `N` over `Z`, as a morphism over `S`. -/
def diag (π : N ⟶ Z) : N ⟶ pullback π π := pullback.lift (𝟙 N) (𝟙 N) rfl

/-- A point of `N ×_Z N` is on the diagonal exactly when its two projections agree. -/
lemma mem_range_diag (π : N ⟶ Z) (p : (pullback π π).pt t) :
    p ∈ Set.range (diag π).pt ↔ (pullback.fst π π).pt p = (pullback.snd π π).pt p := by
  have h₁ (y : N.pt t) : (pullback.fst π π).pt ((diag π).pt y) = y := by
    rw [← SFT.pt_comp, diag, pullback.lift_fst, SFT.pt_id]
  have h₂ (y : N.pt t) : (pullback.snd π π).pt ((diag π).pt y) = y := by
    rw [← SFT.pt_comp, diag, pullback.lift_snd, SFT.pt_id]
  constructor
  · rintro ⟨y, rfl⟩
    rw [h₁, h₂]
  · intro h
    exact ⟨(pullback.fst π π).pt p, pullback_pt_ext (h₁ _) ((h₂ _).trans h)⟩

/-- The points of `Z` outside the images of `i` and `π`. -/
def missed (i : E ⟶ Z) (π : N ⟶ Z) : Set Z.X := (Set.range i.hom ∪ Set.range π.hom)ᶜ

/-- The points of `N ×_Z N` off the diagonal whose image in `Z` is outside the image of `i`. -/
def doubled (i : E ⟶ Z) (π : N ⟶ Z) : Set (pullback π π).X :=
  ((pullback.fst π π ≫ π).hom ⁻¹' Set.range i.hom ∪ Set.range (diag π).hom)ᶜ

/-- The points of `N` above the image of `i` which are on neither branch. -/
def unlabelled (i : E ⟶ Z) (π : N ⟶ Z) (a : Bool → (E ⟶ N)) : Set N.X :=
  π.hom ⁻¹' Set.range i.hom \ (Set.range (a false).hom ∪ Set.range (a true).hom)

/-- The points of `N` on both branches. -/
def crossed (a : Bool → (E ⟶ N)) : Set N.X :=
  Set.range (a false).hom ∩ Set.range (a true).hom

/-- The first failure set is constructible. -/
lemma isConstructible_missed [AlgebraicGeometry.IsNoetherian S] (i : E ⟶ Z) (π : N ⟶ Z) :
    IsConstructible (missed i π) :=
  ((isConstructible_range i).union (isConstructible_range π)).compl

/-- The second failure set is constructible. -/
lemma isConstructible_doubled [AlgebraicGeometry.IsNoetherian S] (i : E ⟶ Z) (π : N ⟶ Z) :
    IsConstructible (doubled i π) :=
  (((pullback.fst π π ≫ π).hom.isConstructible_preimage (isConstructible_range i)).union
    (isConstructible_range _)).compl

/-- The third failure set is constructible. -/
lemma isConstructible_unlabelled [AlgebraicGeometry.IsNoetherian S] (i : E ⟶ Z) (π : N ⟶ Z)
    (a : Bool → (E ⟶ N)) : IsConstructible (unlabelled i π a) :=
  (π.hom.isConstructible_preimage (isConstructible_range i)).sdiff
    ((isConstructible_range _).union (isConstructible_range _))

/-- The fourth failure set is constructible. -/
lemma isConstructible_crossed [AlgebraicGeometry.IsNoetherian S] (a : Bool → (E ⟶ N)) :
    IsConstructible (crossed a) :=
  (isConstructible_range _).inter (isConstructible_range _)

/-- A complex point misses the first failure set exactly when it lifts to `E` or to `N`. -/
lemma notMem_missed (i : E ⟶ Z) (π : N ⟶ Z) (z : Z.pt t) :
    z.val.support ∉ missed i π ↔ z ∈ Set.range i.pt ∨ z ∈ Set.range π.pt := by
  rw [i.ac_mem_range, π.ac_mem_range]
  exact not_not

/-- A complex point misses the second failure set exactly when its image lifts to `E` or its two
projections agree. -/
lemma notMem_doubled (i : E ⟶ Z) (π : N ⟶ Z) (p : (pullback π π).pt t) :
    p.val.support ∉ doubled i π ↔ π.pt ((pullback.fst π π).pt p) ∈ Set.range i.pt ∨
      (pullback.fst π π).pt p = (pullback.snd π π).pt p := by
  rw [← mem_range_diag, (diag π).ac_mem_range, ← SFT.pt_comp, i.ac_mem_range]
  exact not_not

/-- A complex point misses the third failure set exactly when it is on a branch as soon as its
image lifts to `E`. -/
lemma notMem_unlabelled (i : E ⟶ Z) (π : N ⟶ Z) (a : Bool → (E ⟶ N)) (y : N.pt t) :
    y.val.support ∉ unlabelled i π a ↔
      (π.pt y ∈ Set.range i.pt → ∃ b, y ∈ Set.range (a b).pt) := by
  rw [Bool.exists_bool, (a false).ac_mem_range, (a true).ac_mem_range, i.ac_mem_range]
  exact not_and_not_right

/-- A complex point misses the fourth failure set exactly when it is not on both branches. -/
lemma notMem_crossed (a : Bool → (E ⟶ N)) (y : N.pt t) :
    y.val.support ∉ crossed a ↔
      ¬(y ∈ Set.range (a false).pt ∧ y ∈ Set.range (a true).pt) := by
  rw [(a false).ac_mem_range, (a true).ac_mem_range]
  rfl

/-- Over a fixed complex point, `π` is bijective off the image of `i` exactly when no complex point
meets the first two failure sets. -/
lemma off_iff (i : E ⟶ Z) (π : N ⟶ Z) :
    (∀ z : Z.pt t, z ∉ Set.range i.pt → ∃! y : N.pt t, π.pt y = z) ↔
      (∀ z : Z.pt t, z.val.support ∉ missed i π) ∧
        ∀ p : (pullback π π).pt t, p.val.support ∉ doubled i π := by
  simp only [notMem_missed, notMem_doubled]
  constructor
  · refine fun h => ⟨fun z => or_iff_not_imp_left.mpr fun hz => (h z hz).exists,
      fun p => or_iff_not_imp_left.mpr fun hp => (h _ hp).unique rfl ?_⟩
    rw [← SFT.pt_comp, ← SFT.pt_comp, pullback.condition]
  · rintro ⟨h₁, h₂⟩ z hz
    obtain ⟨y, hy⟩ := (h₁ z).resolve_left hz
    refine ⟨y, hy, fun y' hy' => ?_⟩
    obtain ⟨p, rfl, rfl⟩ := exists_pullback_pt (hy'.trans hy.symm)
    exact (h₂ p).resolve_left (hy' ▸ hz)

/-- Over a fixed complex point, every point above `i e` is `a b e` for exactly one label `b` if and
only if no complex point meets the last two failure sets. -/
lemma over_iff (i : E ⟶ Z) (π : N ⟶ Z) [Mono i.hom] (a : Bool → (E ⟶ N))
    (ha : ∀ b, a b ≫ π = i) :
    (∀ (e : E.pt t) (y : N.pt t), π.pt y = i.pt e → ∃! b : Bool, (a b).pt e = y) ↔
      (∀ y : N.pt t, y.val.support ∉ unlabelled i π a) ∧
        ∀ y : N.pt t, y.val.support ∉ crossed a := by
  simp only [notMem_unlabelled, notMem_crossed]
  have hπ (b : Bool) (e : E.pt t) : π.pt ((a b).pt e) = i.pt e := by rw [← SFT.pt_comp, ha]
  have label {b : Bool} {e e' : E.pt t} (h : π.pt ((a b).pt e') = i.pt e) : e' = e :=
    pt_injective i ((hπ b e').symm.trans h)
  constructor
  · refine fun h => ⟨?_, ?_⟩
    · rintro y ⟨e, he⟩
      obtain ⟨b, hb⟩ := (h e y he.symm).exists
      exact ⟨b, e, hb⟩
    · rintro y ⟨⟨e, rfl⟩, e', he'⟩
      obtain rfl : e' = e := label (he' ▸ hπ false e)
      exact Bool.false_ne_true ((h e' _ (hπ false e')).unique rfl he')
  · rintro ⟨h₁, h₂⟩ e y hy
    obtain ⟨b, e', rfl⟩ := h₁ y ⟨e, hy.symm⟩
    obtain rfl := label hy
    refine ⟨b, rfl, fun c hc => ?_⟩
    by_contra hne
    cases b <;> cases c
    · exact hne rfl
    · exact h₂ _ ⟨⟨e', rfl⟩, e', hc⟩
    · exact h₂ _ ⟨⟨e', hc⟩, e', rfl⟩
    · exact hne rfl

end ShrinkBranches

open ShrinkBranches in
/-- The two ordered fibre tests persist together after shrinking the base.
The auxiliary shrinking lemma is an input and may be proved independently. -/
theorem shrink_branches {S : Scheme.{0}} [AlgebraicGeometry.IsNoetherian S]
    (s : S.pt ℂ)
    (avoid : ∀ (X : SFT S) (B : Set X.X), IsConstructible B →
      (∀ x : X.pt s, x.val.support ∉ B) →
      ∃ U : S.Opens, s.support ∈ U ∧
        ∀ t : S.pt ℂ, t.support ∈ U → ∀ y : X.pt t, y.val.support ∉ B)
    {Z N E : SFT S} (i : E ⟶ Z) (π : N ⟶ Z)
    [IsClosedImmersion i.hom] [IsProper π.hom] (a : Bool → (E ⟶ N))
    (ha : ∀ b, a b ≫ π = i)
    (off : ∀ z : Z.pt s, z ∉ Set.range i.pt → ∃! y : N.pt s, π.pt y = z)
    (over : ∀ (e : E.pt s) (y : N.pt s), π.pt y = i.pt e →
      ∃! b : Bool, (a b).pt e = y) :
    ∃ U : S.Opens, s.support ∈ U ∧ ∀ t : S.pt ℂ, t.support ∈ U →
      (∀ z : Z.pt t, z ∉ Set.range i.pt → ∃! y : N.pt t, π.pt y = z) ∧
      (∀ (e : E.pt t) (y : N.pt t), π.pt y = i.pt e →
        ∃! b : Bool, (a b).pt e = y) := by
  obtain ⟨h₁, h₂⟩ := (off_iff i π).mp off
  obtain ⟨h₃, h₄⟩ := (over_iff i π a ha).mp over
  obtain ⟨U₁, hs₁, hU₁⟩ := avoid Z _ (isConstructible_missed i π) h₁
  obtain ⟨U₂, hs₂, hU₂⟩ := avoid _ _ (isConstructible_doubled i π) h₂
  obtain ⟨U₃, hs₃, hU₃⟩ := avoid N _ (isConstructible_unlabelled i π a) h₃
  obtain ⟨U₄, hs₄, hU₄⟩ := avoid N _ (isConstructible_crossed a) h₄
  refine ⟨(U₁ ⊓ U₂) ⊓ (U₃ ⊓ U₄), ⟨⟨hs₁, hs₂⟩, hs₃, hs₄⟩, ?_⟩
  rintro t ⟨⟨ht₁, ht₂⟩, ht₃, ht₄⟩
  exact ⟨(off_iff i π).mpr ⟨hU₁ t ht₁, hU₂ t ht₂⟩,
    (over_iff i π a ha).mpr ⟨hU₃ t ht₃, hU₄ t ht₄⟩⟩

end SectionConjecture.LogBound.PlaneAnchor.Relative
