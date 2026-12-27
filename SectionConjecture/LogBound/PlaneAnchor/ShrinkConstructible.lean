import OAI.NumberTheory.Transcendence.Geo.An.GeomTest
import OAI.NumberTheory.Transcendence.Geo.Point.ACRange
import OAI.NumberTheory.Transcendence.Geo.Point.Limits
import OAI.NumberTheory.Transcendence.Geo.Point.Yoneda
import OAI.NumberTheory.Transcendence.Geo.PD.PairPull
import OAI.NumberTheory.Transcendence.MixedTate.DA.GeomPoints
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation

/-!
# Shrinking away a constructible bad set

C2.16 of the plan on issue #2721: a constructible subset of a finite type scheme over a Noetherian
base `S`, which contains no support of a complex point over one complex point `s` at the generic
point of `S`, contains no support of a complex point over a whole open neighbourhood of
`s.support`.

* `ShrinkConstructible.support_notMem_image`: the image of the bad set in `S` misses `s.support`.
  This only uses the complex points over the given `s`.
* `ShrinkConstructible.exists_open_of_generic`: a constructible set containing a generic point of
  the whole space contains an open neighbourhood of it.
* `shrink_constructible`: both facts and Chevalley's theorem give the open neighbourhood.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology

namespace ShrinkConstructible

/-- A constructible set that contains a point whose closure is the whole space contains an open
neighbourhood of that point. -/
theorem exists_open_of_generic {A : Type*} [TopologicalSpace A] {C : Set A}
    (hC : IsConstructible C) {x : A} (hx : IsGenericPoint x Set.univ) (hxC : x ∈ C) :
    ∃ U : Set A, IsOpen U ∧ x ∈ U ∧ U ⊆ C := by
  obtain ⟨_, ⟨U, Z, hU, hZ, rfl⟩, ⟨hxU, hxZ⟩, h⟩ := hC.exists_locallyClosed_cell x
  have hZ' : Z = Set.univ :=
    Set.univ_subset_iff.mp (hx.def ▸ closure_minimal (Set.singleton_subset_iff.mpr hxZ) hZ)
  exact ⟨U, hU, hxU, fun y hy => (h y ⟨hy, hZ' ▸ Set.mem_univ y⟩).mpr hxC⟩

/-- If a constructible set `B` contains no support of a complex point over `s`, then its image in
the base misses the support of `s`. Otherwise the pullback of `B` to the fibre over `s` is a
nonempty constructible subset of a finite type complex scheme, so it contains a complex point. -/
theorem support_notMem_image {S : Scheme.{0}} (s : S.pt ℂ) (X : SFT S) {B : Set X.X}
    (hB : IsConstructible B) (h : ∀ x : X.pt s, x.val.support ∉ B) :
    s.support ∉ X.π '' B := by
  intro hs
  have sq := IsPullback.of_hasPullback X.π s.hom
  have hne : (pullback.fst X.π s.hom ⁻¹' B).Nonempty := by
    rw [← Set.image_nonempty (f := pullback.snd X.π s.hom),
      Scheme.image_preimage_eq_of_isPullback sq]
    exact ⟨_, hs⟩
  obtain ⟨p, hp⟩ := (pullback.snd X.π s.hom).exists_geom_of_constructible
    (⟨𝟙 _⟩ : (Sp ℂ).pt ℂ) ((pullback.fst X.π s.hom).isConstructible_preimage hB) hne
  refine h ⟨(pullback.fst X.π s.hom).pt p.val, Scheme.pt.ext ?_⟩ hp
  have hp' : p.val.hom ≫ pullback.snd X.π s.hom = 𝟙 _ := congrArg Scheme.pt.hom p.property
  change (p.val.hom ≫ pullback.fst X.π s.hom) ≫ X.π = s.hom
  rw [Category.assoc, pullback.condition, reassoc_of% hp']

end ShrinkConstructible

/-- A constructible bad locus missing a complex point over the generic point
in the sense of the entire geometric fibre stays absent on an open base. -/
theorem shrink_constructible {S : Scheme.{0}} [AlgebraicGeometry.IsNoetherian S]
    (s : S.pt ℂ) (hs : IsGenericPoint s.support Set.univ) :
    ∀ (X : SFT S) (B : Set X.X), IsConstructible B →
      (∀ x : X.pt s, x.val.support ∉ B) →
      ∃ U : S.Opens, s.support ∈ U ∧
        ∀ t : S.pt ℂ, t.support ∈ U → ∀ y : X.pt t, y.val.support ∉ B := by
  intro X B hB h
  have : LocallyOfFinitePresentation X.π :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  obtain ⟨U, hU, hsU, hUB⟩ := ShrinkConstructible.exists_open_of_generic
    (X.π.isConstructible_image hB).compl hs (ShrinkConstructible.support_notMem_image s X hB h)
  refine ⟨⟨U, hU⟩, hsU, fun t ht y hy => hUB ht ⟨_, hy, ?_⟩⟩
  exact congrArg Scheme.pt.support y.property

end SectionConjecture.LogBound.PlaneAnchor.Relative
