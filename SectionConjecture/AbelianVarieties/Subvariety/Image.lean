import SectionConjecture.AbelianVarieties.Subvariety.Group
import SectionConjecture.AbelianVarieties.Subvariety.Component
import SectionConjecture.AbelianVarieties.Represented

/-!
# Scheme image of an algebraic homomorphism for Proposition 11.1

For the endomorphisms n − f cutting out the projections, the scheme
image at the level of underlying sets gives the correct subgroup over
every algebraically closed field extension, including the completed
algebraic closure of a local field.
-/

open SAV CategoryTheory AlgebraicGeometry
open scoped MonObj

namespace SectionConjecture.AV

noncomputable section

variable {k K : Type} [Field k] [Field K] [Algebra k K] {A B G : AbVar k}

/-- Proposition 11.1 (`prop:kummer2`), geometric points on a closed image.
Take a closed point in the nonempty fiber over x. The pinned lemma
`SAV.Pow.exists_lift` requires an étale surjection, which a projection
with positive-dimensional kernel need not be. -/
theorem lift_in_image [IsAlgClosed K] (g : A.sch ⟶ G.sch)
    (x : G.Point K) (hx : image x ∈ Set.range g.left) :
    ∃ y : A.Point K, Additive.toMul y ≫ g = Additive.toMul x := by
  obtain ⟨a, ha⟩ := hx
  let u : Spec (.of K) ⟶ G.sch.left := (Additive.toMul x).left
  have : IsProper (g.left ≫ G.sch.hom) := by rw [Over.w]; infer_instance
  have : IsProper g.left := IsProper.of_comp _ G.sch.hom
  let P : Scheme := Limits.pullback g.left u
  let q : P ⟶ Spec (.of K) := Limits.pullback.snd g.left u
  have : JacobsonSpace P := LocallyOfFiniteType.jacobsonSpace q
  obtain ⟨z, -, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := g.left) (g := u) a
    (default : PrimeSpectrum K) ha
  have : Nonempty P := ⟨z⟩
  obtain ⟨c, hc⟩ : (closedPoints P).Nonempty := by
    by_contra h
    have h' := closure_closedPoints (X := P)
    rw [Set.not_nonempty_iff_eq_empty.mp h, closure_empty] at h'
    exact (Set.empty_ne_univ h').elim
  let s := pointOfClosedPoint q c hc
  have hs : s ≫ Limits.pullback.snd g.left u = 𝟙 _ := pointOfClosedPoint_comp q c hc
  refine ⟨Additive.ofMul (Over.homMk (s ≫ Limits.pullback.fst g.left u) ?_), ?_⟩
  · rw [← Over.w g, Category.assoc, Limits.pullback.condition_assoc,
      reassoc_of% hs, Over.w]
  · apply Over.OverMorphism.ext
    change (s ≫ Limits.pullback.fst g.left u) ≫ g.left = u
    rw [Category.assoc, Limits.pullback.condition, reassoc_of% hs]

variable [IsAlgClosed k] [IsAlgClosed K]

/-- Proposition 11.1 (`prop:kummer2`), existence of the connected
closed image subgroup. Use properness, connectedness and
`lift_in_image`. Check the subgroup law on k-points by mapping
injectively into K-points. -/
theorem image_subgroup {f : A.Point K →+ G.Point K} (g : A.sch ⟶ G.sch)
    (he : ∀ x, Additive.toMul (f x) = Additive.toMul x ≫ g) :
    ∃ H : Subvariety G, H.carrier = Set.range g.left := by
  have : IsProper (g.left ≫ G.sch.hom) := by rw [Over.w]; infer_instance
  have : IsProper g.left := IsProper.of_comp _ G.sch.hom
  have : IrreducibleSpace A.sch.left := inferInstanceAs (IrreducibleSpace A.toTC.toScheme)
  have hr (y : A.Point K) : image (f y) = g.left (image y) := by
    unfold image
    rw [he]
    rfl
  have hk (b : G.Point k) (hb : image b ∈ Set.range g.left) :
      ∃ y, f y = G.map (Algebra.ofId k K) b := by
    rw [← image_map (Algebra.ofId k K)] at hb
    obtain ⟨y, hy⟩ := lift_in_image g _ hb
    exact ⟨y, Additive.toMul.injective ((he y).trans hy)⟩
  refine ⟨⟨Set.range g.left, g.left.isClosedMap.isClosed_range,
    isConnected_range g.left.continuous, ?_, fun a b ha hb => ?_⟩, rfl⟩
  · rw [← image_map (Algebra.ofId k K), map_zero, ← map_zero f, hr]
    exact Set.mem_range_self _
  · obtain ⟨y, hy⟩ := hk a ha
    obtain ⟨y', hy'⟩ := hk b hb
    rw [← image_map (Algebra.ofId k K), map_sub, ← hy, ← hy', ← map_sub, hr]
    exact Set.mem_range_self _

omit [IsAlgClosed k] in
theorem image_membership {f : A.Point K →+ G.Point K} {g : A.sch ⟶ G.sch}
    (he : ∀ x, Additive.toMul (f x) = Additive.toMul x ≫ g)
    (x : G.Point K) : image x ∈ Set.range g.left ↔ ∃ y, f y = x := by
  constructor
  · intro h
    obtain ⟨y, hy⟩ := lift_in_image g x h
    exact ⟨y, Additive.toMul.injective ((he y).trans hy)⟩
  · rintro ⟨y, rfl⟩
    refine ⟨image y, ?_⟩
    unfold image
    rw [he]
    rfl

/-- Proposition 11.1 (`prop:kummer2`), factor a represented map
through the reduced subgroup model. Lift the morphism by
`Subvariety.lift_of_range`, use the monomorphism to verify the group
law, and `image_membership` to check surjectivity. -/
theorem lift_to_image {f : A.Point K →+ G.Point K} {g : A.sch ⟶ G.sch}
    (he : ∀ x, Additive.toMul (f x) = Additive.toMul x ≫ g)
    (H : Subvariety G) (hh : H.carrier = Set.range g.left) :
    ∃ q : A.Point K →+ H.variety.Point K, Represented q ∧
      Function.Surjective q ∧ ∀ x, H.embed (q x) = f x := by
  have : IsReduced A.sch.left := inferInstanceAs (IsReduced A.toTC.toScheme)
  obtain ⟨h, hg⟩ := H.lift_of_range g (hh ▸ subset_rfl)
  have hm (x : A.Point K) : (Additive.toMul x ≫ h) ≫ H.varietyInclusion = Additive.toMul (f x) := by
    rw [he]
    exact (Category.assoc _ _ _).trans (congrArg (Additive.toMul x ≫ ·) hg)
  let h' : A.sch ⟶ H.variety.sch := h
  let q : A.Point K →+ H.variety.Point K := AddMonoidHom.mk'
    (fun x => Additive.ofMul (Additive.toMul x ≫ h')) fun x y => by
      apply Additive.toMul.injective
      apply (cancel_mono H.inclusion).mp
      change (Additive.toMul (x + y) ≫ h') ≫ H.varietyInclusion =
        ((Additive.toMul x ≫ h') * (Additive.toMul y ≫ h')) ≫ H.varietyInclusion
      rw [MonObj.mul_comp]
      exact (hm (x + y)).trans ((congrArg Additive.toMul (map_add f x y)).trans
        (congrArg₂ (· * ·) (hm x) (hm y)).symm)
  have he' (x : A.Point K) : H.embed (q x) = f x :=
    Additive.toMul.injective (hm x)
  refine ⟨q, ⟨h, fun _ => rfl⟩, fun z => ?_, he'⟩
  have hz : image (H.embed z) ∈ Set.range g.left := hh ▸ H.inclusion_mem _
  obtain ⟨y, hy⟩ := (image_membership he _).mp hz
  exact ⟨y, H.embed_injective ((he' y).trans hy)⟩

/-- A proper image, with the surjective projection to it. -/
theorem image_factor {f : G.Point K →+ G.Point K} (hf : Represented f)
    (hs : ¬Function.Surjective f) :
    ∃ H : Subvariety G, H.dim < G.dim ∧
      ∃ q : G.Point K →+ H.variety.Point K, Represented q ∧
        Function.Surjective q ∧ ∀ x, H.embed (q x) = f x := by
  obtain ⟨g, hg⟩ := hf
  obtain ⟨H, he⟩ := image_subgroup g hg
  refine ⟨H, lt_of_not_ge fun h => hs ?_, lift_to_image hg H he⟩
  intro x
  apply (image_membership hg x).mp
  rw [← he, H.eq_univ_of_dim h]
  trivial

end
end SectionConjecture.AV
