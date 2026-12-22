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
  sorry

variable [IsAlgClosed k] [IsAlgClosed K]

/-- Proposition 11.1 (`prop:kummer2`), existence of the connected
closed image subgroup. Use properness, connectedness and
`lift_in_image`. Check the subgroup law on k-points by mapping
injectively into K-points. -/
theorem image_subgroup {f : A.Point K →+ G.Point K} (g : A.sch ⟶ G.sch)
    (he : ∀ x, Additive.toMul (f x) = Additive.toMul x ≫ g) :
    ∃ H : Subvariety G, H.carrier = Set.range g.left := by
  sorry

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
  sorry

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
