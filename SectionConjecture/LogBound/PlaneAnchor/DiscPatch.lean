import SectionConjecture.LogBound.PlaneAnchor.ProbeTwist
import Mathlib.Analysis.Convex.Contractible

/-!
# Moving an arc inside one regular disc

Injectivity of the chart identifies the four corners of lifted paths.
For an embedded disc the whole range is a contractible patch, so pointwise
range membership suffices.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.Arc

open OAI.NumberTheory.Transcendence.Betti
open Metric Topology
open scoped unitInterval

variable {X R : Type} [TopologicalSpace X] [AddCommGroup R]
  {c : ℂ} {r : ℝ} {x y x' y' : X}
  {p : Path x y} {q : Path x' y'} {a : Path x x'} {b : Path y y'}
  {c₁ : (cochain R X).E 1}

/-- An injective chart and four continuous lifts give the boundary identity
for every closed singular one-cochain. -/
theorem disc_square_of_lifts (hc : (cochain R X).Cycle c₁)
    (f : C(↥(ball c r), X)) (hf : Function.Injective f)
    (P Q A B : C(I, ↥(ball c r)))
    (hp : ∀ t, f (P t) = p t) (hq : ∀ t, f (Q t) = q t)
    (ha : ∀ t, f (A t) = a t) (hb : ∀ t, f (B t) = b t) :
    pathEval p c₁ + pathEval b c₁ = pathEval a c₁ + pathEval q c₁ := by
  have : ContractibleSpace (ball c r) :=
    (convex_ball c r).contractibleSpace ⟨_, (P 0).property⟩
  exact Node.ProbeTwist.square_formula hc f p q a b P Q A B hp hq ha hb
    (hf (by simp [hp, ha])) (hf (by simp [hp, hb]))
    (hf (by simp [hq, ha])) (hf (by simp [hq, hb]))

/-- Four sides in the same embedded disc form a patch for the sum over a loop. -/
theorem disc_patch (f : C(↥(ball c r), X)) (hf : IsEmbedding f)
    (hp : ∀ t, p t ∈ Set.range f) (hq : ∀ t, q t ∈ Set.range f)
    (ha : ∀ t, a t ∈ Set.range f) (hb : ∀ t, b t ∈ Set.range f) :
    Node.Patch p q a b := by
  obtain ⟨z, _⟩ := hp 0
  have h := (convex_ball c r).contractibleSpace ⟨_, z.property⟩
  exact Or.inl ⟨Set.range f, hf.toHomeomorph.contractibleSpace_iff.mp h,
    fun t => ⟨hp t, hq t, ha t, hb t⟩⟩

/-- For an embedded disc, the boundary identity requires only range membership. -/
theorem disc_square (hc : (cochain R X).Cycle c₁)
    (f : C(↥(ball c r), X)) (hf : IsEmbedding f)
    (hp : ∀ t, p t ∈ Set.range f) (hq : ∀ t, q t ∈ Set.range f)
    (ha : ∀ t, a t ∈ Set.range f) (hb : ∀ t, b t ∈ Set.range f) :
    pathEval p c₁ + pathEval b c₁ = pathEval a c₁ + pathEval q c₁ :=
  Node.ProbeTwist.patch_formula hc (disc_patch f hf hp hq ha hb)

end SectionConjecture.LogBound.PlaneAnchor.Arc
