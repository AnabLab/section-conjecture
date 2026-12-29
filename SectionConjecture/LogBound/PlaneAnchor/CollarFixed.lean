import SectionConjecture.LogBound.PlaneAnchor.CollarReading
import SectionConjecture.LogBound.PlaneAnchor.OneWaist

/-!
# The fixed subspace for a twist supported in one annulus

All coordinates refer to the same embedded annulus. The choice of
basepoint for a test loop inside it does not matter.
-/

set_option autoImplicit false
namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing

open OAI.NumberTheory.Transcendence Betti
open scoped unitInterval

variable {X A : Type} [TopologicalSpace X] [AddCommGroup A]

/-- Pull a loop back to a parametrizing space using only an embedding. -/
theorem zero_on_range {D : Type} [TopologicalSpace D] (f : C(D, X))
    (hf : Topology.IsEmbedding f) (w : cohom A X 1) (hw : (pull A f).H 1 w = 0)
    {x : X} (p : Path x x) (h : ∀ t, p t ∈ Set.range f) : loopValue p w = 0 := by
  choose u hu using h
  have hc : Continuous u := hf.continuous_iff.mpr
    (show Continuous (f ∘ u) by rw [show f ∘ u = p from funext hu]; exact p.continuous)
  let q : Path (u 0) (u 0) := ⟨⟨u, hc⟩, rfl, hf.injective (show f (u 1) = f (u 0) by rw [hu, hu, p.target, p.source])⟩
  have eq : loopValue (A := A) (q.map f.continuous) = loopValue p := loopValue_congr hu
  rw [← eq, ← loopValue_pull, hw, map_zero]

/-- The class test can be made on any one loop in the annulus whose angle
turns once, while the crossing has its own independent endpoints. -/
theorem collar_fixed (T : C(X, X)) (f : C(I × Circle, X))
    (emb : Topology.IsEmbedding f) (ρ : C(I, ℝ)) (h₀ : ρ 0 = 0) (h₁ : ρ 1 = 1)
    (twist : ∀ (u : I) (z : Circle),
      T (f (u, z)) = f (u, z * Circle.exp (2 * Real.pi * ρ u)))
    (z : C(I, Circle)) (r : Path (f (1, z 1)) (f (0, z 0))) (hr : ∀ t, T (r t) = r t)
    (U V : Set X) (hu : IsOpen U) (hv : IsOpen V)
    (cover : ∀ x, x ∈ U ∨ x ∈ V)
    (inside : U ⊆ Set.range f) (fixed : ∀ x ∈ V, T x = x)
    {b : I × Circle} (p : Path b b)
    (α : C(I, ℝ)) (hα₀ : α 0 = 0) (hα₁ : α 1 = 1)
    (hp : ∀ t, (p t).2 = b.2 * Circle.exp (2 * Real.pi * α t))
    (w : cohom A X 1) :
    (pull A T).H 1 w = w ↔ loopValue (p.map f.continuous) w = 0 := by
  rw [← loopValue_pull, annulus_detect p α hα₀ hα₁ hp]
  refine ⟨crossing_detect T f ρ h₀ h₁ twist z r hr w, fun hw => ?_⟩
  apply loopValue_ext
  intro x q
  rw [loopValue_pull]
  refine loopValue_of_collar (q.map T.continuous) q (Set.range f) w
    (fun _ y => zero_on_range f emb w hw y) (q ⁻¹' U) (q ⁻¹' V)
    (hu.preimage q.continuous) (hv.preimage q.continuous)
    (fun t => cover (q t)) ?_ (fun t ht => fixed (q t) ht)
  intro t ht
  have hq := inside (show q t ∈ U from ht)
  refine ⟨?_, hq⟩
  change T (q t) ∈ Set.range f
  obtain ⟨⟨i, u⟩, h⟩ := hq
  rw [← h, twist]
  exact Set.mem_range_self _

end SectionConjecture.LogBound.PlaneAnchor.Smoothing
