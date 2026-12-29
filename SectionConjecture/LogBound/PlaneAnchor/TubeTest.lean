import SectionConjecture.LogBound.PlaneAnchor.CloseLoops
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Data.Matrix.Mul

/-!
# Reading one class on several carried loops

For trperiod, Lemma `lem:gen`, C2.14–16 of #2721. Extend a central class
once and read its pullback in the marked basis of each nearby fibre.
The resulting test vector may depend on the fibre. It must work for
every loop on that fibre whose projection lies in the chosen tube.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing

open Filter Module
open OAI.NumberTheory.Transcendence Betti
open scoped unitInterval

variable {T K Y Z : Type} [Fintype K] [TopologicalSpace Y] [TopologicalSpace Z]
    {X : T → Type} [∀ t, TopologicalSpace (X t)] {l : Filter T}

/-- At a fixed mark, integrate the class by testing the coordinate vector
against the rational row of a loop. -/
private theorem row_value {D : Type} [TopologicalSpace D]
    (b : Basis K ℚ (cohom ℚ D 1)) (a : cohom ℚ D 1)
    {x : D} (δ : Path x x) (r : K → ℚ) (hr : ∀ i, loopValue δ (b i) = r i) :
    r ⬝ᵥ (fun i => b.repr a i) = loopValue δ a := by
  conv_rhs => rw [← b.sum_repr a]
  simp only [dotProduct, map_sum, loopValue_smul, hr, smul_eq_mul, mul_comm]

/-- No choice of representatives continuous in the parameter is required. -/
theorem tube_test [Tautness] (hy : BettiRegular Y) (hz : BettiRegular Z)
    (e : C(Z, Y)) (he : Topology.IsEmbedding e) (w : cohom ℚ Z 1)
    (f : ∀ t, C(X t, Y)) (b : ∀ t, Basis K ℚ (cohom ℚ (X t) 1))
    (small : ∀ U : Set Y, IsOpen U → (∀ x, e x ∈ U) → ∀ᶠ t in l, ∀ x, f t x ∈ U) :
    ∃ v : T → K → ℚ, ∀ {x : Z} (γ : Path x x) (r : K → ℚ),
      (∀ O : Set (I × Y), IsOpen O → (∀ j, (j, e (γ j)) ∈ O) →
        ∀ᶠ t in l, ∃ (y : X t) (δ : Path y y),
          (∀ j, (j, f t (δ j)) ∈ O) ∧ ∀ i, loopValue δ (b t i) = r i) →
      ∀ᶠ t in l, r ⬝ᵥ v t = loopValue γ w := by
  classical
  obtain ⟨U, ho, g, a, _, tubes⟩ := extend_loop_tube hy hz e he w
  let lift (t : T) (h : ∀ x, f t x ∈ U) : C(X t, U) :=
    ⟨fun x => ⟨f t x, h x⟩, (f t).continuous.subtype_mk h⟩
  let v (t : T) : K → ℚ :=
    if h : ∀ x, f t x ∈ U then
      fun i => (b t).repr ((pull ℚ (lift t h)).H 1 a) i
    else 0
  refine ⟨v, ?_⟩
  intro x γ r carried
  obtain ⟨O, hO, centre, _, agrees⟩ := tubes γ
  filter_upwards [small U ho (fun z => g (Set.mem_range_self z)), carried O hO centre]
    with t ht hδ
  obtain ⟨y, δ, inside, row⟩ := hδ
  dsimp only [v]
  rw [dite_eq_left ht, row_value (b t) _ δ r row, loopValue_pull]
  exact agrees (δ.map (lift t ht).continuous) inside

end SectionConjecture.LogBound.PlaneAnchor.Smoothing
