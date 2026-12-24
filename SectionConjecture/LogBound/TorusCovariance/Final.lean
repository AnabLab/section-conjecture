import SectionConjecture.LogBound.TorusCovariance.Modes
import SectionConjecture.LogBound.TorusCovariance.Dual
import Mathlib.Analysis.Fourier.FiniteAbelian.Orthogonality

/-!
# The scalar identity on the actual character labels

Appendix `sec:junction`, finite-place part. Use the one endpoint
wire change both forwards on inputs and contragrediently on labels.
-/

namespace SectionConjecture.LogBound.TorusCovariance

noncomputable section

open OAI.LinearAlgebra.Matrix (permuteJets)
open OAI.Analysis.Fourier OAI.NumberTheory.Transcendence.PadicSchanuel
open Polylogarithm FourierFrames Matrix
open Equiv (Perm)
open PowerSeries

open JointFlags TorusActions

variable {s : Shape} {n : ℕ} (I : Type)

open scoped Classical
attribute [local instance] Run.fin Run.dec

variable [NeZero n] [Fintype I] {v : AbsoluteValue ℂ ℝ} {o x : Vertex s n}

/-- On the same normalized wire map acting on labels, the D block
changes by the path action on the torus. -/
theorem last_input {r : ℕ} (e : s.Y ≃ Fin r) (u : s.Wire → ZMod n) :
    read s e (block ((between x.first x.second).val *ᵥ u)) =
      x.χ.val ^ s.D • MvPolynomial.aeval
        ((Endpoint.onPath s e x.first).coords (Endpoint.onPath s e x.second)) (read s e (block u)) := by
  rw [between, column, block, TorusActions.project]
  exact Endpoint.same s e x.first x.second (block u)

/-- The finite-place conclusion of Proposition `prop:scajunction`.
The operator is the contragredient of the wire change that acts on
the torus polynomials in `last_input`. It acts as the identity on all
mode indices, before any limit. -/
theorem matched (q : Ordered v o x) (hv : Radicals.Tame n v) (h : o.first = o.second) :
    let t := q.products (dual I s n)
    let g := between x.first x.second
    t.arc = matrix (t.act g) * t.common ∧
      ∃ (M : Type) (e : t.labels ≃ M × Labels (s.Wire → ZMod n) I),
        ∀ j, (e (t.act g j)).1 = (e j).1 ∧
          ∀ i u, (e (t.act g j)).2 i (g.val *ᵥ u) = (e j).2 i u := by
  obtain ⟨M, e, he⟩ := q.modes (dual I s n)
  refine ⟨q.identity (dual I s n) hv h, M, e, ?_⟩
  intro j
  rw [he]
  exact ⟨rfl, fun i u => pairing I _ _ i u⟩

end
end SectionConjecture.LogBound.TorusCovariance
