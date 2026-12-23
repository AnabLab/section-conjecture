import SectionConjecture.LogBound.Branches.Graph
import SectionConjecture.LogBound.Branches.Segment

/-!
# An unmarked local branch with prescribed parameters

Proposition 12.1 (`prop:two`). These hypotheses concern separate
equations, one for each root. The conclusion gives a single algebra
map out of the original graph, preserving every algebraic relation.
-/

open OAI.NumberTheory.Transcendence.Arith.Elim
open MvPolynomial

namespace SectionConjecture.LogBound.Branches

noncomputable section

/-- Separate simple-root witnesses. Keep the field structure explicit
when instantiating this at the completed algebraic closure. -/
def Equations {K ι κ : Type} [Field K] [Norm K] (a : ι → K) (w : κ → K) (r : ℝ) : Prop :=
  ∀ j, ∃ P : MvPolynomial (Option ι) ℤ, (atTuple a P).IsRoot (w j) ∧
    r < ‖(atTuple a P).derivative.eval (w j)‖

variable {E K ι κ : Type} [Field E] [NormedField K] [Algebra E K]
  [IsUltrametricDist K] [CompleteSpace K]

theorem lift {a z : ι → K} {w : κ → K} {r : ℝ}
    (ha : AlgebraicIndependent E a) (ua : ∀ i, ‖a i‖ ≤ 1) (uw : ∀ j, ‖w j‖ ≤ 1)
    (hr : 0 ≤ r) (hu : r ≤ 1) (hz : ∀ i, ‖z i - a i‖ ≤ r * r)
    (roots : Equations a w r) :
    ∃ u : Algebra.adjoin E (Set.range a ∪ Set.range w) →ₐ[E] K,
      (∀ i h, u ⟨a i, h⟩ = z i) ∧ ∀ j h, ‖u ⟨w j, h⟩ - w j‖ ≤ r := by
  unfold Equations at roots
  choose P hp hd using roots
  choose y ey hy eq using fun j => lift_one ua (uw j) hr hu hz (P j) (hp j) (hd j)
  let : Algebra E (Disk K) := ((algebraMap K (Disk K)).comp (algebraMap E K)).toAlgebra
  have : IsScalarTower E K (Disk K) := .of_algebraMap_eq' rfl
  have : IsDomain (Disk K) := domain K
  have alg (j) : ∃ Q : MvPolynomial (Option ι) ℤ,
      atTuple a Q ≠ 0 ∧ aeval (snoc (line a z) (y j)) Q = 0 := by
    refine ⟨P j, fun h => ?_, eq j⟩
    have h' := hr.trans_lt (hd j)
    simp [h] at h'
  obtain ⟨u, hx, hw⟩ := graph (start.restrictScalars E) (finish.restrictScalars E)
    (starts a z) ey ha alg
  exact ⟨u, fun i h => (hx i h).trans (ends a z i), fun j h => by rw [hw]; exact hy j⟩

end
end SectionConjecture.LogBound.Branches
