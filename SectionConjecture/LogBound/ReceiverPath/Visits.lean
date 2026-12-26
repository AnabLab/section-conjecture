import SectionConjecture.LogBound.InitialMotions.Ordered
import SectionConjecture.LogBound.EndpointFlags.ScalarToward

/-!
# The order of the pure visits

Proof-OrdinaryRun §9.2. Store each prefix with the last
visit first, in the convention of the ordered comparison.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.ReceiverPath

noncomputable section

open OAI.NumberTheory.Transcendence.PadicSchanuel Polylogarithm
open TorusActions TorusCovariance InitialMotions EndpointFlags
open scoped Classical

variable {S : Shape} {q N : ℕ} (e : Fin q ≃ S.Q)

/-- The list of the first j coordinates in reverse order. -/
def visits : ℕ → List S.Q
  | 0 => []
  | j + 1 => if hj : j < q then e ⟨j, hj⟩ :: visits j else visits j

theorem visits_succ {j : ℕ} (hj : j < q) :
    visits e (j + 1) = e ⟨j, hj⟩ :: visits e j := by
  rw [visits, dite_eq_left hj]

theorem mem_visits (j : ℕ) (a : S.Q) :
    a ∈ (visits e j).toFinset ↔ (e.symm a).val < j := by
  induction j with
  | zero => simp [visits]
  | succ j ih =>
    by_cases hj : j < q
    · have ha : a = e ⟨j, hj⟩ ↔ (e.symm a).val = j := by
        rw [← e.symm_apply_eq, Fin.ext_iff]
      rw [visits_succ e hj, List.toFinset_cons, Finset.mem_insert, ih, ha]
      omega
    · rw [visits, dite_eq_right hj, ih]
      omega

theorem fresh (k : Fin q) : e k ∉ (visits e k.val).toFinset := by
  rw [mem_visits]
  simp

theorem visits_all : (visits e q).toFinset = Finset.univ := by
  ext i
  rw [mem_visits]
  simp

/-- Prefixes used for the two markings extend by the marked coordinate,
including when its final value is itself one. -/
theorem insert_vertex (x : Vertex S N) (s : Finset S.Q) (i : S.Q) :
    (vertex x s).update i (x.y i) (x.first.r i) (x.second.r i)
      (x.first.power i) (x.second.power i) = vertex x (insert i s) := by
  refine Vertex.ext' ?_ rfl rfl ?_ ?_ <;> funext j <;>
    by_cases h : j = i <;> simp [Vertex.update, vertex, InitialMotions.marking, partialValue, h]

end
end SectionConjecture.LogBound.ReceiverPath
