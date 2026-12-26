import SectionConjecture.LogBound.ReceiverPath.Visits

/-!
# Both markings of each visited prefix

Proof-OrdinaryRun §§9.2–9.3. The ramp receives the two deep
roots on its visit. All other visits use their terminal roots.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.ReceiverPath

noncomputable section

open OAI.NumberTheory.Transcendence.PadicSchanuel Polylogarithm
open TorusActions TorusCovariance InitialMotions EndpointFlags
open scoped Classical

variable {S : Shape} {q N : ℕ} (e : Fin q ≃ S.Q)
open ScalarStep
variable {y : S.Q → ℂˣ} (P Q : Endpoint N y) (a : S.Q) (u r t : ℂˣ)
  (hr : r ^ N = u) (ht : t ^ N = u) (c : S.Code) (D : ℕ+)

/-- Source vertex of the shared ramp. -/
def before : Vertex S N :=
  Vertex.update ⟨y, P, Q⟩ a u r t hr ht

/-- Every visit is an assignment from the same vertex. -/
theorem assignment {j : ℕ} (hj : j < q) :
    let x := before P Q a u r t hr ht
    toward e P Q a u r t hr ht c D j = assign x.first x.second (e ⟨j, hj⟩) 0 1 := by
  rw [toward_lt_w e P Q a u r t hr ht c D hj]
  by_cases h : e ⟨j, hj⟩ = a
  · simp [h, assign, before, Vertex.update]
  · simp [h, assign, before, Vertex.update]

/-- Equality as vertices keeps both markings and both generators. -/
theorem path_visits {ζ : ℂˣ} (hζ : IsPrimitiveRoot ζ N)
    (hP : P.ζ = ζ) (hQ : Q.ζ = ζ) {j : ℕ} (hj : j ≤ q) :
    path ζ hζ (toward e P Q a u r t hr ht c D) j =
      vertex (before P Q a u r t hr ht) (visits e j).toFinset := by
  induction j with
  | zero =>
    refine Vertex.ext' ?_ hP.symm hQ.symm ?_ ?_ <;>
      funext i <;> simp [Vertex.ones, visits, vertex, InitialMotions.marking, partialValue]
  | succ j ih =>
    rw [path_succ, ih (Nat.le_of_succ_le hj), assignment e P Q a u r t hr ht c D hj,
      visits_succ e hj, List.toFinset_cons]
    exact insert_vertex _ _ _

/-- The two pre-ramp markings survive the full list of visits. -/
theorem path_before {ζ : ℂˣ} (hζ : IsPrimitiveRoot ζ N)
    (hP : P.ζ = ζ) (hQ : Q.ζ = ζ) :
    path ζ hζ (toward e P Q a u r t hr ht c D) q = before P Q a u r t hr ht := by
  rw [path_visits e P Q a u r t hr ht c D hζ hP hQ le_rfl, visits_all, finish_vertex]

end
end SectionConjecture.LogBound.ReceiverPath
