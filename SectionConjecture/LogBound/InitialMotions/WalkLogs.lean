import SectionConjecture.LogBound.InitialMotions.Ordered
import SectionConjecture.LogBound.PriceChange.MarkedSchedule

/-!
# Vertices of an ordinary day

Pojunction 146–164, trwindow 316–335. The last step is the ramp.
The earlier steps introduce the coordinates of its deep endpoint,
each once. Use the two endpoint markings of that same point and keep
the chosen logarithm on every stationary coordinate.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.InitialMotions

noncomputable section

open OAI.NumberTheory.Transcendence.PadicSchanuel Polylogarithm
open ScalarSteps ScalarGates TorusActions TorusCovariance PriceChange.TerminalBudget

variable {S : Shape} {n d : ℕ} (order : Fin d ≃ S.Q)

/-- The physical gate stores the newest step first. A prefix of
the walk therefore comprises the coordinates at the higher indices. -/
def visited (j : Fin (d + 1)) : Finset S.Q :=
  Finset.univ.filter fun a => j.val ≤ (order.symm a).val

theorem visited_zero : visited order 0 = Finset.univ := by
  ext a
  simp [visited]

theorem visited_last : visited order (Fin.last d) = ∅ := by
  ext a
  simp [visited, (order.symm a).isLt]

theorem visited_fresh (j : Fin d) : order j ∉ visited order j.succ := by
  simp [visited]

theorem visited_insert (j : Fin d) :
    visited order j.castSucc = insert (order j) (visited order j.succ) := by
  ext a
  simp only [visited, Finset.mem_filter, Finset.mem_univ, true_and,
    Fin.val_castSucc, Fin.val_succ, Finset.mem_insert]
  have h : a = order j ↔ j.val = (order.symm a).val := by
    rw [← Fin.ext_iff, Equiv.eq_symm_apply, eq_comm]
  rw [h]
  omega

variable (start stop : Vertex S n)

/-- Include the origin, the junction and the end of the ramp. -/
def walk : Fin (d + 2) → Vertex S n :=
  Fin.cons stop fun j => vertex start (visited order j)

theorem walk_ramp :
    walk order start stop (Fin.succ 0) = start ∧ walk order start stop 0 = stop := by
  simp [walk, visited_zero, finish_vertex]

theorem walk_pure (j : Fin d) :
    walk order start stop j.succ.succ = vertex start (visited order j.succ) ∧
    walk order start stop j.succ.castSucc =
      vertex start (insert (order j) (visited order j.succ)) := by
  change _ ∧ walk order start stop j.castSucc.succ = _
  simp only [walk, Fin.cons_succ, visited_insert, and_self]

variable (x y : S.Q → ℂ) (a : S.Q)

/-- Re-use the logarithms of the deep point, starting at zero. -/
def walkLog : Fin (d + 2) → S.Q → ℂ :=
  Fin.cons y fun j i => if i ∈ visited order j then x i else 0

theorem walk_fixed (h : EqOutside a x y) (j : Fin (d + 1)) :
    EqOutside (Fin.cons (α := fun _ => S.Q) a order j)
      (walkLog order x y j.succ) (walkLog order x y j.castSucc) := by
  cases j using Fin.cases with
  | zero =>
    simpa [walkLog, visited_zero] using h
  | succ j =>
    change EqOutside (Fin.cons (α := fun _ => S.Q) a order j.succ)
      (walkLog order x y j.succ.succ) (walkLog order x y j.castSucc.succ)
    simp only [walkLog, Fin.cons_succ, visited_insert]
    intro i hi
    simp [hi]

theorem walk_point (hx : point x = start.y) (hy : point y = stop.y) (j : Fin (d + 2)) :
    point (walkLog order x y j) = (walk order start stop j).y := by
  cases j using Fin.cases with
  | zero => simpa [walkLog, walk] using hy
  | succ j =>
    simp only [walkLog, walk, Fin.cons_succ]
    funext i
    by_cases h : i ∈ visited order j
    · simpa [vertex, partialValue, h, point] using congrFun hx i
    · apply Units.ext
      simp [vertex, partialValue, point, h]

private theorem lift_markings (v : Vertex S n) (x : S.Q → ℂ) (h : point x = v.y) :
    ∃ b w : Endpoint n (point x), (⟨point x, b, w⟩ : Vertex S n) = v := by
  cases v with
  | mk f b w =>
    change point x = f at h
    subst f
    exact ⟨b, w, rfl⟩

/-- Both systems of markings on all days, for the logarithmic lifts
used in the scalar transport. -/
theorem walk_markings (X Y : ℕ → Vertex S n) (u v : ℕ → S.Q → ℂ)
    (hu : ∀ i, point (u i) = (X i).y) (hv : ∀ i, point (v i) = (Y i).y) :
    let l := fun j i => walkLog order (u i) (v i) j
    ∃ b w : ∀ j i, Endpoint n (point (l j i)),
      ∀ i, Schedule.vertex l b w i = walk order (X i) (Y i) := by
  intro l
  classical
  choose b w h using fun j i => lift_markings (walk order (X i) (Y i) j)
    (l j i) (walk_point order (X i) (Y i) (u i) (v i) (hu i) (hv i) j)
  exact ⟨b, w, fun i => funext fun j => h j i⟩

end
end SectionConjecture.LogBound.InitialMotions
