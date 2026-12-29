import SectionConjecture.LogBound.InitialMotions.WalkLimits

/-!
# The ordered scalar walk with its two shutter legs

Trwindow 316–351 and pojunction 174–189. Store the last shutter at
index zero. Each earlier vertex retains its two prescribed markings,
including the junction between the ramp and the first shutter step.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.InitialMotions

open Filter Topology OAI.NumberTheory.Transcendence.PadicSchanuel Polylogarithm
open ScalarSteps ScalarGates TorusActions TorusCovariance PriceChange.TerminalBudget

variable {s : Shape} {N n : ℕ} (order : Fin n ≃ s.Q)

/-- Store the two shutter vertices ahead of the pure and ramp walk. -/
def shutterWalk (X : Vertex s N) (Y : Option Bool → Vertex s N) : Fin (n + 4) → Vertex s N :=
  Fin.cons (Y (some true)) (Fin.cons (Y (some false)) (walk order X (Y none)))

/-- Use the same logarithms for the ramp endpoint and the first switch. -/
def shutterLog (u : s.Q → ℂ) (v : Option Bool → s.Q → ℂ) : Fin (n + 4) → s.Q → ℂ :=
  Fin.cons (v (some true)) (Fin.cons (v (some false)) (walkLog order u (v none)))

/-- The extra steps both act on the shutter coordinate. -/
def shutterAxes (a b : s.Q) : Fin (n + 3) → s.Q :=
  Fin.cons b (Fin.cons b (Fin.cons a order))

/-- Consecutive logarithms agree away from the active coordinate, including
the two changes at the shutter. -/
theorem shutter_fixed {a b : s.Q} {u : s.Q → ℂ} {v : Option Bool → s.Q → ℂ}
    (h : EqOutside a u (v none))
    (first : EqOutside b (v none) (v (some false)))
    (last : EqOutside b (v (some false)) (v (some true))) (l : Fin (n + 3)) :
    EqOutside (shutterAxes order a b l)
      (shutterLog order u v l.succ) (shutterLog order u v l.castSucc) := by
  cases l using Fin.cases with
  | zero => exact last
  | succ l =>
    cases l using Fin.cases with
    | zero => exact first
    | succ l => exact walk_fixed order u (v none) a h l

/-- Convergence at the four supplied points gives convergence at every vertex. -/
theorem shutter_tendsto {ι : Type} {f : Filter ι} {x : ι → s.Q → ℂ}
    {y : ι → Option Bool → s.Q → ℂ} {u : s.Q → ℂ} {v : Option Bool → s.Q → ℂ}
    (hx : Tendsto x f (𝓝 u)) (hy : ∀ t, Tendsto (fun i => y i t) f (𝓝 (v t)))
    (l : Fin (n + 4)) :
    Tendsto (fun i => shutterLog order (x i) (y i) l) f (𝓝 (shutterLog order u v l)) := by
  cases l using Fin.cases with
  | zero => exact hy (some true)
  | succ l =>
    cases l using Fin.cases with
    | zero => exact hy (some false)
    | succ l => exact walk_tendsto order hx (hy none) l

/-- The logarithms map to the prescribed torus points of the extended walk. -/
theorem shutter_point (X : Vertex s N) (Y : Option Bool → Vertex s N) (u : s.Q → ℂ)
    (v : Option Bool → s.Q → ℂ) (hx : point u = X.y) (hy : ∀ t, point (v t) = (Y t).y)
    (l : Fin (n + 4)) :
    point (shutterLog order u v l) = (shutterWalk order X Y l).y := by
  cases l using Fin.cases with
  | zero => exact hy (some true)
  | succ l =>
    cases l using Fin.cases with
    | zero => exact hy (some false)
    | succ l => exact walk_point order X (Y none) u (v none) hx (hy none) l

private theorem as_vertex (Z : Vertex s N) (t : s.Q → ℂ) (h : point t = Z.y) :
    (⟨point t, h.symm ▸ Z.first, h.symm ▸ Z.second⟩ : Vertex s N) = Z := by
  cases Z with
  | mk y b r =>
    change point t = y at h
    subst y
    rfl

/-- All daily logarithms lift to the prescribed pair of markings
on the entire walk. Each lift also works on the ordinary prefix. -/
theorem shutter_markings (X : ℕ → Vertex s N) (Y : ℕ → Option Bool → Vertex s N)
    (u : ℕ → s.Q → ℂ) (v : ℕ → Option Bool → s.Q → ℂ)
    (hx : ∀ i, point (u i) = (X i).y) (hy : ∀ i t, point (v i t) = (Y i t).y) :
    let l := fun j i => shutterLog order (u i) (v i) j
    ∃ b r : ∀ j i, Endpoint N (point (l j i)),
      (∀ i, Schedule.vertex l b r i = shutterWalk order (X i) (Y i)) ∧
      (∀ i j, Schedule.vertex l b r i (Fin.succ (Fin.succ j)) =
        walk order (X i) (Y i none) j) := by
  intro l
  let z (j i) := shutterWalk order (X i) (Y i) j
  have e (j i) : point (l j i) = (z j i).y :=
    shutter_point order (X i) (Y i) (u i) (v i) (hx i) (hy i) j
  refine ⟨fun j i => (e j i).symm ▸ (z j i).first,
    fun j i => (e j i).symm ▸ (z j i).second, ?_, ?_⟩
  · intro i
    exact funext fun j => as_vertex _ _ (e j i)
  · intro i j
    exact as_vertex _ _ (e j.succ.succ i)

end SectionConjecture.LogBound.InitialMotions
