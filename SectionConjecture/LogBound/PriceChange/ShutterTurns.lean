import SectionConjecture.LogBound.InitialMotions.ShutterLogs
import SectionConjecture.LogBound.PriceChange.LinkWalk

/-!
# Changes of marking on the split and shutter vertices

Trwindow 316–351 and trcal 449–495. The split origin has no root offsets.
Both schedules use this source and the same working vertex. On the extended
schedule the two new changes are read at the prescribed shutter points.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.InitialMotions

noncomputable section

open OAI.NumberTheory.Transcendence
open ScalarSteps Matrix PadicSchanuel Polylogarithm FourierFrames
open TorusPaths TorusActions TorusCovariance
open PriceChange.TerminalBudget

variable {s : Shape} {N n : ℕ} [NeZero N]

omit [NeZero N] in
private theorem lift_eq {x y : s.Q → ℂˣ} (e : x = y) (a : Endpoint N y) (b : Endpoint N x)
    (hz : a.ζ = b.ζ) (hr : ∀ i, a.r i = b.r i) : (e.symm ▸ a : Endpoint N x) = b := by
  subst y
  cases a
  cases b
  rw [Endpoint.mk.injEq]
  exact ⟨hz, funext hr⟩

private theorem lift_offsets {x y : s.Q → ℂˣ} (e : x = y) (a : Endpoint N y) (b : Endpoint N x)
    (hr : ∀ i, a.r i = b.r i) : b.offsets (e.symm ▸ a) = 0 := by
  subst y
  funext i
  apply b.faithful
  apply mul_left_cancel (a := b.r i)
  rw [← b.root a i, hr]
  simp

private theorem origin_turn (X Z : Vertex s N) (arc : Bool) (u : s.Q → ℂ)
    (hu : u = 0)
    (hz : Z = vertex X ∅) (hy : point u = Z.y) :
    let T := vertexTurn Z u hy arc
    T = generatorTurn Z u hy arc ∧
    ((Schedule.roots arc X).ζ = (ScalarSteps.marking N (0 : s.Q → ℂ)).ζ → T = 1) := by
  subst Z
  subst u
  have roots : ∀ i, (Schedule.roots arc (vertex X ∅)).r i =
      (ScalarSteps.marking N (0 : s.Q → ℂ)).r i := by
    intro i
    apply Units.ext
    cases arc <;> simp [Schedule.roots, vertex, marking, ScalarSteps.marking]
  constructor
  · unfold vertexTurn generatorTurn between
    rw [lift_offsets hy _ _ roots]
  · intro hζ
    have e : (Schedule.roots arc (vertex X ∅)).ζ =
        (ScalarSteps.marking N (0 : s.Q → ℂ)).ζ := by
      cases arc <;> exact hζ
    change vertexTurn _ _ _ _ = 1
    rw [vertexTurn, lift_eq hy _ _ e roots, TorusCovariance.same]

/-- At the split end of the walk the prescribed roots are one. Thus
only the change of generator remains, and the turn is trivial whenever
the chosen generator is the analytic one. The deep roots are arbitrary. -/
theorem walk_start_calibration (order : Fin n ≃ s.Q) (X Y : Vertex s N) (u v : s.Q → ℂ)
    (hu : point u = X.y) (hv : point v = Y.y) (arc : Bool) :
    let j := Fin.last (n + 1)
    let T := vertexTurn (walk order X Y j) (walkLog order u v j)
      (walk_point order X Y u v hu hv j) arc
    T = generatorTurn (walk order X Y j) (walkLog order u v j)
        (walk_point order X Y u v hu hv j) arc ∧
      ((Schedule.roots arc X).ζ = (ScalarSteps.marking N (0 : s.Q → ℂ)).ζ → T = 1) := by
  intro j
  have he : walk order X Y j = vertex X ∅ := by
    change walk order X Y (Fin.last n).succ = _
    rw [walk, Fin.cons_succ, visited_last]
  have zero : walkLog order u v j = 0 := by
    change walkLog order u v (Fin.last n).succ = _
    funext a
    simp [walkLog, visited_last]
  exact origin_turn X _ arc _ zero he (walk_point order X Y u v hu hv j)

/-- The extra legs do not change the initial turn, or that at the working point.
Read the two additional turns on the supplied shutter vertices. -/
theorem shutter_turns (order : Fin n ≃ s.Q) (X : Vertex s N) (Y : Option Bool → Vertex s N)
    (u : s.Q → ℂ) (v : Option Bool → s.Q → ℂ)
    (hx : point u = X.y) (hy : ∀ t, point (v t) = (Y t).y) (arc : Bool) :
    let T := fun l => vertexTurn (shutterWalk order X Y l) (shutterLog order u v l)
      (shutter_point order X Y u v hx hy l) arc
    (∀ l : Fin (n + 2), T l.succ.succ = vertexTurn (walk order X (Y none) l)
        (walkLog order u (v none) l) (walk_point order X (Y none) u (v none) hx (hy none) l) arc) ∧
    T 2 = vertexTurn (Y none) (v none) (hy none) arc ∧
    T 1 = vertexTurn (Y (some false)) (v (some false)) (hy (some false)) arc ∧
    T 0 = vertexTurn (Y (some true)) (v (some true)) (hy (some true)) arc :=
  ⟨fun _ => rfl, rfl, rfl, rfl⟩

/-- At the split origin both schedules have exactly the generator term.
The identity criterion uses just the root of unity on the chosen side. -/
theorem shutter_start_calibration (order : Fin n ≃ s.Q) (X : Vertex s N)
    (Y : Option Bool → Vertex s N) (u : s.Q → ℂ) (v : Option Bool → s.Q → ℂ)
    (hx : point u = X.y) (hy : ∀ t, point (v t) = (Y t).y) (arc : Bool) :
    let l := Fin.last (n + 3)
    let T := vertexTurn (shutterWalk order X Y l) (shutterLog order u v l)
      (shutter_point order X Y u v hx hy l) arc
    T = generatorTurn (shutterWalk order X Y l) (shutterLog order u v l)
        (shutter_point order X Y u v hx hy l) arc ∧
      ((Schedule.roots arc X).ζ = (ScalarSteps.marking N (0 : s.Q → ℂ)).ζ → T = 1) :=
  walk_start_calibration order X (Y none) u (v none) hx (hy none) arc

end
end SectionConjecture.LogBound.InitialMotions
