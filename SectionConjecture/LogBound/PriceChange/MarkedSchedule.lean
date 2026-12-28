import SectionConjecture.LogBound.PriceChange.TerminalModes
import SectionConjecture.LogBound.ScalarSteps.MarkedStep

/-!
# Reading a finite list of marked scalar steps on one day

Pojunction 146–193 and trcal 449–478. Read the tags in physical
register order, with the newest step first. At a retained day use
both prescribed markings at every vertex, including the junctions.
The stationary routes are arranged separately on the two sides.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange.TerminalBudget.Schedule

noncomputable section

open Filter OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit HodgeBounds.DiagramBounds PriceBounds ScalarSteps
open PadicSchanuel FourierFrames Polylogarithm TorusPaths TorusActions TorusCovariance

attribute [local instance] Run.fin Run.dec

variable {s : Shape} {n : ℕ} [NeZero n] {μ : AbsoluteValue ℂ ℝ} {E : Type} {m : ℕ}

/-- Conditions on one step independent of the two systems of roots. -/
structure Admissible (μ : AbsoluteValue ℂ ℝ) (x z : Vertex s n) (a : s.Q) (d : s.Code) : Prop where
  fixed : ∀ j, j ≠ a → x.y j = z.y j
  left : Small μ d a x.y
  right : Small μ d a z.y

/-- Form the actual ordered path, with the same tag on both sides
of each step. The vertices are numbered as in `Schedule.gate_dist`. -/
def ofSteps (D : ℕ) : {m : ℕ} → (z : Fin (m + 2) → Vertex s n) →
    (a : Fin (m + 1) → s.Q) → (d : Fin (m + 1) → s.Code) →
    (∀ j, Admissible μ (z j.succ) (z j.castSucc) (a j) (d j)) → (Fin (m + 1) → E) →
    Σ q : Ordered μ (z (Fin.last (m + 1))) (z 0), Schedule E D q m
  | 0, z, a, d, h, t =>
    ⟨Ordered.step .start (z 0) (a 0) (d 0) D (h 0).fixed (h 0).left (h 0).right, .first (t 0)⟩
  | _ + 1, z, a, d, h, t =>
    let q := ofSteps D (Fin.tail z) (Fin.tail a) (Fin.tail d) (fun j => h j.succ) (Fin.tail t)
    ⟨q.1.step (z 0) (a 0) (d 0) D (h 0).fixed (h 0).left (h 0).right, .next q.2 (t 0)⟩

variable (z : Fin (m + 2) → Vertex s n) (a : Fin (m + 1) → s.Q) (d : Fin (m + 1) → s.Code)
    (h : ∀ j, Admissible μ (z j.succ) (z j.castSucc) (a j) (d j)) (t : Fin (m + 1) → E)

omit [NeZero n] in
/-- The tag list, hence the physical gate, is unchanged by the reading. -/
theorem ofSteps_tags (D : ℕ) : (ofSteps D z a d h t).2.tags = t := by
  induction m with
  | zero => exact funext fun j => by fin_cases j; rfl
  | succ m ih =>
    have e := ih (Fin.tail z) (Fin.tail a) (Fin.tail d) (fun j => h j.succ) (Fin.tail t)
    exact (congrArg (fun w : Fin (m + 1) → E => Fin.cons (α := fun _ => E) (t 0) w) e).trans
      (Fin.cons_self_tail t)

variable {k : ℝ} (c : GateScale k) {L : ℕ} (orders : SharedOrders k L) (r i : ℕ)
    (Y : ThermalReg c.pod.W.thermalScale) (p : Action s n Y)

local notation "width₀" => Calendar.width orders r i

variable (g : E →
    ((transportModes c orders r 0).post ◇ Y ⇝ (transportModes c orders r 0).post ◇ Y))
    (arc : Bool)

/-- Use the prescribed roots at both ends of a step. -/
def roots (b : Bool) (x : Vertex s n) : Endpoint n x.y := if b then x.second else x.first

/-- The gate on the chosen side agrees with the path for the same
two sets of markings. The per-step identity allows every route. -/
theorem ofSteps_marked
    (read : ∀ j : Fin (m + 1), ∀ A : Route n (a j) (z j.succ).y (z j.castSucc).y,
      evalGL i (g (t j)) = A.port (p i) μ (d j) width₀
        (roots arc (z j.succ)) (roots arc (z j.castSucc))) :
    Marked c orders r i Y (p i) g arc (ofSteps width₀ z a d h t).2 := by
  induction m
  case' succ m ih =>
    refine ⟨ih (Fin.tail z) (Fin.tail a) (Fin.tail d) (fun j => h j.succ) (Fin.tail t)
      (fun j => read j.succ), ?_⟩
  all_goals
    cases arc
    · exact congrArg Units.val (read 0 (Route.arrange (z (Fin.succ 0)).first
        (z 0).first (h 0).fixed))
    · exact congrArg Units.val (read 0 (Route.arrange (z (Fin.succ 0)).second
        (z 0).second (h 0).fixed))

variable (x : Fin (m + 2) → ℕ → s.Q → ℂ)
    (b : ∀ j i, Endpoint n (point (x j i))) (w : ∀ j i, Endpoint n (point (x j i)))

/-- The two prescribed markings over the point of a logarithmic lift. -/
def vertex (i : ℕ) (j : Fin (m + 2)) : Vertex s n := ⟨point (x j i), b j i, w j i⟩

/-- Intersect the events of `PriceChange.scaled_marked_transport`
over the finite list. On this one event the entire physical gate
has the prescribed ordered product, at the same width and using
the same gates as the displacement estimate. -/
theorem eventually_ordered
    (read : ∀ j : Fin (m + 1), ∀ᶠ i in c.pod.W.thermalScale.U,
      EqOutside (a j) (x j.succ i) (x j.castSucc i) ∧
      Small μ (d j) (a j) (point (x j.succ i)) ∧
      Small μ (d j) (a j) (point (x j.castSucc i)) ∧
      ∀ A : Route n (a j) (point (x j.succ i)) (point (x j.castSucc i)),
        evalGL i (g (t j)) = A.port (p i) μ (d j) (Calendar.width orders r i)
          (roots arc (vertex x b w i j.succ)) (roots arc (vertex x b w i j.castSucc))) :
    ∀ᶠ i in c.pod.W.thermalScale.U,
      ∃ h : ∀ j : Fin (m + 1),
        Admissible μ (vertex x b w i j.succ) (vertex x b w i j.castSucc) (a j) (d j),
        let pair := ofSteps (Calendar.width orders r i) (vertex x b w i) a d h t
        let e := labels c orders r i (p i) pair.2
        Marked c orders r i Y (p i) g arc pair.2 ∧
        (gate c orders r Y g t).mat i = Matrix.reindex e e
          (if arc then (pair.1.products (p i)).arc.val
           else (pair.1.products (p i)).common.val) := by
  filter_upwards [eventually_all.mpr read] with i hi
  have good (j : Fin (m + 1)) :
      Admissible μ (vertex x b w i j.succ) (vertex x b w i j.castSucc) (a j) (d j) := by
    refine ⟨?_, (hi j).2.1, (hi j).2.2.1⟩
    intro l hl
    apply Units.ext
    exact congrArg spin ((hi j).1 l hl)
  have marked := ofSteps_marked (vertex x b w i) a d good t c orders r i Y p g arc
    (fun j => (hi j).2.2.2)
  refine ⟨good, marked, ?_⟩
  have eq := gate_mat c orders r i Y (p i) g _ marked
  rw [ofSteps_tags] at eq
  exact eq

end
end SectionConjecture.LogBound.PriceChange.TerminalBudget.Schedule
