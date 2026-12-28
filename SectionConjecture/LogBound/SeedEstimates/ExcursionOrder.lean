import SectionConjecture.LogBound.SeedEstimates.ReferencePatches
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.HyperbolicMarks

/-!
# Reading the excursions in one common order

Trmark 164–182. The first point of each excursion is shared, including
when the word returns to it between auxiliary stops. Use one lift of
each outgoing route for both directions of traversal. This fixes all
transported notes and the two ends of the lifted word simultaneously.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds ShearCalibration
open scoped UpperHalfPlane

variable {I Z : Type} {n : ℕ}

/-- The shared origin is represented once, by `none`. All other
vertices are indexed by the excursion and the incoming step. -/
abbrev StopIndex (d : I → ℕ) := Option (Σ i, Fin (d i))

def stopIndex (d : I → ℕ) (i : I) : Fin (d i + 1) → StopIndex d :=
  Fin.cases none (fun j => some ⟨i, j⟩)

/-- The discrete order of the issued wire. Each insertion is at the
tip of the excursion for that column, and each edge uses an existing
step, traversed either way. Only the lengths enter this choice. -/
structure ExcursionOrder (d : I → ℕ) (n : ℕ) where
  atStep : Fin (n + 1) → StopIndex d
  pos : I ↪ Fin n
  long : 2 ≤ n
  start : atStep 0 = none
  finish : atStep (Fin.last n) = none
  tip (i : I) : atStep (pos i).succ = stopIndex d i (Fin.last (d i))
  leg (j : Fin n) : ∃ (i : I) (k : Fin (d i)),
    (atStep j.castSucc = stopIndex d i k.castSucc ∧ atStep j.succ = stopIndex d i k.succ) ∨
    (atStep j.castSucc = stopIndex d i k.succ ∧ atStep j.succ = stopIndex d i k.castSucc)

namespace ExcursionOrder

variable {d : I → ℕ}

def read {X : Type} (x : X) (f : ∀ i, Fin (d i + 1) → X) : StopIndex d → X
  | none => x
  | some ⟨i, j⟩ => f i j.succ

theorem read_stop {X : Type} (x : X) (f : ∀ i, Fin (d i + 1) → X)
    (start : ∀ i, f i 0 = x) (i : I) (j : Fin (d i + 1)) :
    read x f (stopIndex d i j) = f i j := by
  cases j using Fin.cases
  · exact (start i).symm
  · rfl

variable {T : Type} [TopologicalSpace T] {P : MarkedLines T} {t : T}
    [Fintype I] [DecidableEq I] {B : Bell P I} {c : ShearRoutes B Z}
    (o : ExcursionOrder (fun i => (c.line i).n) n)

theorem inside (i : I) : (o.pos i).succ ≠ Fin.last n := by
  intro e
  have h := o.tip i
  rw [e, o.finish] at h
  have pos := (c.line i).pos
  have aux (d : I → ℕ) (i : I) (j : Fin (d i + 1))
      (eq : none = stopIndex d i j) : j = 0 := by
    cases j using Fin.cases
    · rfl
    · cases eq
  have e' := congrArg Fin.val (aux _ _ _ h)
  simp only [Fin.val_last, Fin.val_zero] at e'
  exact (Nat.ne_of_gt pos) e'

/-- The coordinate used at a fixed interior vertex, including a
constant return to the common reference point. -/
def coord (a u : ℂ) (f : Z → ℂ) (j : Fin (n + 1)) : ℂ :=
  read (d := fun i => (c.line i).n) a
    (fun i k => Stop.read f a u ((c.line i).stop k)) (o.atStep j)

/-- The very same marked runs furnish the lifted vertices, their
coordinates, the two directions of each disk and the integral columns. -/
theorem lift (s : HyperbolicMarking P t) (f : Z → ℂ)
    (h : c.Sings f s.atMark) :
    ∃ v : Fin (n + 1) → ℍ, v 0 = s.start ∧ v (Fin.last n) = s.start ∧
      (∀ j, (s.p (v j)).val = o.coord (P.z s.atMark) (P.aux (P.base s.atMark)) f j) ∧
      (∀ j : Fin n, Jump s.p (v j.castSucc) (v j.succ) ∨ Jump s.p (v j.succ) (v j.castSucc)) ∧
      ∀ i, s.loft.mark (v (o.pos i).succ) ∈ P.landing ∧
        B.note (c.name i) (s.loft.mark (v (o.pos i).succ)) = c.mat.col i := by
  choose r hr note using h
  choose u start mark step using fun i => s.loft.lift_run s.fleet.cover
    (show s.loft.mark s.start = s.atMark from rfl) (r i) (hr i)
  let V := read (d := fun i => (c.line i).n) s.start u
  have stop := read_stop (d := fun i => (c.line i).n) s.start u start
  refine ⟨V ∘ o.atStep, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Function.comp_apply, o.start]; rfl
  · rw [Function.comp_apply, o.finish]; rfl
  · intro j
    simp only [coord, Function.comp_apply, V]
    cases o.atStep j with
    | none => exact (s.loft.coord _).symm
    | some a =>
      obtain ⟨i, k⟩ := a
      simp only [read, ← s.loft.coord, mark, (r i).coord]
  · intro j
    obtain ⟨i, k, e⟩ := o.leg j
    simp only [Function.comp_apply, V]
    rcases e with ⟨a, b⟩ | ⟨a, b⟩
    · rw [a, b, stop, stop]
      exact .inl (jump_of (step i k))
    · rw [a, b, stop, stop]
      exact .inr (jump_of (step i k))
  · intro i
    simp only [Function.comp_apply, V, o.tip, stop, mark]
    exact ⟨(r i).lands, note i⟩

end ExcursionOrder
end

end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire
