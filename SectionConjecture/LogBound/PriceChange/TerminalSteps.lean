import SectionConjecture.LogBound.PriceChange.ScheduledFare
import SectionConjecture.LogBound.ScalarGates.TimeCost

/-!
# Paying the chronological list before choosing the reading port

Trchoice 65–107 and Proof-InternalSpecialization §8. Reordering the list of
costs to separate the pure transports keeps the gates in their original order.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange.TerminalBudget

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds VolumeComparison Puiseux Arith
open PadicSchanuel FourierFrames Polylogarithm TorusActions TorusCovariance ScalarGates
open Schanuel Presentation Circuit HodgeBounds.DiagramBounds PriceBounds ScalarSteps
open Equiv (Perm)

variable {J K X : Type} [Field K] [NumberField K] {e : J → ℕ+}

/-- The sum of the individual time certificates. -/
theorem time_steps {p : Nat.Primes} {σ : K →+* completedAt (some p)}
    {t : J} {D : ℕ} (L : List (GrowthBudget K e × ℝ × ℝ))
    (hl : ∀ a ∈ L, TimeCost σ t D a.2.1 a.2.2 a.1) :
    TimeCost σ t D (L.map (fun a => a.2.1)).sum (L.map (fun a => a.2.2)).sum
      ((L.map Prod.fst).foldr GrowthBudget.merge 0) := by
  induction L with
  | nil =>
    simp only [List.map_nil, List.sum_nil, List.foldr_nil]
    exact ⟨fun _ _ => rfl, rfl, by simp, by simp⟩
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons, List.foldr_cons]
    exact (hl a List.mem_cons_self).merge (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))

/-- Regular steps leave the original ramp pole unchanged. -/
theorem ramp_steps (r : GrowthBudget K e) (L : List (GrowthBudget K e))
    (hl : ∀ a ∈ L, a.m = 0) :
    (r.merge (L.foldr GrowthBudget.merge 0)).m = r.m := by
  have h : (L.foldr GrowthBudget.merge 0).m = 0 := by
    induction L with
    | nil => rfl
    | cons a L ih =>
      rw [List.foldr_cons, GrowthBudget.merge_m, hl a List.mem_cons_self,
        ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)), zero_add]
  rw [GrowthBudget.merge_m, h, add_zero]

variable [Fintype X] [DecidableEq X] {s : Shape} {n : ℕ} [NeZero n]
    {μ : AbsoluteValue ℂ ℝ} {o x : Vertex s n} (pc : GL s.Wire (ZMod n) →* Perm X)

attribute [local instance] Run.fin Run.dec

/-- Split the costs at arbitrary positions. The compiled unit has not
been reordered. Apply `ramp_steps` and `time_steps` to the two sublists. -/
theorem Path.split_cost (q : Ordered μ o x) (a : Path.Parts X K e q)
    (r : GrowthBudget K e) (L T : List (GrowthBudget K e))
    (h : (Path.costs q a).Perm (r :: (L ++ T))) :
    (Path.compile pc q a).cost = (r.merge (L.foldr GrowthBudget.merge 0)).merge
      (T.foldr GrowthBudget.merge 0) := by
  let : LeftCommutative (GrowthBudget.merge : GrowthBudget K e → _ → _) :=
    ⟨fun x y z => by
      rw [← GrowthBudget.merge_assoc, GrowthBudget.merge_comm x y, GrowthBudget.merge_assoc]⟩
  have app (U : List (GrowthBudget K e)) :
      (U ++ T).foldr GrowthBudget.merge 0 =
        (U.foldr GrowthBudget.merge 0).merge (T.foldr GrowthBudget.merge 0) := by
    induction U with
    | nil => simp
    | cons a U ih =>
      rw [List.cons_append, List.foldr_cons, List.foldr_cons, ih, GrowthBudget.merge_assoc]
  rw [Path.cost_eq, h.foldr_eq (f := GrowthBudget.merge) 0, List.foldr_cons, app,
    GrowthBudget.merge_assoc]

variable [Fintype J]

/-- Each step paid on the original scalar page, without analytical hypotheses. -/
def Path.Paid {x : Vertex s n} (q : Ordered μ o x) : Path.Parts X K e q → Prop :=
  match q with
  | .start => fun _ => True
  | .add q _ _ _ _ _ _ _ => fun a => Path.Paid q a.1 ∧ a.2.cost.Carries a.2.unit

private theorem prepend_paid {u : Piece K e X} (hu : u.cost.Carries u.unit)
    (Y : Type) [Fintype Y] [DecidableEq Y] :
    (u.prepend Y).cost.Carries (u.prepend Y).unit := by
  simpa only [Piece.prepend, GrowthBudget.zero_merge] using
    ((0 : GrowthBudget K e).carries_one (X := Y)).kron hu

/-- The fresh modes, idle copies, and reindexing cost nothing. -/
theorem Path.compile_paid (q : Ordered μ o x) (a : Path.Parts X K e q) (h : Path.Paid q a) :
    (Path.compile pc q a).cost.Carries (Path.compile pc q a).unit := by
  induction q with
  | start => exact GrowthBudget.carries_one _
  | add q _ _ D _ _ _ _ ih =>
    rw [Path.Paid] at h
    have hw := (prepend_paid (u := a.2) h.2 (Fin (Path.modes q))).reindex
      (FrequencySlots.Blocks.step (Path.splitModes pc q) D).symm
    exact hw.mul (prepend_paid (u := Path.compile pc q a.1) (ih a.1 h.1) (Fin D))

namespace Schedule

variable {k : ℝ} (c : GateScale k) {L : ℕ} (orders : SharedOrders k L) (r i : ℕ)
    (Y : ThermalReg c.pod.W.thermalScale)
    (action : GL s.Wire (ZMod n) →* Perm (Y i))
    {E : Type} {m : ℕ} {q : Ordered μ o x}

/-- Payment of the physical terminal piece, before the law or the port. -/
theorem terminal_paid (l : Schedule E (Calendar.width orders r i) q m)
    (a : Path.Parts (Y i) K e q) (h : Path.Paid q a) :
    (terminal c orders r i Y action l a).cost.Carries (terminal c orders r i Y action l a).unit :=
  (Path.compile_paid action q a h).reindex (labels c orders r i action l)

end Schedule
end
end SectionConjecture.LogBound.PriceChange.TerminalBudget
