import SectionConjecture.LogBound.PassiveWindows.SourceTrays

/-!
# Prescribed finite centres and joint references

In trcal 153–189 (eq:realucal) unused factors carry the same state
in both operands. Increasing the two finite trays for the phase
approximation preserves the original distance. The reference can
mix the active and passive registers.

To compare the terminal gate with this reference, undo the moving
transport on the active register. This does not require splitting the
geometric centre into active and passive components (trchoice 425–438).
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PassiveWindows

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit ShiftedLattice CAT Window
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost
open Construction JointPlan Flags ProductDisks FinitePanels
open Schanuel.Pairing WindowErrors
open scoped Classical

local instance : InterpolationSystem := recovery.sky

variable {P d m : ℕ} {r : Regime} {k ε : ℝ} {c : ProductDisks.Chart r k P d}

/-- Old trays with the two prescribed central representatives and a
single reference on their joint register. -/
structure SourceReference (c : ProductDisks.Chart r k P d) where
  t : c.s.Tray
  q : c.v.Tray
  y : Hall c.F.C (c.X ◇ t.reg)
  b : Hall c.F.C (c.Y ◇ q.reg)
  w : Hall c.F.C ((c.X ◇ c.Y) ◇ (c.join.tray t q).reg)

namespace SourceReference

variable (R : SourceReference c)

/-- Distance in the finite comparison, in source units. -/
def reading : ℝ := dist (centre c.join R.t R.q R.y R.b) R.w

/-- Each stock uses its own renaming. The two slot inclusions remain
inclusions after renaming and joining the stocks. -/
theorem tray_le {t : c.s.Tray} {q : c.v.Tray} (ht : R.t ≤ t) (hq : R.q ≤ q) :
    c.join.tray R.t R.q ≤ c.join.tray t q := by
  unfold Pitch.Stock.Couple.tray
  rw [Supply.Tray.le_def, Supply.Tray.slots_pair, Supply.Tray.slots_pair]
  exact add_le_add (Supply.Tray.map_le c.join.f ht) (Supply.Tray.map_le c.join.g hq)

variable {p : Factors c}

/-- The joint reference on the larger trays. -/
def extend (ht : R.t ≤ p.t) (hq : R.q ≤ p.q) : Terms.Joint (f := p) :=
  thru (R.tray_le ht hq) R.w

/-- Pass to the completed joint register without changing the distance. -/
theorem reading_place :
    R.reading = dist (c.join.tensor (c.s.place R.t R.y) (c.v.place R.q R.b))
      (c.u.place (c.join.tray R.t R.q) R.w) := by
  rw [c.join.tensor_place]
  exact ((Whole.iso_place c.F.C c.c.l (c.join.tray R.t R.q)).dist_eq _ _).symm

/-- The same distance after extending both trays. This applies to
any joint reference, even one that is not itself a tensor. -/
theorem reading_extend (ht : R.t ≤ p.t) (hq : R.q ≤ p.q) :
    dist (centre c.join p.t p.q (thru ht R.y) (thru hq R.b)) (R.extend (p := p) ht hq) =
      R.reading := by
  rw [R.reading_place, ← place_thru ht R.y, ← place_thru hq R.b, c.join.tensor_place,
    ← place_thru (R.tray_le ht hq) R.w]
  exact ((Whole.iso_place c.F.C c.c.l (c.join.tray p.t p.q)).dist_eq _ _).symm

/-- Replacing the prescribed moving centre with the actual target
costs only its own error. The scalar factor is held fixed. -/
theorem jointReading_le (ht : R.t ≤ p.t) (hq : R.q ≤ p.q) :
    |Terms.jointReading (f := p) (c.v.place R.q R.b) (R.extend (p := p) ht hq) -
      R.reading| ≤ dist c.target (c.s.place R.t R.y) := by
  unfold Terms.jointReading extend
  rw [place_thru, R.reading_place]
  exact (abs_dist_sub_le _ _ _).trans_eq
    (((table c.F.C c.c.l).iso_tensor_right c.join.h _).dist_eq _ _)

end SourceReference

attribute [local instance] Arch.nonzero

namespace Terms

variable {α : Type} {u v : Term α} [NeZero P] {p : Factors c} (a : Terms u v p)

/-- Compare the active arithmetic reference with the finite one in
the original coordinates of the chart. -/
def pulled : Cell c.F.W a.X :=
  run (invG (a.T false)) (run a.Q (run (a.T true) a.y))

theorem referenceError_eq (w : Joint (f := p)) :
    a.referenceError w = dist (run a.j (a.pulled ⊠ a.s)) w.toCell := by
  rw [← dist_run (restore a.program a.j), restore_active a.program a.j a.s a.pulled, pulled]
  change _ = dist (run a.j (run (a.T false) _ ⊠ a.s)) _
  rw [run_inv']
  rfl

/-- Separate the two gate errors from the joint finite realization.
Neither tensor factor of the centre needs an active/passive split. -/
theorem referenceError_le (w : Joint (f := p)) (x : Cell c.F.W a.X) (s : Cell c.F.W a.S) :
    a.referenceError w ≤ dist a.pulled x + dist a.s s +
      dist (run a.j (x ⊠ s)) w.toCell := by
  rw [a.referenceError_eq]
  refine (dist_triangle _ _ _).trans (add_le_add ?_ le_rfl)
  rw [dist_run]
  refine (dist_triangle _ (x ⊠ a.s) _).trans_eq ?_
  rw [dist_pack_right, dist_pack_left]

end Terms

namespace SourceReference

private theorem rms_majorant {n : ℕ} {x y : Fin n → ℝ} (h : ∀ j, |x j| ≤ y j) :
    Flags.rms x ≤ Flags.rms y := by
  apply Real.sqrt_le_sqrt
  refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact sq_le_sq.mpr ((h j).trans (le_abs_self _))

variable {g : Grouped r k d} {Γ α : Type} {u v : Term α}
  (R : ∀ j, SourceReference (g.v j)) (p : ∀ j, SourceTrays (g.v j))
  (ht : ∀ j, (R j).t ≤ (p j).t) (hq : ∀ j, (R j).q ≤ (p j).q)
  (lift : Fin g.m → Γ) (X : Γ → ℝ)

/-- The comparison in eq:realucal is made on the old trays. The
change to the chart's target costs one moving error independently
of the chosen reference and phase. -/
theorem joint_rms (z : UnitAddTorus (Fin d)) :
    Flags.rms (fun j => Terms.jointReading (f := (p j).factors z)
      ((g.v j).v.place (R j).q (R j).b)
      ((R j).extend (p := (p j).factors z) (ht j) (hq j)) - X (lift j) * signal k m) ≤
    Flags.rms (fun j => dist (g.v j).target ((g.v j).s.place (R j).t (R j).y)) +
      Flags.rms (fun j => (R j).reading - X (lift j) * signal k m) := by
  let e j := dist (g.v j).target ((g.v j).s.place (R j).t (R j).y)
  let d j := (R j).reading - X (lift j) * signal k m
  let a j := |d j|
  have ha : Flags.rms a = Flags.rms d := by simp only [Flags.rms, meanSq, a, sq_abs]
  refine le_trans (rms_majorant (y := e + a) fun j => ?_)
    ((Flags.rms_add _ _).trans_eq (congrArg (_ + ·) ha))
  exact (abs_sub_le _ (R j).reading _).trans
    (add_le_add ((R j).jointReading_le (p := (p j).factors z) (ht j) (hq j)) le_rfl)

variable [NeZero g.P] (z : UnitAddTorus (Fin d))
  (a : ∀ j, Terms u v ((p j).factors z))

/-- Charge the active input, the common spectator and the placement on
the joint tray only once each. All measurements use the original
markings, without any factor for the number of windows. -/
theorem reference_rms
    (x : ∀ j, Cell (g.v j).F.W (a j).X) (s : ∀ j, Cell (g.v j).F.W (a j).S) :
    Flags.rms (fun j => (a j).referenceError
      ((R j).extend (p := (p j).factors z) (ht j) (hq j))) ≤
    Flags.rms (fun j => dist (a j).pulled (x j)) +
      Flags.rms (fun j => dist (a j).s (s j)) +
      Flags.rms (fun j => dist (run (a j).j (x j ⊠ s j))
        ((R j).extend (p := (p j).factors z) (ht j) (hq j)).toCell) := by
  let b j := dist (a j).pulled (x j)
  let c j := dist (a j).s (s j)
  let d j := dist (run (a j).j (x j ⊠ s j))
    ((R j).extend (p := (p j).factors z) (ht j) (hq j)).toCell
  refine le_trans (rms_majorant (y := b + c + d) fun j => ?_)
    ((Flags.rms_add _ _).trans (add_le_add (Flags.rms_add _ _) le_rfl))
  rw [abs_of_nonneg (show 0 ≤ (a j).referenceError _ from dist_nonneg)]
  exact (a j).referenceError_le _ _ _

/-- Geometric cost in source units. The three charges are for the
gate on the full joint register, the prescribed moving centre, and
the original finite distance comparison. -/
theorem geometric_cost (hp : ∀ j, (p j).Accurate (ε / 32 * signal k m))
    (h : Flags.rms (fun j => (a j).referenceError
        ((R j).extend (p := (p j).factors z) (ht j) (hq j))) +
      (Flags.rms (fun j => dist (g.v j).target ((g.v j).s.place (R j).t (R j).y)) +
        Flags.rms (fun j => (R j).reading - X (lift j) * signal k m)) ≤
        (3 * ε / 32) * signal k m) :
    ∑ j, ((a j).geometric (thru (hq j) (R j).b) - X (lift j) * signal k m) ^ 2 ≤
      g.m * (ε / 8 * signal k m) ^ 2 := by
  exact SourceTrays.geometric_cost_of_prescribed p hp hq (fun j => (R j).b) lift X z a
    (fun j => (R j).extend (p := (p j).factors z) (ht j) (hq j))
    ((add_le_add le_rfl (joint_rms R p ht hq lift X z)).trans h)

/-- Choose the finite trays once. For every phase and every compatible
pair of arithmetic terms the three sums are now available together.
The only phase-dependent comparison still to check is the terminal
gate against the fixed, extended reference. -/
theorem exists_costs (hε : 0 < ε) (hR : 0 < signal k m)
    (hb : Flags.rms (fun j => dist (g.v j).split ((g.v j).v.place (R j).q (R j).b)) ≤
      (3 * ε / 32) * signal k m)
    (hy : Flags.rms (fun j => dist (g.v j).target ((g.v j).s.place (R j).t (R j).y)) ≤
      ε / 32 * signal k m)
    (hw : Flags.rms (fun j => (R j).reading - X (lift j) * signal k m) ≤ ε / 32 * signal k m) :
    ∃ (p : ∀ j, SourceTrays (g.v j)) (ht : ∀ j, (R j).t ≤ (p j).t)
      (hq : ∀ j, (R j).q ≤ (p j).q), ∀ z,
        (∑ j, (((p j).factors z).program.cost z) ^ 2 ≤ g.m * (ε / 8 * signal k m) ^ 2) ∧
        (∑ j, dist (p j).b (thru (hq j) (R j).b) ^ 2 ≤ g.m * (ε / 8 * signal k m) ^ 2) ∧
        ∀ {α : Type} {u v : Term α} (a : ∀ j, Terms u v ((p j).factors z)),
          Flags.rms (fun j => (a j).referenceError
            ((R j).extend (p := (p j).factors z) (ht j) (hq j))) ≤ ε / 32 * signal k m →
          ∑ j, ((a j).geometric (thru (hq j) (R j).b) - X (lift j) * signal k m) ^ 2 ≤
            g.m * (ε / 8 * signal k m) ^ 2 := by
  obtain ⟨p, ht, hq, hp, hc⟩ :=
    SourceTrays.exists_group g (fun j => (R j).t) (fun j => (R j).q) hε hR
  refine ⟨p, ht, hq, fun z => ⟨hc z,
    SourceTrays.scalar_cost_of_prescribed p hp hq (fun j => (R j).b) hb, ?_⟩⟩
  intro α u v a ha
  exact geometric_cost R p ht hq lift X z a hp
    ((add_le_add ha (add_le_add hy hw)).trans_eq (by ring))

end SourceReference

end
end SectionConjecture.LogBound.PassiveWindows
