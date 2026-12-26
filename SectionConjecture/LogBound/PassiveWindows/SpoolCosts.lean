import SectionConjecture.LogBound.PassiveWindows.PhysicalCentres

/-!
# Calibration with the prescribed sample array

For the exact template identification (trwindow 209–221), the moving
array and scalar input can be prescribed after the phase and on any
larger trays. Compare the four endpoint errors only in RMS over the
markings. Keep the two centres of trcal 153–189 fixed throughout.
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
attribute [local instance] Arch.nonzero

variable {P d m : ℕ} {r : Regime} {k ε : ℝ} {c : ProductDisks.Chart r k P d}
  {Γ α : Type} {u v : Term α}

namespace Terms

variable [NeZero P] {p : Factors c} (a : Terms u v p)

/-- When the passive factors agree, the only gate error is the
displacement of the transported reference on the active register.
The two transports enter on opposite sides of the comparison. -/
theorem referenceError_of_placement (w : Joint (f := p)) (x : Cell c.F.W a.X)
    (hw : run a.j (x ⊠ a.s) = w.toCell) :
    a.referenceError w = dist (run a.Q (run (a.T true) a.y)) (run (a.T false) x) := by
  rw [referenceError_eq, ← hw, dist_run, dist_pack_right, pulled,
    ← dist_run (a.T false), run_inv']

/-- A terminal gate written as a product of steps can be compared
on any prescribed intermediate active point. -/
theorem referenceError_of_steps (w : Joint (f := p)) (x y : Cell c.F.W a.X)
    (hw : run a.j (x ⊠ a.s) = w.toCell)
    {f g : a.X ⇝ a.X} (hq : a.Q = f ⨟ g) :
    a.referenceError w ≤ dist (run f (run (a.T true) a.y)) y +
      dist (run g y) (run (a.T false) x) := by
  rw [a.referenceError_of_placement w x hw, hq, run_seq]
  exact (dist_triangle _ (run g y) _).trans_eq (congrArg (· + _) (dist_run g _ _))

/-- Apply the terminal transport to the whole joint register. Its
point in the geometric test need not split into active and passive
factors. -/
def terminal :
    ((c.X ◇ c.Y) ◇ (c.join.tray p.t p.q).reg).post ⇝
      ((c.X ◇ c.Y) ◇ (c.join.tray p.t p.q).reg).post :=
  invG a.j ⨟ ((a.T true ⨟ a.Q) ⨷ idG) ⨟ a.j

theorem terminal_active (x : Cell c.F.W a.X) :
    run a.terminal (run a.j (x ⊠ a.s)) =
      run a.j (run a.Q (run (a.T true) x) ⊠ a.s) := by
  rw [terminal, run_seq, run_inv, run_seq, run_par, run_seq, run_id]

/-- Cost of the terminal transport measured on the geometric endpoint
only (trchoice 425–438). -/
def endpointError (b : Hall c.F.C (c.Y ◇ p.q.reg)) : ℝ :=
  let z := (centre c.join p.t p.q p.y b).toCell
  dist (run (restore a.program a.j) z) (run a.terminal z)

/-- Either compare the transported reference, or use the transport
on the geometric endpoint and the placement before transport. -/
def gateError (b : Hall c.F.C (c.Y ◇ p.q.reg)) (w : Joint (f := p)) : ℝ :=
  min (a.referenceError w) (a.endpointError b + dist (run a.j (a.y ⊠ a.s)) w.toCell)

theorem gateError_of_placement (b : Hall c.F.C (c.Y ◇ p.q.reg)) (w : Joint (f := p))
    (hw : run a.j (a.y ⊠ a.s) = w.toCell) : a.gateError b w ≤ a.endpointError b := by
  rw [gateError, hw, dist_self, add_zero]
  exact min_le_right _ _

theorem geometric_gate (b : Hall c.F.C (c.Y ◇ p.q.reg)) (w : Joint (f := p)) :
    |a.geometric b - dist (centre c.join p.t p.q p.y b) w| ≤ a.gateError b w := by
  let z := (centre c.join p.t p.q p.y b).toCell
  rw [geometric, ← Zone.isometry_toCell.dist_eq]
  apply le_min
  · rw [← dist_run (restore a.program a.j) z w.toCell, dist_comm,
      dist_comm (run (restore a.program a.j) z)]
    exact abs_dist_sub_le _ _ _
  · rw [← a.terminal_active a.y, ← dist_run a.terminal z w.toCell]
    refine (abs_sub_le _ (dist (run a.terminal z) (run a.terminal (run a.j (a.y ⊠ a.s)))) _).trans
      (add_le_add (abs_dist_sub_le _ _ _) ?_)
    rw [dist_run, dist_run, dist_comm z, dist_comm z]
    exact abs_dist_sub_le _ _ _

variable {g : Grouped r k d} [NeZero g.P] {f : ∀ j, Factors (g.v j)}

omit [NeZero P] in
/-- Pass either pointwise gate comparison to the RMS on the original
markings. No repetition by the number of physical windows occurs. -/
theorem gate_rms (a : ∀ j, Terms u v (f j))
    (b : ∀ j, Hall (g.v j).F.C ((g.v j).Y ◇ (f j).q.reg))
    (w : ∀ j, Joint (f := f j)) :
    Flags.rms (fun j => (a j).gateError (b j) (w j)) ≤
      min (Flags.rms (fun j => (a j).referenceError (w j)))
        (Flags.rms (fun j => (a j).endpointError (b j)) +
          Flags.rms (fun j => dist (run (a j).j ((a j).y ⊠ (a j).s)) (w j).toCell)) := by
  let e j := (a j).endpointError (b j)
  let h j := dist (run (a j).j ((a j).y ⊠ (a j).s)) (w j).toCell
  have hn j : 0 ≤ (a j).gateError (b j) (w j) :=
    le_min dist_nonneg (add_nonneg dist_nonneg dist_nonneg)
  refine le_min ?_ (le_trans ?_ (Flags.rms_add e h))
  · apply Real.sqrt_le_sqrt
    refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact pow_le_pow_left₀ (hn j) (min_le_left _ _) 2
  · apply Real.sqrt_le_sqrt
    refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact pow_le_pow_left₀ (hn j) (min_le_right _ _) 2

end Terms

namespace SourceReference

variable [NeZero P] {p : Factors c} (R : SourceReference c)

/-- The two fixed finite endpoints give the old distance on every
extension of their trays, even if the reference mixes the factors. -/
theorem geometric_of_centre (ht : R.t ≤ p.t) (hq : R.q ≤ p.q)
    (a : Terms u v p) (hy : p.y = thru ht R.y) :
    |a.geometric (thru hq R.b) - R.reading| ≤ a.referenceError (R.extend ht hq) := by
  rw [← R.reading_extend (p := p) ht hq, ← hy]
  exact (a.geometric_gate _ _).trans (min_le_left _ _)

theorem geometric_of_gate (ht : R.t ≤ p.t) (hq : R.q ≤ p.q)
    (a : Terms u v p) (hy : p.y = thru ht R.y) :
    |a.geometric (thru hq R.b) - R.reading| ≤
      a.gateError (thru hq R.b) (R.extend ht hq) := by
  rw [← R.reading_extend (p := p) ht hq, ← hy]
  exact a.geometric_gate _ _

variable {g : Grouped r k d} (W : ∀ j, SourceReference (g.v j))
  (f : ∀ j, Factors (g.v j)) (ht : ∀ j, (W j).t ≤ (f j).t)
  (hq : ∀ j, (W j).q ≤ (f j).q) (lift : Fin g.m → Γ) (X : Γ → ℝ)

/-- Use only the split error of the chosen scalar endpoint, together
with the comparison to the transported representative on the old tray. -/
theorem scalar_spool
    (hb : Flags.rms (fun j => dist (g.v j).split ((g.v j).v.place (f j).q (f j).b)) ≤
      ε / 32 * signal k m)
    (hW : Flags.rms (fun j => dist (g.v j).split ((g.v j).v.place (W j).q (W j).b)) ≤
      (3 * ε / 32) * signal k m) :
    ∑ j, dist (f j).b (thru (hq j) (W j).b) ^ 2 ≤ g.m * (ε / 8 * signal k m) ^ 2 := by
  apply scalar_cost_of_split f
  simp only [place_thru]
  exact (add_le_add hb hW).trans_eq (by ring)

variable [NeZero g.P] (a : ∀ j, Terms u v (f j))

/-- With the exact moving endpoint the whole remaining geometric
allowance after the old distance estimate can be spent on the gate. -/
theorem geometric_spool_of_centre
    (hy : ∀ j, (f j).y = thru (ht j) (W j).y)
    (h : Flags.rms (fun j => (a j).gateError (thru (hq j) (W j).b) ((W j).extend (ht j) (hq j))) +
      Flags.rms (fun j => (W j).reading - X (lift j) * signal k m) ≤ ε / 8 * signal k m) :
    ∑ j, ((a j).geometric (thru (hq j) (W j).b) - X (lift j) * signal k m) ^ 2 ≤
      g.m * (ε / 8 * signal k m) ^ 2 := by
  let e j := (a j).geometric (thru (hq j) (W j).b) - (W j).reading
  let b j := (W j).reading - X (lift j) * signal k m
  have he : Flags.rms e ≤
      Flags.rms (fun j => (a j).gateError (thru (hq j) (W j).b) ((W j).extend (ht j) (hq j))) := by
    apply Real.sqrt_le_sqrt
    refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact sq_le_sq.mpr (((W j).geometric_of_gate (ht j) (hq j) (a j) (hy j)).trans
      (le_abs_self _))
  have h₁ := (Flags.rms_add e b).trans ((add_le_add he le_rfl).trans h)
  have h₂ : Flags.rms (e + b) ^ 2 ≤ (ε / 8 * signal k m) ^ 2 :=
    pow_le_pow_left₀ (Real.sqrt_nonneg _) h₁ 2
  rw [Flags.rms_sq, Flags.meanSq, ← Finset.mul_sum, inv_mul_le_iff₀ (Nat.cast_pos.mpr g.pos)] at h₂
  simpa only [Pi.add_apply, e, b, sub_add_sub_cancel] using h₂

/-- For a different moving endpoint use the two comparisons to the
same chart target. The terms can have any sampled inputs satisfying
their full-array identity. -/
theorem geometric_spool
    (hy : Flags.rms (fun j => dist (g.v j).target ((g.v j).s.place (f j).t (f j).y)) ≤
      ε / 32 * signal k m)
    (hY : Flags.rms (fun j => dist (g.v j).target ((g.v j).s.place (W j).t (W j).y)) ≤
      ε / 32 * signal k m)
    (hw : Flags.rms (fun j => (W j).reading - X (lift j) * signal k m) ≤ ε / 32 * signal k m)
    (ha : Flags.rms (fun j => (a j).referenceError ((W j).extend (ht j) (hq j))) ≤
      ε / 32 * signal k m) :
    ∑ j, ((a j).geometric (thru (hq j) (W j).b) - X (lift j) * signal k m) ^ 2 ≤
      g.m * (ε / 8 * signal k m) ^ 2 := by
  let p (j) : SourceTrays (g.v j) :=
    ⟨(f j).t, (f j).q, fun _ => (f j).x, (f j).y, fun _ => (f j).a, (f j).b⟩
  have hc := (joint_rms W p ht hq lift X 0).trans (add_le_add hY hw)
  refine geometric_cost_of_joint f _ a lift X
    (fun j => (g.v j).v.place (W j).q (W j).b)
    (fun j => (W j).extend (ht j) (hq j)) ?_
  have hz : Flags.rms (fun j => dist ((g.v j).v.place (W j).q (W j).b)
      ((g.v j).v.place (f j).q (thru (hq j) (W j).b))) = 0 := by
    simp [Flags.rms, meanSq, place_thru]
  exact (add_le_add (add_le_add ha (add_le_add hy hz.le)) hc).trans_eq (by ring)

/-- The three remaining bounds of `MarkedSource.ofTemplate` on the
actual sample and the actual scalar input. The cost hypotheses are
only at the selected phase. All terms use the same old trays and
the same assignment of markings to lifts. -/
theorem spool_costs (z : UnitAddTorus (Fin d))
    (hx : Flags.rms (fun j => dist ((g.v j).s.bends (f j).t (f j).x) ((g.v j).A z)) ≤
      ε / 32 * signal k m)
    (hs : Flags.rms (fun j => dist ((g.v j).v.place (f j).q (f j).a) ((g.v j).scalar z)) ≤
      ε / 32 * signal k m)
    (hy : Flags.rms (fun j => dist (g.v j).target ((g.v j).s.place (f j).t (f j).y)) ≤
      ε / 32 * signal k m)
    (hb : Flags.rms (fun j => dist (g.v j).split ((g.v j).v.place (f j).q (f j).b)) ≤
      ε / 32 * signal k m)
    (hW : Flags.rms (fun j => dist (g.v j).split ((g.v j).v.place (W j).q (W j).b)) ≤
      (3 * ε / 32) * signal k m)
    (hY : Flags.rms (fun j => dist (g.v j).target ((g.v j).s.place (W j).t (W j).y)) ≤
      ε / 32 * signal k m)
    (hw : Flags.rms (fun j => (W j).reading - X (lift j) * signal k m) ≤ ε / 32 * signal k m)
    (ha : Flags.rms (fun j => (a j).referenceError ((W j).extend (ht j) (hq j))) ≤
      ε / 32 * signal k m) :
    (∑ j, ((f j).program.cost z) ^ 2 ≤ g.m * (ε / 8 * signal k m) ^ 2) ∧
    (∑ j, dist (f j).b (thru (hq j) (W j).b) ^ 2 ≤ g.m * (ε / 8 * signal k m) ^ 2) ∧
    ∑ j, ((a j).geometric (thru (hq j) (W j).b) - X (lift j) * signal k m) ^ 2 ≤
      g.m * (ε / 8 * signal k m) ^ 2 := by
  refine ⟨phase_cost_of_components f z ?_, scalar_spool W f hq hb hW,
    geometric_spool W f ht hq lift X a hy hY hw ha⟩
  exact (add_le_add (add_le_add hx hs) (add_le_add hy hb)).trans_eq (by ring)

end SourceReference

namespace SourceReference

/-- The split endpoint and a scalar input for each phase, chosen on
one extension of the old scalar tray before installing the spool. -/
structure ScalarInputs (R : SourceReference c) (δ : ℝ) where
  q : c.v.Tray
  le : R.q ≤ q
  scalar : UnitAddTorus (Fin d) → Hall c.F.C (c.Y ◇ q.reg)
  split : Hall c.F.C (c.Y ◇ q.reg)
  scalar_le : ∀ z, dist (c.v.place q (scalar z)) (c.scalar z) ≤ δ
  split_le : dist c.split (c.v.place q split) ≤ δ

theorem scalar_inputs (R : SourceReference c) {δ : ℝ} (hδ : 0 < δ) :
    Nonempty (ScalarInputs R δ) := by
  obtain ⟨q, hq, b, hb⟩ := approximate (s := c.v) (Z := fun _ : Unit => c.Y)
    (fun _ => c.split) R.q hδ
  obtain ⟨q', hqq, a, ha⟩ := exists_compact_tray c.scalar c.varies q hδ
  refine ⟨q', hq.trans hqq, a, thru hqq (b ()), fun z => (ha z).le, ?_⟩
  rw [place_thru, dist_comm]
  exact (hb ()).1.le

/-- Install the actual array on any larger trays. The transported
centre in the geometric test stays on the old tray until the test. -/
def spool {R : SourceReference c} {δ : ℝ} (s : ScalarInputs R δ)
    {t : c.s.Tray} {q : c.v.Tray} (ht : R.t ≤ t) (hq : s.q ≤ q)
    (z : UnitAddTorus (Fin d)) (x : Hall c.F.C (c.w.Belt c.F ◇ c.X ◇ t.reg)) :
    Factors c :=
  ⟨t, q, x, thru ht R.y, thru hq (s.scalar z), thru hq s.split⟩

variable {g : Grouped r k d} [NeZero g.P]
  (W : ∀ j, SourceReference (g.v j)) (lift : Fin g.m → Γ) (X : Γ → ℝ)

/-- Choose the scalar realizations simultaneously before the phase.
At the selected phase the moving tray and full sampled input can be
prescribed freely, and even the scalar tray can be enlarged. Charge
one quarter of the geometric allowance for the finite reading. The
rest is available for the terminal gate on the actual terms. -/
theorem exists_spool_costs (hε : 0 < ε) (hR : 0 < signal k m)
    (hW : Flags.rms (fun j => dist (g.v j).split ((g.v j).v.place (W j).q (W j).b)) ≤
      (3 * ε / 32) * signal k m)
    (hY : Flags.rms (fun j => dist (g.v j).target ((g.v j).s.place (W j).t (W j).y)) ≤
      ε / 32 * signal k m)
    (hw : Flags.rms (fun j => (W j).reading - X (lift j) * signal k m) ≤ ε / 32 * signal k m) :
    ∃ s : ∀ j, ScalarInputs (W j) (ε / 32 * signal k m),
    ∀ (t : ∀ j, (g.v j).s.Tray) (q : ∀ j, (g.v j).v.Tray)
      (ht : ∀ j, (W j).t ≤ t j) (hq : ∀ j, (s j).q ≤ q j)
      (z : UnitAddTorus (Fin d))
      (x : ∀ j, Hall (g.v j).F.C ((g.v j).w.Belt (g.v j).F ◇ (g.v j).X ◇ (t j).reg)),
      Flags.rms (fun j => dist ((g.v j).s.bends (t j) (x j)) ((g.v j).A z)) ≤
        ε / 32 * signal k m →
      let f j := spool (s j) (ht j) (hq j) z (x j)
      let h j := (s j).le.trans (hq j)
      let b j := thru (h j) (W j).b
      (∑ j, ((f j).program.cost z) ^ 2 ≤ g.m * (ε / 8 * signal k m) ^ 2) ∧
      (∑ j, dist (f j).b (b j) ^ 2 ≤ g.m * (ε / 8 * signal k m) ^ 2) ∧
      ∀ {α : Type} {u v : Term α} (a : ∀ j, Terms u v (f j)),
        Flags.rms (fun j => (a j).gateError (b j) ((W j).extend (ht j) (h j))) ≤
          (3 * ε / 32) * signal k m →
        ∑ j, ((a j).geometric (b j) - X (lift j) * signal k m) ^ 2 ≤
          g.m * (ε / 8 * signal k m) ^ 2 := by
  let s j := ((W j).scalar_inputs (show 0 < ε / 32 * signal k m by positivity)).some
  refine ⟨s, ?_⟩
  intro t q ht hq z x hx f h b
  have hb : Flags.rms (fun j => dist (g.v j).split ((g.v j).v.place (f j).q (f j).b)) ≤
      ε / 32 * signal k m := by
    refine rms_le_uniform g.pos (fun _ => dist_nonneg) fun j => ?_
    dsimp [f, spool]
    rw [place_thru]
    exact (s j).split_le
  refine ⟨phase_cost_of_components f z ?_, scalar_spool W f h hb hW, ?_⟩
  · have hs : Flags.rms (fun j => dist ((g.v j).v.place (f j).q (f j).a) ((g.v j).scalar z)) ≤
        ε / 32 * signal k m := by
      refine rms_le_uniform g.pos (fun _ => dist_nonneg) fun j => ?_
      dsimp [f, spool]
      rw [place_thru]
      exact (s j).scalar_le z
    have hy : Flags.rms (fun j => dist (g.v j).target ((g.v j).s.place (f j).t (f j).y)) ≤
        ε / 32 * signal k m := by
      simpa only [f, spool, place_thru] using hY
    exact (add_le_add (add_le_add hx hs) (add_le_add hy hb)).trans_eq (by ring)
  · intro α u v a ha
    exact geometric_spool_of_centre W f ht h lift X a (fun _ => rfl)
      ((add_le_add ha hw).trans_eq (by ring))

end SourceReference
end
end SectionConjecture.LogBound.PassiveWindows
