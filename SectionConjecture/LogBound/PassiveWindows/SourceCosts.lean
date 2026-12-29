import SectionConjecture.LogBound.PassiveWindows.Terms

/-!
# The realization costs of a marked source

In the comparison at infinity (trcal 153–189 and trchoice 425–438), the two
registers need not be centred independently. Use the four distances of
`FinitePanels.Factors.cost` on the same group and at a single phase. Take the
root mean square over markings before adding the errors (erratum A-3).

All allowances here multiply the original source signal. Neither the window
count nor the number of copies of this group enters the allowances.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PassiveWindows

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit ShiftedLattice CAT Window
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost
open Construction JointPlan Flags ProductDisks FinitePanels
open scoped Classical

local instance : InterpolationSystem := recovery.sky

variable {n : ℕ}

/-- Convert a bound on the root mean square of a pointwise majorant into
the sum required on the original markings. -/
private theorem sum_sq_of_majorant {f g : Fin n → ℝ} {B : ℝ} (hn : 0 < n)
    (hf : ∀ j, |f j| ≤ g j) (hg : Flags.rms g ≤ B) :
    ∑ j, f j ^ 2 ≤ n * B ^ 2 := by
  have hb : Flags.rms g ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hg 2
  rw [Flags.rms_sq, Flags.meanSq, ← Finset.mul_sum, inv_mul_le_iff₀ (Nat.cast_pos.mpr hn)] at hb
  refine le_trans (Finset.sum_le_sum fun j _ => ?_) hb
  exact sq_le_sq.mpr ((hf j).trans (le_abs_self _))

variable {m d : ℕ} {r : Regime} {k ε : ℝ} {q : Grouped r k d}
    (p : ∀ j, Factors (q.v j)) (z : UnitAddTorus (Fin d))

/-- The moving and scalar errors of each endpoint pay the phase cost
of `MarkedSource.ofTemplate`. In particular the two phase errors may be
correlated and the endpoint bounds may hold only in mean square. -/
theorem phase_cost_of_components
    (h : (Flags.rms (fun j => dist ((q.v j).s.bends (p j).t (p j).x) ((q.v j).A z)) +
          Flags.rms (fun j => dist ((q.v j).v.place (p j).q (p j).a) ((q.v j).scalar z))) +
         (Flags.rms (fun j => dist (q.v j).target ((q.v j).s.place (p j).t (p j).y)) +
          Flags.rms (fun j => dist (q.v j).split ((q.v j).v.place (p j).q (p j).b))) ≤
        ε / 8 * signal k m) :
    ∑ j, ((p j).program.cost z) ^ 2 ≤ q.m * (ε / 8 * signal k m) ^ 2 := by
  let x j := dist ((q.v j).s.bends (p j).t (p j).x) ((q.v j).A z)
  let a j := dist ((q.v j).v.place (p j).q (p j).a) ((q.v j).scalar z)
  let y j := dist (q.v j).target ((q.v j).s.place (p j).t (p j).y)
  let b j := dist (q.v j).split ((q.v j).v.place (p j).q (p j).b)
  refine sum_sq_of_majorant (g := (x + a) + (y + b)) q.pos (fun j => ?_) ?_
  · rw [abs_of_nonneg (show 0 ≤ (p j).program.cost z from add_nonneg dist_nonneg dist_nonneg)]
    exact (p j).cost z
  · exact (Flags.rms_add _ _).trans ((add_le_add (Flags.rms_add _ _) (Flags.rms_add _ _)).trans h)

/-- A uniform bound on a nonempty family of nonnegative errors bounds its RMS. -/
theorem rms_le_uniform {f : Fin n → ℝ} {B : ℝ}
    (hn : 0 < n) (hf : ∀ j, 0 ≤ f j) (hb : ∀ j, f j ≤ B) : Flags.rms f ≤ B := by
  let : NeZero n := ⟨hn.ne'⟩
  have he : Flags.rms f = HodgeBounds.FourierGates.rms f := by
    rw [Flags.rms, Flags.meanSq, ← Finset.mul_sum, HodgeBounds.FourierGates.rms,
      div_eq_inv_mul]
  rw [he]
  exact (rms_mono hf hb).trans_eq (rms_const ((hf ⟨0, hn⟩).trans (hb _)))

/-- A uniform realization on the original group suffices, with four
possibly different allowances in units of the source signal. -/
theorem phase_cost_of_realization {δ₁ δ₂ δ₃ δ₄ : ℝ} (hR : 0 < signal k m)
    (hx : ∀ j, dist ((q.v j).s.bends (p j).t (p j).x) ((q.v j).A z) ≤ δ₁ * signal k m)
    (ha : ∀ j, dist ((q.v j).v.place (p j).q (p j).a) ((q.v j).scalar z) ≤ δ₂ * signal k m)
    (hy : ∀ j, dist (q.v j).target ((q.v j).s.place (p j).t (p j).y) ≤ δ₃ * signal k m)
    (hb : ∀ j, dist (q.v j).split ((q.v j).v.place (p j).q (p j).b) ≤ δ₄ * signal k m)
    (h : δ₁ + δ₂ + (δ₃ + δ₄) ≤ ε / 8) :
    ∑ j, ((p j).program.cost z) ^ 2 ≤ q.m * (ε / 8 * signal k m) ^ 2 := by
  apply phase_cost_of_components p z
  have hh := mul_le_mul_of_nonneg_right h hR.le
  simp only [add_mul] at hh
  exact le_trans (add_le_add
    (add_le_add (rms_le_uniform q.pos (fun _ => dist_nonneg) hx)
      (rms_le_uniform q.pos (fun _ => dist_nonneg) ha))
    (add_le_add (rms_le_uniform q.pos (fun _ => dist_nonneg) hy)
      (rms_le_uniform q.pos (fun _ => dist_nonneg) hb))) hh

variable (b : ∀ j, Hall (q.v j).F.C ((q.v j).Y ◇ (p j).q.reg))

/-- Use the scalar point of the same realization as the phase cost.
Pay once for its distance to the split target and once for the final
scalar comparison against that target, on the same marking. -/
theorem scalar_cost_of_split
    (h : Flags.rms (fun j => dist (q.v j).split ((q.v j).v.place (p j).q (p j).b)) +
         Flags.rms (fun j => dist (q.v j).split ((q.v j).v.place (p j).q (b j))) ≤
        ε / 8 * signal k m) :
    ∑ j, dist (p j).b (b j) ^ 2 ≤ q.m * (ε / 8 * signal k m) ^ 2 := by
  let x j := dist (q.v j).split ((q.v j).v.place (p j).q (p j).b)
  let y j := dist (q.v j).split ((q.v j).v.place (p j).q (b j))
  refine sum_sq_of_majorant (g := x + y) q.pos (fun j => ?_) ((Flags.rms_add _ _).trans h)
  rw [abs_of_nonneg dist_nonneg, ← (Whole.iso_place (q.v j).F.C (q.v j).c.l (p j).q).dist_eq]
  exact dist_triangle_left _ _ (q.v j).split

open Schanuel.Pairing WindowErrors

attribute [local instance] Arch.nonzero

variable {α : Type} {u v : Term α}

namespace Terms

variable {P : ℕ} [NeZero P] {c : ProductDisks.Chart r k P d}
    {f : Factors c} (a : Terms u v f)

/-- The whole joint register of the marking. In particular a reference
can use active and passive coordinates together. -/
abbrev Joint := Hall c.F.C ((c.X ◇ c.Y) ◇ (c.join.tray f.t f.q).reg)

/-- Cost of replacing the terminal reference with a prescribed point
on the joint tray. Restore the same gate on the reference as on the centre. -/
def referenceError (w : Joint (f := f)) : ℝ :=
  dist (run a.j (run a.Q (run (a.T true) a.y) ⊠ a.s))
    (run (restore a.program a.j) w.toCell)

/-- Calibration against a full joint reference. Only the two factors
of the geometric centre are compared separately. -/
theorem geometric_compare (b : Hall c.F.C (c.Y ◇ f.q.reg)) (y : c.v.P c.Y)
    (w : Joint (f := f)) :
    |a.geometric b - dist (c.join.tensor c.target y) (c.u.place (c.join.tray f.t f.q) w)| ≤
      a.referenceError w +
        (dist c.target (c.s.place f.t f.y) + dist y (c.v.place f.q b)) := by
  let g := centre c.join f.t f.q f.y b
  let R (x : Joint (f := f)) := run (restore a.program a.j) x.toCell
  have hd : dist (R g) (R w) =
      dist (c.u.place (c.join.tray f.t f.q) g) (c.u.place (c.join.tray f.t f.q) w) := by
    unfold R
    rw [dist_run, Zone.isometry_toCell.dist_eq,
      (Whole.iso_place c.F.C c.c.l (c.join.tray f.t f.q)).dist_eq]
  refine (abs_sub_le _ (dist (R g) (R w)) _).trans (add_le_add ?_ ?_)
  · rw [geometric, dist_comm, dist_comm (R g)]
    exact abs_dist_sub_le _ _ _
  · rw [hd, abs_sub_comm]
    refine (abs_dist_sub_le _ _ _).trans ?_
    unfold g centre
    rw [← c.join.tensor_place]
    exact addCost _ _ _ _ _

/-- Compare on the completed joint register before restoring the last
gate. The prescribed scalar endpoint can differ from the split one. -/
def jointReading (y : c.v.P c.Y) (w : Joint (f := f)) : ℝ :=
  dist (c.join.tensor c.target y) (c.u.place (c.join.tray f.t f.q) w)

end Terms

variable [NeZero q.P] (a : ∀ j, Terms u v (p j))

/-- The geometric sum for `MarkedSource.ofTemplate`, with the reference
error charged on the joint register. The full reading `X` is used at every
lift before any comparison with ranks on the good lifts. -/
theorem geometric_cost_of_joint {Γ : Type} (lift : Fin q.m → Γ) (X : Γ → ℝ)
    (y : ∀ j, (q.v j).v.P (q.v j).Y) (w : ∀ j, Terms.Joint (f := p j))
    (h : Flags.rms (fun j => (a j).referenceError (w j)) +
        (Flags.rms (fun j => dist (q.v j).target ((q.v j).s.place (p j).t (p j).y)) +
          Flags.rms (fun j => dist (y j) ((q.v j).v.place (p j).q (b j)))) +
        Flags.rms (fun j => Terms.jointReading (y j) (w j) - X (lift j) * signal k m) ≤
        ε / 8 * signal k m) :
    ∑ j, ((a j).geometric (b j) - X (lift j) * signal k m) ^ 2 ≤
      q.m * (ε / 8 * signal k m) ^ 2 := by
  let g j := (a j).referenceError (w j)
  let s j := dist (q.v j).target ((q.v j).s.place (p j).t (p j).y)
  let t j := dist (y j) ((q.v j).v.place (p j).q (b j))
  let l j := Terms.jointReading (y j) (w j) - X (lift j) * signal k m
  let e j := |l j|
  have he : Flags.rms e = Flags.rms l := by
    simp only [Flags.rms, meanSq, e, sq_abs]
  refine sum_sq_of_majorant (g := g + (s + t) + e) q.pos (fun j => ?_) ?_
  · exact (abs_sub_le _ (Terms.jointReading (y j) (w j)) _).trans
      (add_le_add ((a j).geometric_compare (b j) (y j) (w j)) le_rfl)
  · refine (Flags.rms_add _ _).trans (le_trans (add_le_add ?_ he.le) h)
    exact (Flags.rms_add _ _).trans (add_le_add le_rfl (Flags.rms_add _ _))

end
end SectionConjecture.LogBound.PassiveWindows
