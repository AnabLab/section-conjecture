import SectionConjecture.LogBound.PriceChange.LinkPlayed
import SectionConjecture.LogBound.ScalarSteps.CalendarPlays
import OAI.NumberTheory.Transcendence.Schanuel.Growth.RootDistance

/-!
# Outer scalar comparisons on the measured sample

Trcal 449–495 and trwindow 316–351. The error at the two ends of the
ordered transport is measured on the original scalar register. Compare the
measured families after changing the endpoint markings, then specialize
both comparisons at the same sample.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PriceChange

open OAI.Analysis OAI.NumberTheory.Transcendence
open Schanuel Growth MovingFlags PeriodBounds HodgeBounds HodgeBounds.DiagramBounds
open HodgeBounds.FourierGates Construction BoundaryCosts ProductDisks ShiftedLattice Leakage
open Filter Circuit CAT Presentation Matrix PadicSchanuel Polylogarithm FourierFrames ScalarSteps
open TorusPaths TorusActions TorusCovariance RecoveryOrders
open TerminalBudget.Schedule
open OAI.AlgebraicGeometry.ZilberPink.Grid
open scoped Alphabet Topology

/-- The two outer changes of marking can be paid from a single strict budget
in the root-scale metric. Both comparisons hold on the same samples. -/
theorem eventually_outer_endpoint_room [StateSpace.Facts] {ι : Type} {B : ScaledFamily ι}
    {K : LogScale B.U} {N R : ℕ} (fit : MatrixModels.Fits B K N R)
    {X : ι → Type} [∀ i, Schanuel.Alphabet (X i)] [∀ i, AddCommGroup (X i)]
    {x y : Bool → StateFamily B X} {a b : Bool → LimitState B X}
    (hx : ∀ t, (x t).Represents (a t)) (hy : ∀ t, (y t).Represents (b t))
    (e : Bool → ∀ i, Equiv.Perm (X i)) (he : ∀ t, B.QuasiAdditiveEquiv (e t))
    {budget : ℝ}
    (room : (LimitState.relabel (e false) (a false)).distRoot (b false) +
        (LimitState.relabel (e true) (a true)).distRoot (b true) <
      algebraMap ℝ _ (budget * ScaleCap.width)) :
    ∀ᶠ i in B.U, (dist (y false i) (run (e false i) (x false i)) +
        dist (run (e true i) (x true i)) (y true i)) /
          (ScaleCap.width * √(Real.log (K.height i))) < budget := by
  let d (t : Bool) (i : ι) := dist (run (e t i) (x t i)) (y t i)
  have eval (t : Bool) : B.root.eval (d t) =
      (LimitState.relabel (e t) (a t)).distRoot (b t) :=
    StateFamily.distRoot_eq_of_sq_eq ((hx t).sq_run_eq (he t) (hy t))
  let f (i : ι) := d false i + d true i
  have bound : B.root.eval f < algebraMap ℝ _ (budget * ScaleCap.width) := by
    change B.root.eval (fun i => d false i + d true i) < _
    rw [Scale.eval_add, eval, eval]
    exact room
  have nn : 0 ≤ B.root.eval f := B.root.eval_nonneg (.of_forall fun _ =>
    add_nonneg dist_nonneg dist_nonneg)
  obtain ⟨r, _, value⟩ := B.root.read_nonneg nn bound.le
  have hr : r < budget * ScaleCap.width :=
    (algebraMap_strictMono _).lt_iff_lt.mp (value.symm.trans_lt bound)
  filter_upwards [(B.root.eval_tendsto_iff.mp value).eventually (gt_mem_nhds hr)] with i hi
  have hw : 0 < ScaleCap.width := by rw [rig_width]; norm_num
  rw [dist_comm (y false i), mul_comm ScaleCap.width, ← div_div, div_lt_iff₀ hw]
  change f i / √(Real.log (K.height i)) < budget * ScaleCap.width
  change √(B.weight i) * f i < budget * ScaleCap.width at hi
  simpa only [fit.weight_eq, Real.sqrt_inv, inv_mul_eq_div] using hi

attribute [local instance] registerAlphabet

/-- With arbitrary nominated roots, apply the four finite matrices directly
to the measured states. Any representatives of those marked states work
simultaneously. This requires no height bound on a lift of a residue. -/
theorem eventually_marked_endpoint_room [StateSpace.Facts] {ι : Type} {B : ScaledFamily ι}
    {K : LogScale B.U} {N R : ℕ} (fit : MatrixModels.Fits B K N R)
    {s : Shape} {budget : ℝ} (hb : 0 < budget)
    {x : Bool → StateFamily B (fun i => ComplexDigits (screen K R i) s.Wire)}
    {a : Bool → LimitState B (fun i => ComplexDigits (screen K R i) s.Wire)}
    (hx : ∀ t, (x t).Represents (a t))
    (e : Bool → Bool → ∀ i, GL s.Wire (Bits (screen K R i)))
    {y : Bool → Bool → StateFamily B (fun i => ComplexDigits (screen K R i) s.Wire)}
    (hy : ∀ arc t, (y arc t).Represents
      (LimitState.relabel (fun i => ComplexDigits.dual (e arc t i)) (a t))) :
    ∀ᶠ i in B.U, ∀ arc,
      (∀ t u v, ComplexDigits.dual (e arc t i) (u + v) =
        ComplexDigits.dual (e arc t i) u + ComplexDigits.dual (e arc t i) v) ∧
      (dist (y arc false i) (run (ComplexDigits.dual (e arc false i)) (x false i)) +
        dist (run (ComplexDigits.dual (e arc true i)) (x true i)) (y arc true i)) /
          (ScaleCap.width * √(Real.log (K.height i))) < budget := by
  refine eventually_all.mpr fun arc => ?_
  refine Filter.Eventually.and (.of_forall fun _ _ => (ComplexDigits.act _).map_add) ?_
  have h (t) : B.QuasiAdditiveEquiv (fun i => ComplexDigits.dual (e arc t i)) :=
    .addEquiv fun i =>
      { toEquiv := ComplexDigits.dual (e arc t i)
        map_add' := (ComplexDigits.act _).map_add }
  refine eventually_outer_endpoint_room fit hx (hy arc) _ h ?_
  rw [LimitState.distRoot_self, LimitState.distRoot_self, zero_add, ← map_zero (algebraMap ℝ _)]
  refine (algebraMap_strictMono _).lt_iff_lt.mpr (mul_pos hb ?_)
  rw [rig_width]
  norm_num

/-- A measured endpoint given by either flag can use its own capped
representative. When the two flags agree up to the integral change of
marking at the scale of the measurement, the combined outer error is
smaller than any positive allowance on the retained samples. -/
theorem eventually_calendar_endpoint_room [StateSpace.Facts] {ι : Type} {B : ScaledFamily ι}
    {K S : LogScale B.U} {N R E : ℕ} {η ρ budget : ℝ} {s : Shape}
    (F : Measurement B K S N R η) (fit : MatrixModels.Fits B K N R)
    (hρ : 0 < ρ) (size : 10 * E + 10 * s.R ≤ N) (hb : 0 < budget)
    {x y : Bool → ι → GL s.Wire ℂ}
    (hx : ∀ t, ∀ᶠ i in B.U, s.GradedGLBounds (2 * ρ * K.height i ^ 9) E (x t i))
    (hy : ∀ t, ∀ᶠ i in B.U, s.GradedGLBounds (2 * ρ * K.height i ^ 9) E (y t i))
    (m : Bool → ι → GL s.Wire ℤ) {H : ι → ℝ}
    (grow : Tendsto (fun i => H i / K.height i) B.U atTop)
    (close : ∀ t, ∀ᶠ i in B.U, s.Close (H i)
      (GeneralLinearGroup.map (Int.castRingHom ℂ) (m t i) * x t i) (y t i)) :
    let x' := fun t => calendarPoint (F.x (s.series (10 * E) B.U (x t)))
    let y' := fun t => calendarPoint (F.x (s.series (10 * E) B.U (y t)))
    let e := fun t i => ComplexDigits.iDual (screen K R i) (m t i)
    ∀ᶠ i in B.U, (dist (y' false i) (run (e false i) (x' false i)) +
        dist (run (e true i) (x' true i)) (y' true i)) /
          (ScaleCap.width * √(Real.log (K.height i))) < budget := by
  intro x' y' e
  have hk (i : ι) : 0 < K.height i := zero_lt_two.trans_le (fit.two_le i)
  have he (t : Bool) : B.QuasiAdditiveEquiv (e t) := .addEquiv fun i =>
    { toEquiv := e t i
      map_add' := (ComplexDigits.iAct _ (m t i)⁻¹.valᵀ).map_add }
  refine eventually_outer_endpoint_room fit
    (fun t => calendarPoint_represents (F.bandDial (calendar_tame hρ hk F.midscale K.dial size (hx t))))
    (fun t => calendarPoint_represents (F.bandDial (calendar_tame hρ hk F.midscale K.dial size (hy t))))
    e he ?_
  rw [← calendar_relabel_of_rate F hρ hk size (hx false) (hy false) (m false) grow (close false),
    ← calendar_relabel_of_rate F hρ hk size (hx true) (hy true) (m true) grow (close true),
    LimitState.distRoot_self, LimitState.distRoot_self, zero_add, ← map_zero (algebraMap ℝ _)]
  refine (algebraMap_strictMono _).lt_iff_lt.mpr (mul_pos hb ?_)
  rw [rig_width]
  norm_num

section Markings

variable {shape : Shape} {N n : ℕ} [NeZero N] {v : Fin (n + 2) → ℕ → shape.Q → ℂ}
    (f r : ∀ a j, Endpoint N (point (v a j)))

/-- The four outer changes of marking can be held fixed on one set of days
in the thermal ultrafilter. The markings at the interior vertices can vary. -/
theorem eventually_constant_endpoint_turns (U : Ultrafilter ℕ) :
    ∃ e : Bool → Bool → GL shape.Wire (ZMod N), ∀ᶠ j in U, ∀ arc a,
      between (s := shape) (marking N (v (Link.pathEnd n a) j))
        (roots arc (vertex v f r j (Link.pathEnd n a))) = e arc a := by
  let : Finite (GL shape.Wire (ZMod N)) := Finite.of_injective _ Units.val_injective
  refine Ultrafilter.eventually_exists_iff.mp (.of_forall fun j => ?_)
  exact ⟨fun arc a => between (s := shape) (ScalarSteps.marking N (v (Link.pathEnd n a) j))
    (roots arc (vertex v f r j (Link.pathEnd n a))), fun _ _ => rfl⟩

end Markings

end SectionConjecture.LogBound.PriceChange

namespace SectionConjecture.LogBound

open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Presentation Circuit CAT Filter
open HodgeBounds HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Construction BoundaryCosts ProductDisks
open ScalarSteps Matrix PadicSchanuel Polylogarithm FourierFrames
open TorusPaths TorusActions TorusCovariance ShiftedLattice Leakage
open OAI.AlgebraicGeometry.ZilberPink.Grid
open PriceChange.TerminalBudget.Schedule
open scoped Alphabet

local instance : InterpolationSystem := recovery.sky
local instance : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance : Arena.Facts := Arena.Facts.holds

variable {k α ε δ : ℝ} {w : Regime} {c : GateScale k} [c.fuel.Policy]
    [Fact (FlagTests.FlagTemplateLaws c.fuel.C)]
    {I : c.fuel.SynchronizedShift c.fuel.A} {M : ℕ → Reg ℕ} {s : Seeds I M w α}
    {Z : Type} [AddCommGroup Z] {z : c.fuel.A Z} (l : Link s z ε)

/-- Pay the discrepancies of the two measured references from the actual
split and transported targets on this sample. The strict comparison is in
exactly the units used by `Link.paid_path_at_targets`. -/
theorem Link.outer_room_at_targets {shape : Shape} {N n : ℕ} [NeZero N]
    (pc : GL shape.Wire (ZMod N) →* Equiv.Perm s.Y')
    (x : Fin (n + 2) → c.fuel.A s.Y') (y : Bool → Bool → c.fuel.A s.Y')
    {v : Fin (n + 2) → ℕ → shape.Q → ℂ} (f r : ∀ a j, Endpoint N (point (v a j)))
    (e : Bool → Bool → GL shape.Wire (ZMod N))
    (turns : ∀ᶠ j in c.pod.W.thermalScale.U, ∀ arc a,
      between (s := shape) (marking N (v (Link.pathEnd n a) j))
        (roots arc (vertex v f r j (Link.pathEnd n a))) = e arc a)
    {budget : ℝ}
    (sample : ∀ arc, (dist (y arc false) (run (pc (e arc false)) (x (Link.pathEnd n false))) +
        dist (run (pc (e arc true)) (x (Link.pathEnd n true))) (y arc true)) /
          (ScaleCap.width * √(Real.log k)) < budget)
    (targets : ∀ arc, (dist s.y' (y arc false) + dist (y arc true) l.v) /
      (ScaleCap.width * √(Real.log k)) ≤ 7 * ε / 128 - δ - budget) :
    ∀ arc, ∀ᶠ j in c.pod.W.thermalScale.U,
      let perm := fun a => pc (between (s := shape) (marking N (v (Link.pathEnd n a) j))
        (roots arc (vertex v f r j (Link.pathEnd n a))))
      (dist s.y' (run (perm false) (x (Link.pathEnd n false))) +
        dist (run (perm true) (x (Link.pathEnd n true))) l.v) /
          (ScaleCap.width * √(Real.log k)) < 7 * ε / 128 - δ := by
  have hk : 1 < k := lt_of_lt_of_le (by norm_num) c.large
  have hw : 0 < ScaleCap.width * √(Real.log k) := by
    rw [rig_width]
    exact mul_pos (by norm_num) (Real.sqrt_pos.mpr (Real.log_pos hk))
  intro arc
  filter_upwards [turns] with j hj
  dsimp only
  rw [hj arc false, hj arc true]
  have cost := add_le_add
    (dist_triangle s.y' (y arc false) (run (pc (e arc false)) (x (Link.pathEnd n false))))
    (dist_triangle (run (pc (e arc true)) (x (Link.pathEnd n true))) (y arc true) l.v)
  have bound := div_le_div_of_nonneg_right cost hw.le
  simp only [add_div] at bound ⊢
  have h := sample arc
  have refs := targets arc
  simp only [add_div] at h refs
  linarith only [h, refs, bound]

end SectionConjecture.LogBound
