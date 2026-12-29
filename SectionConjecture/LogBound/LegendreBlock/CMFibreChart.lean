import SectionConjecture.LogBound.LegendreBlock.CMCommonCircle
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CalibrationTransfer
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.DiskLiftProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.PuncturedDomainsProofs
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Homotopy.Lifting

/-!
# A logarithmic chart through a prescribed working mark

Trmark 163–220 and fxstart 47–57. Lift the exponential on the whole
left half-plane on which the punctures have been cleared. The lift
at the working point is prescribed. Changing the root order or the
phase only changes the starting point of the hyperbolic marking.
There is no assertion of a single-valued section on the circle.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section

namespace SectionConjecture.LogBound.LegendreBlock

open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds SurfaceMetric
open MumfordTate.H Filter Topology MovingGates.Vertical
open scoped UpperHalfPlane

variable {T : Type} [TopologicalSpace T] {P : MarkedLines T}
    {t : T} {ρ : ℝ} {w : ℂ} {y : P.Y}

/-- The same hyperbolic cover and the same lift to the marking space
are used at the working mark and at all subsequent logarithms. -/
structure FibreChart (P : MarkedLines T) (t : T) (ρ : ℝ) (w : ℂ) (y : P.Y) where
  room : ∀ u : ℂ, ‖u‖ < ρ → u ≠ 0 → u ∈ P.U t
  sheet : HyperbolicMarking P t
  atStart : sheet.atMark = y
  lift : ℂ → ℍ
  initial : lift (Complex.log w) = sheet.start
  cont : ContinuousOn lift {z : ℂ | ‖Complex.exp z‖ < ρ}
  point : ∀ z, ‖Complex.exp z‖ < ρ → (sheet.p (lift z)).val = Complex.exp z

namespace FibreChart

private theorem convex_logs (hρ : 0 < ρ) : Convex ℝ {z : ℂ | ‖Complex.exp z‖ < ρ} := by
  have eq : {z : ℂ | ‖Complex.exp z‖ < ρ} = {z : ℂ | z.re < Real.log ρ} := by
    ext z
    change ‖Complex.exp z‖ < ρ ↔ z.re < Real.log ρ
    rw [Complex.norm_exp, Real.lt_log_iff_exp_lt hρ]
  rw [eq]
  exact convex_halfSpace_re_lt _

theorem exists_of_start (punctured : P.Punctured)
    (room : ∀ u : ℂ, ‖u‖ < ρ → u ≠ 0 → u ∈ P.U t)
    (hw : ‖w‖ < ρ) (hw₀ : w ≠ 0) (start : P.co y = (t,w)) :
    Nonempty (FibreChart P t ρ w y) := by
  let := Plank.holds
  obtain ⟨s, hs⟩ := punctured.stands t y (congrArg Prod.fst start)
  let U := {z : ℂ | ‖Complex.exp z‖ < ρ}
  have hρ : 0 < ρ := (norm_nonneg w).trans_lt hw
  have ho : IsOpen U := isOpen_lt Complex.continuous_exp.norm continuous_const
  have hc : Convex ℝ U := convex_logs hρ
  let z₀ : U := ⟨Complex.log w, by
    change ‖Complex.exp (Complex.log w)‖ < ρ
    rwa [Complex.exp_log hw₀]⟩
  letI := hc.contractibleSpace ⟨z₀.val, z₀.property⟩
  letI := ho.locallyPathConnectedSpace
  let f : C(U, P.U t) := ⟨fun z =>
    ⟨Complex.exp z.val, room _ z.property (Complex.exp_ne_zero _)⟩,
    (Complex.continuous_exp.comp continuous_subtype_val).subtype_mk _⟩
  have h₀ : s.p s.start = f z₀ := by
    apply Subtype.ext
    change (s.p s.start).val = Complex.exp (Complex.log w)
    rw [Complex.exp_log hw₀, ← s.loft.coord]
    change P.z s.atMark = _
    rw [hs]
    exact congrArg Prod.snd start
  obtain ⟨a, a₀, ha⟩ := (s.fleet.cover.existsUnique_continuousMap_lifts f z₀ s.start h₀).exists
  let g := Function.extend Subtype.val (fun z : U => a z) (fun _ => s.start)
  have hg (z : U) : g z = a z := Subtype.val_injective.extend_apply _ _ z
  refine ⟨⟨room, s, hs, g, (hg z₀).trans a₀, ?_, ?_⟩⟩
  · apply continuousOn_iff_continuous_domRestrict.mpr
    exact a.continuous.congr (fun z => (hg z).symm)
  · intro z hz
    rw [show g z = a ⟨z,hz⟩ from hg ⟨z,hz⟩]
    exact congrArg Subtype.val (congrFun ha ⟨z,hz⟩)

variable (D : FibreChart P t ρ w y)

def atLog (z : ℂ) : HyperbolicMarking P t := { D.sheet with start := D.lift z }

def mark (z : ℂ) : P.Y := (D.atLog z).atMark

theorem start : D.mark (Complex.log w) = y := by
  change D.sheet.loft.mark (D.lift _) = _
  rw [D.initial]
  exact D.atStart

theorem base (z : ℂ) : P.base (D.mark z) = t := D.sheet.loft.base _

theorem z_eq {z : ℂ} (hz : ‖Complex.exp z‖ < ρ) :
    P.z (D.mark z) = Complex.exp z := (D.sheet.loft.coord _).trans (D.point z hz)

/-- Lift one logarithmic period once. Uniqueness gives the same
deck transformation at every point of the half-plane. -/
theorem period {z₀ : ℂ} (hz₀ : ‖Complex.exp z₀‖ < ρ)
    {p : ℂ} (hp : Complex.exp p = 1) :
    ∃ γ : SurfaceMetric.deck D.sheet.p, ∀ z, ‖Complex.exp z‖ < ρ →
      D.lift (z + p) = γ.val (D.lift z) := by
  let := Hull.holds
  let U := {z : ℂ | ‖Complex.exp z‖ < ρ}
  let u : U := ⟨z₀, hz₀⟩
  have hc : Convex ℝ U := convex_logs ((norm_nonneg _).trans_lt hz₀)
  letI := hc.contractibleSpace ⟨z₀, hz₀⟩
  have turn (z : ℂ) : Complex.exp (z + p) = Complex.exp z := by
    rw [Complex.exp_add, hp, mul_one]
  have inside (z : U) : ‖Complex.exp (z.val + p)‖ < ρ := by
    rw [turn]
    exact z.property
  have same (z : U) : D.sheet.p (D.lift z) = D.sheet.p (D.lift (z.val + p)) := by
    apply Subtype.ext
    rw [D.point z.val z.property, D.point _ (inside z), turn]
  have reg : SurfaceMetric.Reg D.sheet.p := Hull.model_reg D.sheet.fleet.toModel
  obtain ⟨γ, hγ⟩ := reg.transitive (same u)
  have eq : (fun z : U => γ.val (D.lift z)) = (fun z : U => D.lift (z.val + p)) := by
    refine reg.cover.eq_of_comp_eq (γ.val.continuous.comp D.cont.domRestrict)
      (D.cont.comp_continuous (continuous_subtype_val.add continuous_const) inside) ?_ u hγ
    exact funext fun z => (deck_act γ _).trans (same z)
  exact ⟨γ, fun z hz => (congrFun eq ⟨z,hz⟩).symm⟩

/-- A winding of any nonnegative order has a fixed integral matrix
for each block. The deck element is common to the entire list, even
if blocks are added after choosing the sheet. -/
theorem turns {z₀ : ℂ} (hz₀ : ‖Complex.exp z₀‖ < ρ)
    {p : ℂ} (hp : Complex.exp p = 1) :
    ∃ γ : SurfaceMetric.deck D.sheet.p, ∀ (n : ℕ) (z : ℂ), ‖Complex.exp z‖ < ρ →
      D.lift (z + n * p) = (γ ^ n).val (D.lift z) ∧
      ∀ {I : Type} [Fintype I] [DecidableEq I] (b : MarkedBlock P I),
        ∃ q : P.co (D.mark z) = P.co (D.mark (z + n * p)),
          b.change (D.mark z) (D.mark (z + n * p)) q = (D.sheet.mon b γ) ^ n := by
  obtain ⟨γ, one⟩ := D.period hz₀ hp
  refine ⟨γ, ?_⟩
  intro n z hz
  have lifted : D.lift (z + n * p) = (γ ^ n).val (D.lift z) := by
    induction n with
    | zero => rw [Nat.cast_zero, zero_mul, add_zero, pow_zero] <;> rfl
    | succ n ih =>
      have inside : ‖Complex.exp (z + n * p)‖ < ρ := by
        rwa [Complex.exp_add, Complex.exp_nat_mul, hp, one_pow, mul_one]
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, one _ inside, ih, pow_succ'] <;> rfl
  refine ⟨lifted, ?_⟩
  intro I _ _ b
  have mark_eq : D.mark (z + n * p) = D.sheet.loft.mark ((γ ^ n).val (D.lift z)) :=
    congrArg D.sheet.loft.mark lifted
  rw [mark_eq]
  exact ⟨D.sheet.co_deck (γ ^ n) (D.lift z),
    (D.sheet.mon_eq b (γ ^ n) (D.lift z)).symm.trans (map_pow _ _ _)⟩

/-- One lift works for all blocks on this line and for both endpoint
tests. No new marking is chosen to establish horizontality. -/
theorem horizontal {I : Type} [Fintype I] [DecidableEq I]
    {b : MarkedBlock P I} {E : ArchChart b} {N : ℕ} (plays : E.Plays N)
    {z : ℂ} (hz : ‖Complex.exp z‖ < ρ) : VHS.Horizontal (E.F ∘ D.mark) z := by
  have ho : IsOpen {v : ℂ | ‖Complex.exp v‖ < ρ} :=
    isOpen_lt Complex.continuous_exp.norm continuous_const
  refine plays.horizontal D.mark z
    (D.sheet.loft.continuous.continuousAt.comp (D.cont.continuousAt (ho.mem_nhds hz)))
    (.of_forall fun v => (D.base v).trans (D.base z).symm) ?_
  refine (analyticAt_cexp (z := z)).congr ?_
  filter_upwards [ho.mem_nhds hz] with v hv
  exact (D.z_eq hv).symm

/-- The exponential scale in the profile bound is that of the
unsquared pass parameter. Any logarithm of it gives the same clearance. -/
theorem admits {z : ℂ} {k C H : ℝ} (hk : 0 ≤ k) (hC : 0 < C)
    (hH : max 1 C ≤ H) (size : ‖Complex.exp z‖ = Real.exp (-(C*k/2)))
    (small : 2 * Real.exp (-(C*k/2)) < ρ) :
    P.Admits H k (D.mark z) := by
  have pos := Real.exp_pos (-(C*k/2))
  have hz : ‖Complex.exp z‖ < ρ := by rw [size]; linarith
  have le : Real.exp (-H*k) ≤ ‖Complex.exp z‖ := by
    rw [size, Real.exp_le_exp, neg_mul]
    linarith [mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) C |>.trans hH) hk,
      mul_nonneg hC.le hk]
  constructor
  · rw [D.z_eq hz, size]
    refine le_trans (Real.exp_le_one_iff.mpr ?_) ((le_max_left _ _).trans hH)
    exact neg_nonpos.mpr (by positivity)
  · rw [D.z_eq hz, D.base]
    intro u hu
    rw [Metric.mem_ball] at hu
    have dist_lt := hu.trans_le le
    apply D.room
    · rw [dist_eq_norm] at dist_lt
      linarith [norm_le_insert' u (Complex.exp z)]
    · rintro rfl
      rw [dist_zero_left] at dist_lt
      exact (lt_irrefl _) dist_lt

/-- A single threshold works for all orders, phases and turns. -/
theorem root_room (hρ : 0 < ρ) {C : ℝ} (hC : 0 < C) :
    ∀ᶠ k : ℝ in atTop, 0 ≤ k ∧ 2 * Real.exp (-(C*k/2)) < ρ := by
  have grow : Tendsto (fun k : ℝ => C*k/2) atTop atTop :=
    (tendsto_id.const_mul_atTop hC).atTop_div_const (by norm_num)
  have shrink : Tendsto (fun k : ℝ => Real.exp (-(C*k/2))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp grow
  filter_upwards [eventually_ge_atTop 0, shrink.eventually (gt_mem_nhds (half_pos hρ))]
    with k hk small
  change Real.exp (-(C*k/2)) < ρ/2 at small
  exact ⟨hk, by linarith⟩

theorem root_size (E : ℕ+) (S : Bool → ℝ) (θ : Circle) :
    ‖vertical E S θ ^ E.val‖ = Real.exp (-S false) := by
  rw [vertical_pow, norm_div, Circle.norm_coe, div_one, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]

/-- The root of any one block gives the same point of the line. -/
theorem project {E e b : ℕ+} (he : E = e*b) (S : Bool → ℝ) (θ : Circle) :
    vertical E S θ ^ E.val = vertical e S (θ ^ b.val) ^ e.val := by
  subst E
  rw [← vertical_project, ← pow_mul, Nat.mul_comm b.val] <;> rfl

end FibreChart
end SectionConjecture.LogBound.LegendreBlock
end
