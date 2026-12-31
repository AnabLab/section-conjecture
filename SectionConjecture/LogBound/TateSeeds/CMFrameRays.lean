import SectionConjecture.LogBound.TateSeeds.CMFrameAnnulus
import SectionConjecture.LogBound.SeedEstimates.CuspLine
import SectionConjecture.LogBound.SeedEstimates.CuspPhase
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.Degeneration

/-!
# The radial marking at the scalar sample

Trmark 194–220 and 389–395. Read the same ticket along the actual
marked radial segments on the original cage. The full logarithm is
used on these rays. All powers and levels can use the same rays.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CuspRoute.ScalarFrame

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open Tangent Transport FlagGeneration.CurveDetection
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel
open MarkedSystems HodgeBounds PeriodCalibration MarkedCharts
open DiagramBounds FourierGates VolumeComparison Puiseux MovingGates
open MovingGates.Vertical Adapter BoundaryCosts.Physical
open scoped Grid Alphabet Classical

variable {H : Hall} {C : Cage H} (T : C.TangentialMarking) (x : H.Mark)

section Ray

open scoped unitInterval

private theorem radial_inside {τ : ℂ} (hτ : C.Good x τ) (i : I) :
    ‖((i : ℝ) : ℂ) * MarkedSystems.Puiseux.q τ‖ < C.r (H.loc x) := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg i.property.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) i.property.2).trans_lt hτ

private theorem radial_clear {τ : ℂ} (hτ : C.Good x τ) :
    CuspLine.Clear C (fun _ => (H.loc x).toRingHom) τ := by
  intro i f hf ne eq
  have small := radial_inside x hτ i
  rw [eq] at small
  exact lt_irrefl _ ((C.lt_r_iff.mp small).2 f hf ne)

private theorem radial_good {τ : ℂ} (hτ : C.Good x τ) (i : I) (hi : 0 < i) :
    C.Good x (rayLog τ i) := by
  rw [Cage.Good, q_rayLog τ i (show 0 < (i : ℝ) from hi)]
  exact radial_inside x hτ i

private theorem log_cont (τ : ℂ) :
    ContinuousOn (rayLog τ) (Set.Ioi (0 : I)) := by
  refine continuousOn_const.add (ContinuousOn.div_const
    (Complex.continuous_ofReal.comp_continuousOn (f := fun i : I => Real.log i) ?_) _)
  apply continuous_subtype_val.continuousOn.log
  exact fun i hi e => (show (0 : ℝ) < i from hi).ne' e

/-- On the open part of the segment the lift is the given logarithmic
marking throughout. No choices of a path lift depend on the level. -/
def markedRay {τ : ℂ} (hτ : C.Good x τ) :
    MarkedRay C.W (CuspLine.edge C T.cusp) (H.loc x).toRingHom := by
  let c := radial_clear x hτ
  let a := CuspLine.radial C T.cusp c
  let m (i : I) := T.atZ x (rayLog τ i)
  have along (i : I) (hi : 0 < i) :
      a.point i = (C.W.eval (m i)).comp (CuspLine.edge C T.cusp).loc := by
    have ok := radial_good x hτ i hi
    apply (CuspLine.filled C T.cusp).hom_ext
    · intro f
      change (CuspLine.radial C T.cusp c).point i _ =
        C.W.loc (m i) (CuspLine.puncture C T.cusp _)
      rw [CuspLine.radial_base, CuspLine.puncture_base]
      exact (DFunLike.congr_fun (T.base _ _ ok) f).symm
    · change (CuspLine.radial C T.cusp c).point i (CuspLine.edge C T.cusp).t =
        C.W.loc (m i) (CuspLine.puncture C T.cusp (CuspLine.filled C T.cusp).w)
      rw [CuspLine.radial_time, CuspLine.puncture_w]
      exact ((T.w _ _ ok).trans (q_rayLog τ i hi)).symm
  refine ⟨a, m, ?_, along, ⟨?_, along 1 zero_lt_one, ?_, ?_, ?_⟩⟩
  · exact T.continuous.comp (f := fun i => (x, rayLog τ i))
      (continuousOn_const.prodMk (log_cont τ)) (fun i hi => radial_good x hτ i hi)
  · apply (CuspLine.filled C T.cusp).hom_ext
    · intro f
      change (CuspLine.radial C T.cusp c).point 0 _ =
        (H.loc x).toRingHom ((CuspLine.filled C T.cusp).retraction _)
      rw [CuspLine.radial_base, PuncturedLineData.retraction_base]
    · change (CuspLine.radial C T.cusp c).point 0 (CuspLine.edge C T.cusp).t =
        (H.loc x).toRingHom ((CuspLine.edge C T.cusp).base (CuspLine.edge C T.cusp).t)
      rw [CuspLine.radial_time, Edge.zero, map_zero]
      simp
  · apply continuous_points.mpr
    apply (CuspLine.filled C T.cusp).continuous_family
    · intro f
      exact (continuous_const (y := (H.loc x).toRingHom f)).congr
        fun i => (CuspLine.radial_base C T.cusp c i f).symm
    · exact ((Complex.continuous_ofReal.comp continuous_subtype_val).mul
        (continuous_const (y := MarkedSystems.Puiseux.q τ))).congr
        fun i => (CuspLine.radial_time C T.cusp c i).symm
  · apply (log_cont τ).mono
    intro i hi
    exact lt_of_le_of_ne (show (0 : I) ≤ i from bot_le) fun he => hi (by
      change (CuspLine.radial C T.cusp c).point i (CuspLine.edge C T.cusp).t = 0
      rw [CuspLine.radial_time, ← he]
      simp)
  · intro i hi
    change MarkedSystems.Puiseux.q (rayLog τ i) =
      (CuspLine.radial C T.cusp c).point i (CuspLine.edge C T.cusp).t
    rw [CuspLine.radial_time]
    refine q_rayLog τ i (lt_of_le_of_ne i.property.1 (fun e => hi ?_))
    change (CuspLine.radial C T.cusp c).point i (CuspLine.edge C T.cusp).t = 0
    rw [CuspLine.radial_time, ← e, Complex.ofReal_zero, zero_mul]

theorem markedRay_end {τ : ℂ} (hτ : C.Good x τ) :
    (markedRay T x hτ).lift 1 = T.atZ x τ ∧ (markedRay T x hτ).ray.z 1 = τ := by
  change T.atZ x (rayLog τ 1) = T.atZ x τ ∧ rayLog τ 1 = τ
  simp [rayLog]

end Ray

variable {L : TensorBand} {w : CuspRoute Unit}
    {X : ArithmeticSystem 2 C.W L.n} {I : X.Integral}
    (F : ArithmeticSystem.TorsorFrame I) {n : ℕ}
    (level : TableLevel w.M C (F.T n)) {σ : qbar →+* ℂ}
    (st : w.Stops)
    (base : (H.loc x).toRingHom.comp level.base.toRingHom = σ.comp w.M.q)
    (cusp : level.base w.S.c = 0)
    (holes : level.base '' (w.S.C.holes : Set w.S.A) = (C.holes : Set H.A))

include base cusp holes in
/-- The same clearance that prices the excursion puts the entire
sample circle in the logarithmic sector of the original cage. -/
theorem good_of_clearance (hc : C.cusp)
    {Q : Pool} {S : Bool → ℝ}
    {wet : ∀ (θ : Circle) j f, Absolute σ (Q.tint S (pair 1 θ) ∘ cuspSlot) (w.fibre j f)}
    {k D : ℝ} (cl : Cleared wet k D)
    {τ : ℂ} (hz : ‖MarkedSystems.Puiseux.q τ‖ = Real.exp (-S false)) : C.Good x τ := by
  have read (f : w.S.A) : w.centre wet f = H.loc x (level.base f) :=
    RingHom.congr_fun (cl.base.trans base.symm) f
  have pos := Real.exp_pos (-S false)
  rw [Cage.Good, hz, Cage.lt_r_iff]
  refine ⟨by linarith only [pos, cl.small], ?_⟩
  intro i hi ne
  obtain ⟨j, hj, rfl⟩ := (show i ∈ level.base '' (w.S.C.holes : Set w.S.A) by
    rw [holes]; exact hi)
  have gap := cl.clear j hj
  rw [read, read, cusp, map_zero, sub_zero] at gap
  rcases gap with zero | bound
  · have u := C.sep (level.base j) hi 0 hc ne
    rw [sub_zero] at u
    exact ((u.map (H.loc x).toRingHom).ne_zero zero).elim
  · linarith only [pos, bound]

include st base cusp holes in
/-- A single nomination for this arithmetic frame at the fixed centre.
It supplies precisely the evaluation used by `Prescribed.on_ticket`
at every sampled phase of every compatible prescribed branch. -/
theorem at_samples :
    ∃ ticket : w.M.MixedMarking w.U,
    ∀ (ℓ : PrescribedBranch ℂ) (Q : Pool), Q.e = w.M.e → Q.e = ℓ.d →
    ∀ (wet : ∀ (θ : Circle) j f, Absolute σ (Q.tint ℓ.S (pair 1 θ) ∘ cuspSlot) (w.fibre j f))
      {k D : ℝ}, Cleared wet k D → ∀ (θ : Circle),
      let τ := M5.cuspLog ℓ (M5.rootAngle ℓ (pair 1 θ))
      ∃ ok : C.Good x τ, ∀ f, eval σ (Q.tint ℓ.S (pair 1 θ) ∘ cuspSlot)
        ((TateSeeds.fibre w.U).run (ticket.1 f)) =
          F.frame n ((markedRay T x ok).lift 1) (level.read f) := by
  obtain ⟨ticket, read⟩ := exists_ticket (L := L) (w := w) F level T x st base cusp
  refine ⟨ticket, ?_⟩
  intro ℓ Q order depth wet k D cl θ τ
  have root : arg (τ / w.M.e.val) = Q.tint ℓ.S (pair 1 θ) ∘ cuspSlot := by
    funext j
    cases j
    change MarkedSystems.Puiseux.q (τ / w.M.e.val) = vertical Q.e ℓ.S θ
    rw [← order, depth]
    have h := M5.phase_root ℓ (pair 1 θ)
    rw [M5.phase_turn] at h
    exact h
  have radius : ‖MarkedSystems.Puiseux.q τ‖ = Real.exp (-ℓ.S false) := by
    rw [← MarkedSystems.Puiseux.q_div_pow τ w.M.e]
    have h : MarkedSystems.Puiseux.q (τ / w.M.e.val) = vertical Q.e ℓ.S θ := congrFun root ()
    rw [h, ← order, vertical_pow, norm_div, Circle.norm_coe, div_one, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
  have ok := good_of_clearance (L := L) (w := w) x F level base cusp holes T.cusp cl radius
  have conv : Converges w σ (τ / w.M.e.val) := by
    intro f
    rw [root]
    exact wet θ 0 f
  refine ⟨ok, fun f => ?_⟩
  rw [(markedRay_end T x ok).1, ← root]
  exact read τ ok conv f

end SectionConjecture.LogBound.SeedEstimates.CuspRoute.ScalarFrame
end
