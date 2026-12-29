import SectionConjecture.LogBound.LegendreBlock.CMFibreChart
import SectionConjecture.LogBound.TateSeeds.CMFrameRays
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# A single tangential marking for the common logarithmic chart

Trmark 163–220 and fxstart 47–57. Choose the shaft through the
prescribed lift, once per centre. On the entire smaller half-plane
the two lifts coincide as marks. The logarithm used to evaluate the
private scalar root is still the full logarithm of the common sample.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section

namespace SectionConjecture.LogBound.LegendreBlock.FibreChart

open OAI.AlgebraicGeometry.ZilberPink Transport FlagGeneration.CurveDetection
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds FourierGates
open MarkedSystems MarkedSystems.Puiseux MarkedCharts MovingGates.Vertical
open SeedEstimates SeedEstimates.CuspRoute.ScalarFrame
open scoped ContinuousMap unitInterval

/-- Convert the parameter of the tangential ray into the logarithm
used by the hyperbolic chart. -/
def logAt (τ : ℂ) : ℂ := 2 * Real.pi * Complex.I * τ

/-- Apply the argument function just once, on the common root. -/
def samplePhase (E : ℕ+) (S : Bool → ℝ) (θ : Circle) : ℂ :=
  HodgeMetric.logRay (S false) + ((E.val * Complex.arg θ / (2 * Real.pi) : ℝ) : ℂ)

theorem samplePhase_eq (ℓ : PrescribedBranch ℂ) (θ : Spin) :
    samplePhase ℓ.d ℓ.S (θ false) = M5.cuspLog ℓ (M5.rootAngle ℓ θ) := rfl

theorem sample_root (E : ℕ+) (S : Bool → ℝ) (θ : Circle) :
    q (samplePhase E S θ / E.val) = MovingGates.Vertical.vertical E S θ := by
  let ℓ : PrescribedBranch ℂ :=
    ⟨E, _, Complex.isPrimitiveRoot_exp E.val E.pos.ne', S⟩
  have h := M5.phase_root ℓ (fun _ => θ)
  rw [M5.phase_turn] at h
  exact h

theorem sample_point (E : ℕ+) (S : Bool → ℝ) (θ : Circle) :
    q (samplePhase E S θ) = MovingGates.Vertical.vertical E S θ ^ E.val := by
  rw [← q_div_pow (samplePhase E S θ) E, sample_root]

theorem sample_size (E : ℕ+) (S : Bool → ℝ) (θ : Circle) :
    ‖q (samplePhase E S θ)‖ = Real.exp (-S false) := by
  rw [sample_point, root_size]

/-- Recover the scalar root at the given depth, including its phase.
The unused depth and the unused angle do not enter the comparison. -/
theorem private_root {E e b : ℕ+} (divides : E = e * b)
    {S S' : Bool → ℝ} (depth : S' false = S false) (θ : Circle) :
    q (samplePhase E S θ / e.val) = MovingGates.Vertical.vertical e S' (θ ^ b.val) := by
  have scale (τ : ℂ) : τ / e.val = τ / E.val * b.val := by
    have nz : (b.val : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr b.pos.ne'
    rw [divides]
    change τ / e.val = τ / ((e.val * b.val : ℕ) : ℂ) * b.val
    rw [Nat.cast_mul, ← div_div, div_mul_cancel₀ _ nz]
  rw [scale, q_mul_nat, sample_root, divides, vertical_project]
  rw [MovingGates.Vertical.vertical, MovingGates.Vertical.vertical, depth]

variable {H : Hall} {C : Cage H} {T : Type} [TopologicalSpace T]
    {P : MarkedLines T} {π : T → H.Pt} {t : T} {ρ : ℝ} {w : ℂ} {y : P.Y}
    (D : FibreChart P t ρ w y)
    (p : HallFrames.Placement C P (fun t => (π t).toRingHom))

include D p in
/-- The placement identifies the deleted points. In particular the
same small half-plane works at every centre, before choosing levels. -/
theorem good_of_room (hc : C.cusp) {x : H.Mark} (hx : H.loc x = π t)
    {τ : ℂ} (small : ‖q τ‖ < min 1 ρ) : C.Good x τ := by
  rw [Cage.Good, hx, Cage.lt_r_iff]
  obtain ⟨h₁, hρ⟩ := lt_min_iff.mp small
  refine ⟨h₁, fun i hi ne => ?_⟩
  by_contra! le
  have u := C.sep i hi 0 hc ne
  rw [sub_zero] at u
  have mem := D.room (π t i) (le.trans_lt hρ) ((u.map (π t).toRingHom).ne_zero)
  exact (p.mem t _).mp mem ⟨i, hi⟩ rfl

/-- Equality on the covering space retains the choice at the working
mark, even after arbitrarily many turns of the logarithm. -/
structure Aligned where
  x : H.Mark
  atLoc : H.loc x = π t
  shaft : C.TangentialMarking
  same : ∀ τ, ‖q τ‖ < min 1 ρ → shaft.atZ x τ = p.mark (D.mark (logAt τ))

theorem exists_aligned (hc : C.cusp) (hρ : 0 < ρ) : Nonempty (D.Aligned p) := by
  obtain ⟨x, hx⟩ := H.surjective (π t)
  let K := sector (min 1 ρ)
  have hr : 0 < min 1 ρ := lt_min one_pos hρ
  letI : SimplyConnectedSpace K := sector_simplyConnected hr
  have inside (z : K) : ‖q z.val‖ < min 1 ρ := z.property
  have small (z : K) : ‖Complex.exp (logAt z.val)‖ < ρ := (lt_min_iff.mp (inside z)).2
  have ok (z : K) : C.Good x z.val := D.good_of_room p hc hx (inside z)
  let i : C(K, C.sky) := ⟨fun z : K => ⟨(x,z.val), ok z⟩, by fun_prop⟩
  have cont : Continuous (fun z : K => D.lift (logAt z.val)) :=
    D.cont.comp_continuous (f := fun z : K => logAt z.val) (by unfold logAt; fun_prop) small
  let g : C(K, C.W.Mark) := ⟨fun z : K => p.mark (D.mark (logAt z.val)),
    p.mark.continuous.comp (D.sheet.loft.continuous.comp cont)⟩
  have loc (z : K) : C.W.loc (g z) = C.skyPt (i z) := by
    apply C.pt_ext
    · refine Eq.trans ?_ (C.ptBase _ _ (C.disk_clear (q_ne _) (ok z))).symm
      apply Sol.ext
      intro a
      change C.W.loc (p.mark (D.mark (logAt z.val))) (algebraMap H.A C.B a) = H.loc x a
      have h : π (P.base (D.mark (logAt z.val))) = H.loc x :=
        (congrArg π (D.base (logAt z.val))).trans hx.symm
      exact (p.base _ a).trans (DFunLike.congr_fun h a)
    · exact (p.val (D.mark (logAt z.val))).trans ((D.z_eq (small z)).trans
        (C.ptW _ _ (C.disk_clear (q_ne _) (ok z))).symm)
  obtain ⟨a⟩ := (inferInstance : Nonempty K)
  obtain ⟨U, ha⟩ := C.exists_shaft_through hc (i a) (g a) (loc a)
  have same : U.onSky ∘ i = g :=
    C.W.covering.eq_of_comp_eq (U.onSky.continuous.comp i.continuous) g.continuous
      (funext fun z => (U.loc_onSky (i z)).trans (loc z).symm) a ha
  exact ⟨⟨x, hx, U, fun τ h => congrFun same ⟨τ, h⟩⟩⟩

variable {D p} (A : D.Aligned p) {τ : ℂ} (small : ‖q τ‖ < min 1 ρ)

/-- A marked ray chosen before any scalar frame, route or column. -/
def Aligned.ray : MarkedRay C.W (CuspLine.edge C A.shaft.cusp) (H.loc A.x).toRingHom :=
  markedRay A.shaft A.x (D.good_of_room p A.shaft.cusp A.atLoc small)

theorem Aligned.endpoint :
    (A.ray small).lift 1 = p.mark (D.mark (logAt τ)) ∧ (A.ray small).ray.z 1 = τ := by
  have h := markedRay_end A.shaft A.x (D.good_of_room p A.shaft.cusp A.atLoc small)
  exact ⟨h.1.trans (A.same τ small), h.2⟩

/-- The same chart also gives every mark in the open radial segment. -/
theorem Aligned.along (i : I) (hi : 0 < i) :
    (A.ray small).lift i = p.mark (D.mark (logAt (rayLog τ i))) := by
  change A.shaft.atZ A.x (rayLog τ i) = _
  apply A.same (rayLog τ i)
  rw [q_rayLog τ i hi, norm_mul, Complex.norm_real, Real.norm_of_nonneg i.property.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) i.property.2).trans_lt small

end SectionConjecture.LogBound.LegendreBlock.FibreChart
end
