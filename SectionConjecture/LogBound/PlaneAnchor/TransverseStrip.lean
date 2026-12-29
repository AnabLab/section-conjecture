import SectionConjecture.LogBound.PlaneAnchor.PencilBoundary
import SectionConjecture.LogBound.PlaneAnchor.EulerResidue
import SectionConjecture.LogBound.PlaneAnchor.PlaneEuler
import SectionConjecture.LogBound.PlaneAnchor.PlaneFraction
import SectionConjecture.LogBound.PlaneAnchor.EulerFace
import SectionConjecture.LogBound.PlaneAnchor.PlotThrough
import SectionConjecture.LogBound.PlaneAnchor.PeriodOverlap
import SectionConjecture.LogBound.PlaneAnchor.SheetDerivative
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import SectionConjecture.LogBound.PlaneAnchor.ChartAnalytic
import SectionConjecture.LogBound.PlaneAnchor.StripFace
import SectionConjecture.LogBound.PlaneAnchor.TimeSlice
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.Evaluation

/-!
# The transverse residue in the adapted rows

The supplied section restricts the defining denominator to a unit on
the full face. In each chart use the original smooth marking, recording
a change of rows at the centre. The Euler equation and cancellation of
the poles apply in this marking. The same change then recovers the
residue equation for the prescribed nilpotent and the prescribed limit.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.PlaneAnchor.PlaneChart.Transverse

open Matrix Filter Topology
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients FlagGeneration.CurveDetection
open MarkedStrip
open scoped KaehlerDifferential Matrix.Norms.Elementwise

local notation "φ" => algebraMap ℚ ℂ

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {ι τ : Type} [Finite ι] [Finite τ] {S : AffineChart E} {z : ι → S.A}
    {f : MvPolynomial (Option τ) S.A} {P : PlaneChart S z f}
    {n : Type} [Fintype n] [DecidableEq n]
    {N : Matrix n n ℚ} {U : S.H.Pt → Matrix n n ℂ}
    {V : Panel 2 P.star.U.H n} {X : Coeff P.star.U.H n}

/-- The chart unit remains a unit after applying the supplied face map. -/
theorem fraction (D : P.ZeroSection) : P.FaceFraction := by
  apply P.face_fraction
  rw [← D.hρ]
  let := P.p.toRingHom.toAlgebra
  have := P.away
  exact (IsLocalization.Away.algebraMap_isUnit (S := P.Y.A) f).map D.ρ

omit [Finite ι] [Finite τ] in
/-- On all connected changes of marking, only the periods need be continuous. -/
theorem derivative (good : X.Good) (per : X.P = V.P) : SheetLaw V := by
  have h : ∃ ω, V.Fits ω := by
    refine ⟨X.omega, ?_⟩
    unfold Panel.Fits
    rw [← per]
    exact good.fits
  exact sheet_derivative V V.conn (Classical.epsilon_spec h)
    (fun a b e ha hb => period_overlap V a b e ha hb)

omit [Fintype n] [DecidableEq n] in
/-- The regular coefficients on each transverse disk determine one
matrix over the whole face, by entrywise polynomial division. -/
theorem descent (D : Hall) : DescentLaw D n := by
  intro G T hc he rat
  have entry (i j : n) : ∃ a : D.A, ∀ s : D.Pt, s a = T s 0 i j := by
    obtain ⟨p,q,k,hq,h⟩ := rat i j
    obtain ⟨_,a,_,_,ha⟩ := algebraic_face (fun s : D.Pt => s.toRingHom)
      (fun _ hz => hall_ext (S := D) fun s => (hz s).trans (map_zero s.toRingHom).symm)
      p q k hq (fun s w => T s w i j) (fun s => T s 0 i j)
      (fun s => (hc s i j).continuousWithinAt) (fun s => by
        filter_upwards [h s, he s] with w hw heq
        rw [heq]
        exact hw)
    exact ⟨a,ha⟩
  choose R hR using entry
  exact ⟨Matrix.of R, fun s => Matrix.ext fun i j => hR i j s⟩

open SectionConjecture.LogBound.PlaneAnchor.Transport (stripEval stripEval_zero)
open OAI.AlgebraicGeometry.ZilberPink.Transport (splice)

/-- The moving polynomial point is defined on the open where the denominator
is nonzero. Its restriction at zero is the given face map. -/
private theorem face_slice (D : P.ZeroSection) (s : (polyChart S τ).H.Pt) :
    ∃ d : (polyChart S τ).H.Pt × ℂ → P.Y.Pt, ∀ᶠ x in 𝓝 (s, (0 : ℂ)),
      ContinuousAt d x ∧ (d x).toRingHom.comp P.p.toRingHom = stripEval D.π x.1 x.2 := by
  classical
  let g (x : (polyChart S τ).H.Pt × ℂ) := stripEval D.π x.1 x.2
  have hg (a : MvPolynomial (Option τ) S.A) : Continuous (fun x => g x a) := by
    refine FaceLocation.continuous_eval (S := S)
      (b := fun x : (polyChart S τ).H.Pt × ℂ => D.π.pt x.1)
      (v := fun x => splice (faceFree x.1) x.2)
      (D.π.pt.continuous.comp continuous_fst) (fun j => ?_) a
    cases j with
    | none => exact continuous_snd
    | some j =>
      have proj : Continuous (fun x : (polyChart S τ).H.Pt × ℂ => x.1) := continuous_fst
      exact (Sol.continuous_iff _).mp proj (MvPolynomial.X (R := S.A) j)
  let := P.p.toRingHom.toAlgebra
  have := P.away
  let A := {x : (polyChart S τ).H.Pt × ℂ | g x f ≠ 0}
  have op : IsOpen A := isOpen_ne_fun (hg f) continuous_const
  have inside : (s, (0 : ℂ)) ∈ A := by
    change stripEval D.π s 0 f ≠ 0
    rw [stripEval_zero D.π D.hπ P D.ρ D.hρ s, RingHom.comp_apply]
    exact ((IsLocalization.Away.algebraMap_isUnit (S := P.Y.A) f).map
      (s.toRingHom.comp D.ρ)).ne_zero
  have unit (x : ↥A) : IsUnit (g x.val f) := (show g x.val f ≠ 0 from x.property).isUnit
  let q (x : ↥A) : P.Y.A →+* ℂ := IsLocalization.Away.lift f (unit x)
  have hq (x : ↥A) : (q x).comp P.p.toRingHom = g x.val :=
    IsLocalization.Away.lift_comp f (unit x)
  have comm (x : ↥A) (e : E) : q x (algebraMap E P.Y.A e) = algebraMap E ℂ e := by
    rw [← P.p.commutes]
    change ((q x).comp P.p.toRingHom) (algebraMap E (MvPolynomial (Option τ) S.A) e) = _
    rw [hq, IsScalarTower.algebraMap_apply E S.A (MvPolynomial (Option τ) S.A)]
    exact (MvPolynomial.eval₂Hom_C _ _ _).trans ((D.π.pt x.val.1).commutes' e)
  let y (x : ↥A) : P.Y.Pt := ⟨q x, comm x⟩
  have hy : Continuous y := by
    refine (Sol.continuous_iff y).mpr fun a => continuous_of_away f q (fun b => ?_) a
    change Continuous fun x : ↥A => ((q x).comp P.p.toRingHom) b
    simp only [hq]
    exact (hg b).comp continuous_subtype_val
  let d (x : (polyChart S τ).H.Pt × ℂ) := if hx : x ∈ A then y ⟨x, hx⟩ else P.Y.H.a
  have he (x : ↥A) : d x.val = y x := dite_eq_left x.property
  have hd : ContinuousOn d A :=
    continuousOn_iff_continuous_domRestrict.mpr (hy.congr fun x => (he x).symm)
  refine ⟨d, ?_⟩
  filter_upwards [op.mem_nhds inside] with x hx
  refine ⟨hd.continuousAt (op.mem_nhds hx), ?_⟩
  rw [he ⟨x, hx⟩]
  exact hq ⟨x, hx⟩

set_option maxHeartbeats 400000 in
/-- Keep the local change of rows alongside the strip, so that the
transverse residue can be read in the given adapted rows. -/
theorem at_face (D : P.ZeroSection) (h : P.Boundary V N U) (hu : ∀ x, IsUnit (U x))
    (s : (polyChart S τ).H.Pt) :
    ∃ T : MarkedStrip V (s, (0 : ℂ)) Prod.snd,
      P.Located T.mark (faceBase ∘ Prod.fst) (faceFree ∘ Prod.fst) (s, 0) Prod.snd ∧
      ∃ B : GL n ℂ, N.map φ * B.val = B.val * T.N.map φ ∧
        U (D.π.pt s) = B.val * T.U (s, 0) := by
  classical
  obtain ⟨d, hd⟩ := face_slice D s
  have time : ∀ᶠ x in 𝓝 (s, (0 : ℂ)), d x (P.p (MvPolynomial.X none)) = x.2 := by
    filter_upwards [hd] with x hx
    exact (RingHom.congr_fun hx.2 (MvPolynomial.X none)).trans
      (MvPolynomial.eval₂Hom_X' _ _ _)
  have base : P.x.pt (d (s, 0)) = D.π.pt s := by
    refine Sol.ext fun a => ?_
    rw [Hom.pt_apply, P.coeff]
    exact (RingHom.congr_fun hd.self_of_nhds.2 (MvPolynomial.C a)).trans
      (MvPolynomial.eval₂Hom_C _ _ _)
  obtain ⟨B, W, hW, reg⟩ := h.expansion (d (s, 0)) time.self_of_nhds
  have patch := hd.self_of_nhds.1.tendsto.eventually reg
  let mark (x : (polyChart S τ).H.Pt × ℂ) (u : ℂ) := Classical.epsilon fun t =>
    P.star.loc.pt (P.star.U.H.loc t) = d x ∧
      B.val.map φ * (V.P t).val = (1 + u • N.map φ) * W (d x)
  have read : ∀ᶠ x in 𝓝 (s, (0 : ℂ)), ∀ u, Puiseux.q u = x.2 →
      P.star.loc.pt (P.star.U.H.loc (mark x u)) = d x ∧
      B.val.map φ * (V.P (mark x u)).val = (1 + u • N.map φ) * W (d x) := by
    filter_upwards [patch, time] with x hx ht u hu
    exact Classical.epsilon_spec (hx.2 u (hu.trans ht.symm))
  have loc : P.Located mark (faceBase ∘ Prod.fst) (faceFree ∘ Prod.fst) (s, 0) Prod.snd := by
    unfold Located
    filter_upwards [read, hd] with x hx hdx u hu
    have e : D.π.pt x.1 = faceBase x.1 := by
      refine Sol.ext fun a => ?_
      change x.1 (D.π.ψ a) = x.1 (MvPolynomial.C a)
      rw [D.hπ]
      rfl
    change (P.star.loc.pt (P.star.U.H.loc (mark x u))).toRingHom.comp P.p.toRingHom = _
    rw [(hx u hu).1]
    refine hdx.2.trans ?_
    unfold stripEval
    rw [e]
    rfl
  have inv : B.inv.map φ * B.val.map φ = 1 := by
    rw [← Matrix.map_mul, B.inv_val, Matrix.map_one _ (map_zero _) (map_one _)]
  have cancel : B.val.map φ * B.inv.map φ = 1 := by
    rw [← Matrix.map_mul, B.val_inv, Matrix.map_one _ (map_zero _) (map_one _)]
  refine ⟨⟨mark, B.inv * N * B.val, ?_, fun x => B.inv.map φ * W (d x), ?_, ?_, ?_, ?_⟩,
    loc, GeneralLinearGroup.map φ B, ?_, ?_⟩
  · simp only [Matrix.mul_assoc, ← Matrix.mul_assoc B.val B.inv, B.val_inv, Matrix.one_mul,
      ← Matrix.mul_assoc N N, h.square, Matrix.zero_mul, Matrix.mul_zero]
  · rw [hW]
    exact (show IsUnit (B.inv.map φ) from
      (GeneralLinearGroup.map φ (B⁻¹)).isUnit).mul (hu _)
  · filter_upwards [hd, patch] with x hx hw
    exact (hw.1.comp hx.1).const_mul (B.inv.map φ)
  · filter_upwards [read] with x hx u hu
    exact P.star.inj ((hx u hu).1.trans (hx _ ((Puiseux.q_add_one u).trans hu)).1.symm)
  · filter_upwards [read] with x hx u hu
    have hj := congrArg (B.inv.map φ * ·) (hx u hu).2
    rw [← Matrix.mul_assoc, inv, Matrix.one_mul] at hj
    rw [hj, Matrix.map_mul, Matrix.map_mul, Matrix.add_mul, Matrix.one_mul,
      Matrix.smul_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.add_mul, Matrix.one_mul,
      Matrix.smul_mul]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (B.val.map φ) (B.inv.map φ),
      cancel, Matrix.one_mul]
  · change N.map φ * B.val.map φ = B.val.map φ * (B.inv * N * B.val).map φ
    rw [← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      B.val_inv, Matrix.one_mul]
  · change U (D.π.pt s) = B.val.map φ * (B.inv.map φ * W (d (s, 0)))
    rw [← Matrix.mul_assoc, cancel, Matrix.one_mul, hW, base]

/-- Remove the square-zero twist along an exponential plot. At a nonzero
time r the plot has the local inverse given by the logarithm of w/r. -/
private lemma regular_of_exponential (A : Matrix n n ℂ) (sqA : A * A = 0)
    (Y : ℂ → Matrix n n ℂ) {r : ℂ} (hr : r ≠ 0) (a b : ℂ)
    (hd : ∀ i j, DifferentiableAt ℂ
      (fun t : ℂ => ((1 + (a + b * t) • A) * Y (r * Complex.exp t)) i j) 0)
    (i j : n) : DifferentiableAt ℂ (fun w => Y w i j) r := by
  let Q := fun t : ℂ => (1 + (a + b * t) • A) * Y (r * Complex.exp t)
  have hp : DifferentiableAt ℂ (fun t : ℂ => ((1 - (a + b * t) • A) * Q t) i j) 0 := by
    have left (k : n) : DifferentiableAt ℂ (fun t : ℂ => (1 - (a + b * t) • A) i k) 0 := by
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      fun_prop
    simp only [Matrix.mul_apply]
    exact DifferentiableAt.fun_sum fun k _ => (left k).mul (hd k j)
  have hu : DifferentiableAt ℂ (fun t : ℂ => Y (r * Complex.exp t) i j) 0 := by
    refine hp.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    have cancel : (1 - (a + b * t) • A) * (1 + (a + b * t) • A) = 1 := by
      simp [sub_mul, mul_add, sqA]
    dsimp only [Q]
    rw [← Matrix.mul_assoc, cancel, Matrix.one_mul]
  have log : DifferentiableAt ℂ (fun w : ℂ => Complex.log (w / r)) r :=
    ((differentiableAt_id (𝕜 := ℂ) (x := r)).div_const r).clog (by simp [div_self hr])
  have h₀ : DifferentiableAt ℂ (fun t : ℂ => Y (r * Complex.exp t) i j)
      (Complex.log (r / r)) := by
    rwa [div_self hr, Complex.log_one]
  refine (h₀.comp r log).congr_of_eventuallyEq ?_
  filter_upwards [eventually_ne_nhds hr] with w hw
  dsimp only [Function.comp_apply]
  rw [Complex.exp_log (div_ne_zero hw hr), mul_div_cancel₀ _ hr]

/-- The regular matrix is analytic along the transverse disk. Away from
zero use the exponential plots and their original sheet derivatives.
Continuity of the regular factor removes the puncture. -/
theorem time_regular (sound : Continuous V.P) (law : SheetLaw V)
    (s : (polyChart S τ).H.Pt) (T : MarkedStrip V (s, (0 : ℂ)) Prod.snd)
    (located : P.Located T.mark (faceBase ∘ Prod.fst) (faceFree ∘ Prod.fst) (s, 0) Prod.snd) :
    ∀ i j, AnalyticAt ℂ (fun w => T.U (s, w) i j) 0 := by
  obtain ⟨W, hit⟩ := P.euler_matrix V P.euler_scalar
  obtain ⟨_, _, sweeps⟩ := Located.exponential (T := T) located P.chart_analytic W
    (hit (faceBase s) (faceFree s))
  have hd := sweeps.derivatives plot_through law sound
  have axis : ContinuousAt (fun w : ℂ => (s, w)) 0 :=
    continuousAt_const.prodMk continuousAt_id
  have hc : ContinuousAt (fun w : ℂ => T.U (s, w)) 0 := T.regular.self_of_nhds.comp axis
  intro i j
  refine Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_
    (continuousAt_pi.mp (continuousAt_pi.mp hc i) j)
  filter_upwards [hd, self_mem_nhdsWithin] with r h hr
  obtain ⟨a, ha⟩ := h
  exact regular_of_exponential _ T.square_map (fun w => T.U (s, w)) hr a
    (2 * Real.pi * Complex.I : ℂ)⁻¹ (fun u v => (ha u v).differentiableAt) i j

/-- The continued marking detects invertibility at every base point. -/
theorem units (C : Continued S.H N U) (x : S.H.Pt) : IsUnit (U x) := by
  obtain ⟨s, rfl⟩ := S.H.surjective x
  have h := (C.value s).isUnit
  rw [C.eq s] at h
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_of_mul_isUnit_right
    (by rw [← Matrix.det_mul]; exact (Matrix.isUnit_iff_isUnit_det _).mp h))

/-- Apply the Euler equation on all strips and restore the chosen rows. -/
theorem residue (h : P.Boundary V N U) (sound : Continuous V.P)
    (good : X.Good) (per : X.P = V.P) (C : Continued S.H N U) (D : P.ZeroSection) :
    ∃ R : Matrix n n (polyChart S τ).H.A, ∀ u,
      N.map φ * U (S.H.loc (D.π.lift u)) = tatePeriod •
        (U (S.H.loc (D.π.lift u)) * R.map ((polyChart S τ).H.eval u)) := by
  choose T loc rel using at_face D h (units C)
  have law := derivative good per
  obtain ⟨R, eqn⟩ := plane_residue T loc
    (fun s => time_regular sound law s (T s) (loc s))
    sound plot_through law (fun A hA => euler_face A hA tatePeriod tatePeriod_ne_zero)
    (descent _) P.chart_analytic P.euler_scalar (fraction D)
  refine ⟨R,fun u => ?_⟩
  obtain ⟨B,hB,hU⟩ := rel ((polyChart S τ).H.loc u)
  rw [D.π.loc_lift, hU, ← Matrix.mul_assoc, hB, Matrix.mul_assoc, eqn u,
    Matrix.mul_smul, Matrix.mul_assoc]
  rfl

end SectionConjecture.LogBound.PlaneAnchor.PlaneChart.Transverse
