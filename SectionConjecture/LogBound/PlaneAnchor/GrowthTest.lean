import SectionConjecture.LogBound.PlaneAnchor.FaceGrowth
import SectionConjecture.LogBound.PlaneAnchor.ChartAnalytic
import SectionConjecture.LogBound.PlaneAnchor.FaceRadius
import Mathlib.Analysis.Complex.Convex
import Mathlib.Topology.Algebra.Module.LocallyConvex
import SectionConjecture.LogBound.PlaneAnchor.AdaptedPeriods

/-!
# The marked circle for the plane boundary

C2.14 of the comparison for trperiod, Lemma `lem:gen`.
Write time as the radius at the base mark times exp(z). The marked
comparison has to hold on a whole half-plane in z, including every
lift of the contour. A change of rows chosen independently on each
disc would have no growth estimate. Uniqueness at the centre lets us
use the same change on the whole marking space.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneChart.CircleTest

open Matrix Filter Face
open scoped Topology
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Groups
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients

local notation "φ" => algebraMap ℚ ℂ

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {ι τ : Type} [Finite ι] [Finite τ] {S : AffineChart E} {z : ι → S.A}
    {f : MvPolynomial (Option τ) S.A} (P : PlaneChart S z f)
    {n : Type} [Fintype n] [DecidableEq n]
    {N : Matrix n n ℚ} {U : S.H.Pt → Matrix n n ℂ}
    {V : Panel 2 P.star.U.H n} {X : Coeff P.star.U.H n}

/-- The logarithms of the punctured double disc. -/
def logs := {u : ℂ | ‖Complex.exp u‖ < 2}

/-- The Puiseux parameter of the unscaled time. -/
def angle (r : ℝ) (u : ℂ) : ℂ :=
  ((Real.log r : ℂ) + u) / (2 * Real.pi * Complex.I)

/-- The sheet on the logarithmic domain and its literal restriction to
the contour. Values outside the domain are immaterial. -/
structure Sheet (c : Contour) where
  mark : S.H.Mark → ℂ → P.star.U.H.Mark
  cont : ContinuousOn (Function.uncurry mark) (Set.univ ×ˢ logs)
  loc : ∀ s u, u ∈ logs → ∀ a, P.star.U.H.eval (mark s u) (P.star.loc.ψ (P.p a)) =
    evalTime (S.H.loc s) ((radius f s : ℂ) * Complex.exp u) a
  arc : Lift P c
  trace : ∀ s t, arc.v (s, t) = mark s (c.l t)

open OAI.AlgebraicGeometry.ZilberPink.Transport in
include P in
private lemma radial_section_unit : IsUnit ((radial f).coeff 0) := by
  obtain ⟨j, hj, ht, hv⟩ := P.sectionAt (fun _ => 0)
  have eq : (Polynomial.evalRingHom (0 : S.A)).comp
      (MvPolynomial.eval₂Hom Polynomial.C (splice (fun _ : τ => 0) Polynomial.X)) =
      j.ψ.comp P.p.toRingHom := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
    · have hx : j.ψ (P.x.ψ a) = a := RingHom.congr_fun (congrArg Hom.ψ hj) a
      rw [P.coeff] at hx
      simpa using hx.symm
    · cases i with
      | none => simpa [splice] using ht.symm
      | some i => simpa [splice] using (hv i).symm
  have read : (radial f).eval 0 = j.ψ (P.p f) := RingHom.congr_fun eq f
  rw [Polynomial.coeff_zero_eq_eval_zero, read]
  let := P.p.toRingHom.toAlgebra
  have := P.away
  exact (IsLocalization.Away.algebraMap_isUnit (S := P.Y.A) f).map j.ψ

include P in
private lemma section_disc : Disc f := by
  have h := radial_section_unit P
  have h0 (s : S.H.Mark) : S.H.eval s ((radial f).coeff 0) ≠ 0 := (h.map _).ne_zero
  let g : Growth Unit := ⟨fun _ => 2, fun _ => le_rfl⟩
  have he (s : S.H.Mark) := PlaneAnchor.Boundary.radius_bounds g (radial f).natDegree
    (fun _ i => S.H.eval s ((radial f).coeff i)) (fun _ _ => Growth.const _)
    (fun _ => h0 s) (Growth.const _)
  refine ⟨h, fun s => ((he s).1 ()).1, fun s w hw => ?_, fun g x hx => ?_⟩
  · rw [eval_radial]
    exact (he s).2.2.2.2 () w hw
  · obtain ⟨-, hr, hi, hl, -⟩ := PlaneAnchor.Boundary.radius_bounds g (radial f).natDegree
      (fun t i => S.H.eval (x t) ((radial f).coeff i)) (fun _ _ => hx _)
      (fun t => h0 (x t)) (coeff_inv_bound f hx h)
    exact ⟨hr, hi, hl⟩

private lemma convex_logs : Convex ℝ logs := by
  have e : logs = {u : ℂ | u.re < Real.log 2} := by
    ext u
    change ‖Complex.exp u‖ < 2 ↔ u.re < Real.log 2
    rw [Complex.norm_exp, Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 2)]
  rw [e]
  exact convex_halfSpace_re_lt _

/-- Choose a single continuous lift over the full logarithmic domain,
then restrict it to the specified contour. -/
theorem on_disc (c : Contour) : Disc f ∧ Nonempty (Sheet P c) := by
  classical
  have D := section_disc P
  have hl (t : ℝ) : c.l t ∈ logs := by
    change ‖Complex.exp (c.l t)‖ < 2
    rw [c.exp_l, c.unit]
    norm_num
  have : ContractibleSpace logs := convex_logs.contractibleSpace ⟨_, hl 0⟩
  have : LocallyPathConnectedSpace logs := convex_logs.locallyPathConnectedSpace
  have : SimplyConnectedSpace (S.H.Mark × logs) := by
    obtain ⟨e⟩ := ContractibleSpace.hequiv_unit logs
    exact (((ContinuousMap.HomotopyEquiv.refl S.H.Mark).prodCongr e).trans
      (Homeomorph.prodUnique S.H.Mark Unit).toHomotopyEquiv).simplyConnectedSpace
  let w := fun a : S.H.Mark × logs => (radius f a.1 : ℂ) * Complex.exp a.2.val
  have hw : Continuous w :=
    (Complex.continuous_ofReal.comp ((continuous_radius f).comp continuous_fst)).mul
      (Complex.continuous_exp.comp (continuous_subtype_val.comp continuous_snd))
  have hn (a) : w a ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (D.pos a.1).ne') (Complex.exp_ne_zero _)
  have hf (a) : evalTime (S.H.loc a.1) (w a) f ≠ 0 := by
    apply D.avoids
    unfold w
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (D.pos a.1).le,
      mul_comm]
    have lt : ‖Complex.exp a.2.val‖ < 2 := a.2.property
    exact mul_le_mul_of_nonneg_right lt.le (D.pos a.1).le
  let p : C(S.H.Mark × logs, P.star.U.H.Pt) :=
    ⟨fun a => timePoint P (S.H.loc a.1) (w a) (hn a) (hf a),
      continuous_timePoint P (S.H.loc.continuous.comp continuous_fst) hw hn hf⟩
  let a₀ : S.H.Mark × logs := (S.H.zero, ⟨c.l 0, hl 0⟩)
  obtain ⟨v₀, h₀⟩ := P.star.U.H.surjective (p a₀)
  obtain ⟨v, ⟨-, he⟩, -⟩ := P.star.U.H.covering.existsUnique_continuousMap_lifts p a₀ v₀ h₀
  have read (a : S.H.Mark × logs) (b : MvPolynomial (Option τ) S.A) :
      P.star.U.H.eval (v a) (P.star.loc.ψ (P.p b)) = evalTime (S.H.loc a.1) (w a) b := by
    have e : P.star.U.H.loc (v a) = p a := congrFun he a
    exact (congrArg (fun q : P.star.U.H.Pt => q (P.star.loc.ψ (P.p b))) e).trans
      (timePoint_apply P (S.H.loc a.1) (w a) (hn a) (hf a) b)
  let mark (s : S.H.Mark) (u : ℂ) := if hu : u ∈ logs then v (s, ⟨u, hu⟩) else v₀
  have hm (s : S.H.Mark) (u : ℂ) (hu : u ∈ logs) : mark s u = v (s, ⟨u, hu⟩) :=
    dif_pos hu
  let path : C(S.H.Mark × ℝ, S.H.Mark × logs) :=
    ⟨fun a => (a.1, ⟨c.l a.2, hl a.2⟩),
      continuous_fst.prodMk ((c.continuous_l.comp continuous_snd).subtype_mk (fun a => hl a.2))⟩
  refine ⟨D, ⟨⟨mark, ?_, ?_, ⟨v.comp path, ?_⟩, fun s t => (hm s _ (hl t)).symm⟩⟩⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have hc : Continuous fun a : ↥((Set.univ : Set S.H.Mark) ×ˢ logs) =>
        v (a.1.1, ⟨a.1.2, a.2.2⟩) := by fun_prop
    exact hc.congr fun a => (hm _ _ a.2.2).symm
  · intro s u hu b
    rw [hm s u hu]
    exact read (s, ⟨u, hu⟩) b
  · intro a b
    have h := read (path a) b
    change _ = evalTime (S.H.loc a.1) ((radius f a.1 : ℂ) * Complex.exp (c.l a.2)) b at h
    rw [c.exp_l] at h
    exact h

variable {P} {c : Contour}

/-- At each fixed base mark, the logarithmic period is holomorphic.
Use the projection to the chart to check the lifted plot on translating
the log parameter by the plot variable. The coordinates are constant
or exponential. Use `chart_analytic` and `good.fits` at the resulting
plot, and transfer by `per`. -/
theorem holomorphic (good : X.Good) (per : X.P = V.P) (L : Sheet P c) (s : S.H.Mark) :
    ∀ i j, DifferentiableOn ℂ (fun u => (V.P (L.mark s u)).val i j) logs := by
  intro i j u hu
  have op : IsOpen logs := isOpen_lt Complex.continuous_exp.norm continuous_const
  have shift : Continuous (fun t : ℂ => u + t) := continuous_const.add continuous_id
  have atZero : u + 0 ∈ logs := by simpa only [add_zero] using hu
  have near : ∀ᶠ t : ℂ in 𝓝 0, u + t ∈ logs :=
    (shift.continuousAt (x := 0)).tendsto (op.mem_nhds atZero)
  have slice : ContinuousOn (L.mark s) logs := by
    have emb : Continuous (fun v : ℂ => (s, v)) := continuous_const.prodMk continuous_id
    exact L.cont.comp (emb.continuousOn (s := logs)) fun _ hv => ⟨Set.mem_univ _, hv⟩
  let q := fun t : ℂ => L.mark s (u + t)
  have hq : ContinuousAt q 0 :=
    (slice.continuousAt (op.mem_nhds atZero)).comp (shift.continuousAt (x := 0))
  let w := fun t : ℂ => (radius f s : ℂ) * Complex.exp (u + t)
  have hw : AnalyticAt ℂ w 0 := by
    have ha : AnalyticAt ℂ (fun t : ℂ => u + t) 0 := analyticAt_const.add analyticAt_id
    exact analyticAt_const.mul ha.cexp
  have cw : Continuous w := continuous_const.mul (Complex.continuous_exp.comp shift)
  have coord : ∀ᶠ t in 𝓝 (0 : ℂ),
      P.coords (P.star.U.H.loc (q t)) = evalTime (S.H.loc s) (w t) := by
    filter_upwards [near] with t ht
    exact RingHom.ext (L.loc s (u + t) ht)
  have hol := (P.chart_analytic (fun t => P.star.U.H.loc (q t))
    (fun _ => S.H.loc s) (fun _ _ => 0) w (fun _ => analyticAt_const)
    (fun _ => analyticAt_const) hw (Eventually.of_forall fun _ =>
      ⟨continuousAt_const, continuousAt_const, cw.continuousAt⟩) coord).1
  let g : Plot P.star.U.H := ⟨q, hq, hol⟩
  have deriv := (good.fits g i j).differentiableAt
  rw [per] at deriv
  apply DifferentiableAt.differentiableWithinAt
  simpa only [add_zero] using (differentiableAt_comp_add_left (𝕜 := ℂ)
    (f := fun v => (V.P (L.mark s v)).val i j) (x := 0) u).mp deriv

/-- A single-valued regular factor on the germ, in the proposed
constant change of Betti marking. All logarithms are used. -/
def Matches (r : ℝ) (M : Matrix n n ℂ) (p : ℂ → GL n ℂ) (b A : GL n ℂ) : Prop :=
  ∃ W : ℂ → Matrix n n ℂ, ContinuousAt W 0 ∧ W 0 = b.val ∧
    ∀ᶠ u in comap Complex.re atBot,
      A.val * (p u).val = (1 + angle r u • M) * W (Complex.exp u)

/-- Near one mark choose a single change, valid at every nearby mark.
Use the local expansion with constant free parameters and time equal
to the radius times exp(u). Compare its marks to `L.mark` on a small
connected neighbourhood times a far left half-plane. The two periods
have continuous values there and their ratio is rational by
`good.P_eq`, hence constant. To identify the centre with `C.value`
use `compare_regular` as in `Boundary.base_patches` and the same
rational constancy on the base. This last change commutes with N by
`C.turn` and the comparison. Retain the period formula for every u
in that half-plane, including translates by a full turn. -/
theorem local_change (h : P.Boundary V N U) (C : Continued S.H N U)
    (good : X.Good) (per : X.P = V.P) (sound : Continuous V.P)
    (L : Sheet P c) (s : S.H.Mark) :
    ∃ A : GL n ℂ, ∀ᶠ t in 𝓝 s,
      Matches (radius f t) (N.map φ) (V.P ∘ L.mark t) (C.value t) A := by
  sorry

/-- Descend the untwisted function through exp. In the far left
half-plane the germ makes it periodic. The identity theorem extends
periodicity to `logs`. Descend by local logarithms and remove the
singularity by the given limit. The value at zero is invertible and
the other values are products of units. Use `nilExp_val_exp` and the
square-zero hypothesis to read the twists.

For uniqueness compare two changes at u and u + 2πi. The difference
of the two equations for each change reads M times the regular part.
Subtract angle times this difference to recover the regular part.
The ratio of the changes thus fixes b in the limit, forcing equality. -/
theorem fill {r : ℝ} {M : Matrix n n ℂ} (square : M * M = 0)
    {p : ℂ → GL n ℂ} {b A : GL n ℂ}
    (hol : ∀ i j, DifferentiableOn ℂ (fun u => (p u).val i j) logs)
    (germ : Matches r M p b A) :
    (∃ Y : ℂ → GL n ℂ, Y 0 = b ∧
      (∀ i j, DiffContOnCl ℂ (fun w => (Y w).val i j) (Metric.ball (0 : ℂ) 1)) ∧
      ∀ u ∈ logs, A * p u = nilExp (angle r u • M) * Y (Complex.exp u)) ∧
    ∀ B, Matches r M p b B → B = A := by
  sorry

/-- Passing from local to global changes costs a single constant
matrix. No uniform estimate for a family of rational changes is needed. -/
theorem global_change (h : P.Boundary V N U) (C : Continued S.H N U)
    (good : X.Good) (per : X.P = V.P) (sound : Continuous V.P)
    (L : Sheet P c) :
    ∃ (A : GL n ℂ) (Y : S.H.Mark → ℂ → GL n ℂ), (∀ s, Y s 0 = C.value s) ∧
      (∀ s i j, DiffContOnCl ℂ (fun w => (Y s w).val i j) (Metric.ball (0 : ℂ) 1)) ∧
      ∀ s t, A * V.P (L.arc.v (s, t)) =
        nilExp (c.arg (radius f s) t • N.map φ) * Y s (c.z t) := by
  have sq : N.map φ * N.map φ = 0 := by
    rw [← Matrix.map_mul, h.square, Matrix.map_zero _ (map_zero _)]
  choose A hA using local_change h C good per sound L
  have result (s) := fill sq (holomorphic good per L s) (hA s).self_of_nhds
  have const : IsLocallyConstant A := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro s
    filter_upwards [hA s] with t ht
    exact ((result t).2 _ ht).symm
  choose Y base analytic read using fun s => (result s).1
  refine ⟨A S.H.zero, Y, base, analytic, fun s t => ?_⟩
  rw [L.trace, const.apply_eq_of_preconnectedSpace S.H.zero s]
  have hl : c.l t ∈ logs := by
    change ‖Complex.exp (c.l t)‖ < 2
    rw [c.exp_l, c.unit]
    norm_num
  exact (read s _ hl).trans (by rw [c.exp_l]; rfl)

end SectionConjecture.LogBound.PlaneAnchor.PlaneChart.CircleTest
