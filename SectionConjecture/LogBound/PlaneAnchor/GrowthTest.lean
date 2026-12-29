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
omit [Finite ι] [Finite τ] in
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

omit [Finite ι] [Finite τ] in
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
    dite_eq_left hu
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

open SectionConjecture.LogBound.PlaneAnchor.Transport.FaceMarking

/-- At the centre, the uncorrected patch is exactly the prescribed value.
Hence the continuation matrix at that mark works on the whole germ. -/
private theorem continued_germ {H : Hall} {N : Matrix n n ℚ} {U : H.Pt → Matrix n n ℂ}
    (C : Continued H N U) (s : H.Mark) (W : H.Mark → Matrix n n ℂ)
    (hs : W s = U (H.loc s))
    (patch : ∀ᶠ t in 𝓝 s, ContinuousAt W t ∧
      ∃ g : GL n ℚ, W t = g.val.map φ * U (H.loc t)) :
    ∀ᶠ t in 𝓝 s, (C.value t).val = (C.g s).val.map φ * W t := by
  obtain ⟨O, hO, ho, hsO⟩ := eventually_nhds_iff.mp patch
  choose! g hg using fun t (ht : t ∈ O) => (hO t ht).2
  let G (t : H.Mark) := C.g s * g t * (C.g t)⁻¹
  have eq (t : H.Mark) (ht : t ∈ O) :
      complexify (G t) * (C.value t).val = complexify (C.g s) * W t := by
    rw [C.eq t, hg t ht]
    change complexify (C.g s * g t * (C.g t)⁻¹) * (complexify (C.g t) * U (H.loc t)) =
      complexify (C.g s) * (complexify (g t) * U (H.loc t))
    rw [← mul_assoc, ← complexify_mul, inv_mul_cancel_right, complexify_mul, mul_assoc]
  have hw : ContinuousOn W O := fun t ht => (hO t ht).1.continuousWithinAt
  have hG : ContinuousOn (fun t => complexify (G t) * (C.value t).val) O :=
    ((continuousOn_const (c := complexify (C.g s))).mul hw).congr eq
  have h1 : G s = 1 := by
    apply complexify_injective
    apply (C.value s).mul_left_inj.mp
    rw [eq s hsO, hs, complexify_one, one_mul]
    exact (C.eq s).symm
  have hopen := isOpen_setOf_eq ho C.value G (fun _ => 1) hG
    (continuousOn_const.mul C.cont.continuousOn)
  filter_upwards [hopen.mem_nhds (show s ∈ {t | t ∈ O ∧ G t = 1} from ⟨hsO, h1⟩)] with t ht
  have he := eq t ht.1
  rw [ht.2, complexify_one, one_mul] at he
  exact he

/-- The base correction acts on the left of the sheet comparison.
It commutes with every logarithmic twist by the turn identity. -/
private theorem matches_of_germ {H : Hall} {N : Matrix n n ℚ} {U : H.Pt → Matrix n n ℂ}
    (C : Continued H N U) (s t : H.Mark)
    {r : ℝ} {p : ℂ → GL n ℂ} {A : GL n ℂ} {W : ℂ → Matrix n n ℂ}
    (hw : ContinuousAt W 0) (hc : (C.value t).val = (C.g s).val.map φ * W 0)
    (he : ∀ᶠ u in comap Complex.re atBot,
      A.val * (p u).val = (1 + angle r u • N.map φ) * W (Complex.exp u)) :
    Matches r (N.map φ) p (C.value t) (GeneralLinearGroup.map φ (C.g s) * A) := by
  have comm : (C.g s).val * N = N * (C.g s).val := by
    calc
      _ = (C.g s).val * N * (C.g s).inv * (C.g s).val := by
        rw [Matrix.mul_assoc, (C.g s).inv_val, Matrix.mul_one]
      _ = _ := by rw [C.turn s]
  have mapped : (C.g s).val.map φ * N.map φ = N.map φ * (C.g s).val.map φ := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, comm]
  refine ⟨fun w => (C.g s).val.map φ * W w, continuousAt_const.mul hw, hc.symm, ?_⟩
  filter_upwards [he] with u hu
  have twist : (C.g s).val.map φ * (1 + angle r u • N.map φ) =
      (1 + angle r u • N.map φ) * (C.g s).val.map φ := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_smul, Matrix.smul_mul, mapped]
  change (C.g s).val.map φ * A.val * (p u).val =
    (1 + angle r u • N.map φ) * ((C.g s).val.map φ * W (Complex.exp u))
  rw [Matrix.mul_assoc, hu, ← Matrix.mul_assoc, twist, Matrix.mul_assoc]

omit [Finite ι] [Finite τ] in
private theorem scaled_slice (P : PlaneChart S z f) (D : Disc f) (s : S.H.Mark) :
    ∃ d : S.H.Mark × ℂ → P.Y.H.Pt, ∀ᶠ x in 𝓝 (s, (0 : ℂ)),
      ContinuousAt d x ∧ ∀ a, d x (P.p a) =
        evalTime (S.H.loc x.1) ((radius f x.1 : ℂ) * x.2) a := by
  classical
  let w (x : S.H.Mark × ℂ) := (radius f x.1 : ℂ) * x.2
  let g (x : S.H.Mark × ℂ) := evalTime (τ := τ) (S.H.loc x.1) (w x)
  have hw : Continuous w :=
    (Complex.continuous_ofReal.comp ((continuous_radius f).comp continuous_fst)).mul continuous_snd
  have hg (a : MvPolynomial (Option τ) S.A) : Continuous (fun x => g x a) :=
    continuous_evalTime (S := S) (S.H.loc.continuous.comp continuous_fst) hw a
  let B := {x : S.H.Mark × ℂ | g x f ≠ 0}
  have hB : IsOpen B := isOpen_ne_fun (hg f) continuous_const
  have h0 : (s, (0 : ℂ)) ∈ B := by
    change evalTime (S.H.loc s) ((radius f s : ℂ) * 0) f ≠ 0
    rw [mul_zero]
    apply D.avoids
    rw [norm_zero]
    exact mul_nonneg zero_le_two (D.pos s).le
  let := P.p.toRingHom.toAlgebra
  have := P.away
  have unit (x : ↥B) : IsUnit (g x.val f) := (show g x.val f ≠ 0 from x.property).isUnit
  let q (x : ↥B) : P.Y.A →+* ℂ := IsLocalization.Away.lift f (unit x)
  have hq (x : ↥B) : (q x).comp P.p.toRingHom = g x.val :=
    IsLocalization.Away.lift_comp f (unit x)
  have comm (x : ↥B) (e : E) : q x (algebraMap E P.Y.A e) = algebraMap E ℂ e := by
    rw [← P.p.commutes]
    change ((q x).comp P.p.toRingHom) (algebraMap E (MvPolynomial (Option τ) S.A) e) = _
    rw [hq, IsScalarTower.algebraMap_apply E S.A (MvPolynomial (Option τ) S.A)]
    exact (evalTime_C (τ := τ) (S.H.loc x.val.1) (w x.val) _).trans
      ((S.H.loc x.val.1).commutes' e)
  let y (x : ↥B) : P.Y.H.Pt := ⟨q x, comm x⟩
  have hy : Continuous y := by
    refine (Sol.continuous_iff y).mpr fun a => continuous_of_away f q (fun b => ?_) a
    change Continuous fun x : ↥B => ((q x).comp P.p.toRingHom) b
    simp only [hq]
    exact (hg b).comp continuous_subtype_val
  let d (x : S.H.Mark × ℂ) := if hx : x ∈ B then y ⟨x, hx⟩ else P.Y.H.a
  have he (x : ↥B) : d x.val = y x := dite_eq_left x.property
  have hd : ContinuousOn d B :=
    continuousOn_iff_continuous_domRestrict.mpr (hy.congr fun x => (he x).symm)
  refine ⟨d, ?_⟩
  filter_upwards [hB.mem_nhds h0] with x hx
  refine ⟨hd.continuousAt (hB.mem_nhds hx), fun a => ?_⟩
  rw [he ⟨x, hx⟩]
  exact RingHom.congr_fun (hq ⟨x, hx⟩) a

/-- On a product germ, first shrink to a connected neighbourhood times
a full left half-plane. In particular the change holds on every translate
by an integral multiple of the logarithmic period. -/
private theorem tail_change {Y : Type} [TopologicalSpace Y] [LocallyPathConnectedSpace Y]
    (s : Y) (A B : Y × ℂ → Matrix n n ℂ)
    (germ : ∀ᶠ x in (𝓝 s) ×ˢ (comap Complex.re atBot),
      ContinuousAt A x ∧ ContinuousAt B x ∧ IsUnit (B x) ∧
        ∃ g : GL n ℚ, A x = g.val.map φ * B x) :
    ∃ g : GL n ℚ, ∀ᶠ t in 𝓝 s, ∀ᶠ u in comap Complex.re atBot,
      A (t, u) = g.val.map φ * B (t, u) := by
  obtain ⟨p, hp, q, hq, h⟩ := eventually_prod_iff.mp germ
  obtain ⟨O, ⟨ho, conn⟩, sub⟩ := (path_connected_basis s).mem_iff.mp hp
  obtain ⟨I, hI, small⟩ := Filter.mem_comap.mp hq
  obtain ⟨r, bound⟩ := mem_atBot_sets.mp hI
  let D := {u : ℂ | u.re ≤ r}
  have half : IsConnected D := (convex_halfSpace_re_le r).isConnected ⟨(r : ℂ), by simp⟩
  have prop (x : Y × ℂ) (hx : x ∈ O ×ˢ D) :=
    h (sub hx.1) (y := x.2) (small (show x.2.re ∈ I from bound _ hx.2))
  obtain ⟨g, hg⟩ := constant_change_on (conn.isConnected.prod half) A B
    (fun x hx => (prop x hx).1.continuousWithinAt)
    (fun x hx => (prop x hx).2.1.continuousWithinAt)
    (fun x hx => (prop x hx).2.2.1) (fun x hx => (prop x hx).2.2.2)
  refine ⟨g, ?_⟩
  filter_upwards [ho] with t ht
  have ev : ∀ᶠ u in comap Complex.re atBot, u.re ≤ r :=
    tendsto_comap.eventually (eventually_le_atBot r)
  filter_upwards [ev] with u hu
  exact hg (t, u) ⟨ht, hu⟩

private theorem q_angle {r : ℝ} (hr : 0 < r) (u : ℂ) :
    Puiseux.q (angle r u) = (r : ℂ) * Complex.exp u := by
  have hn : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  rw [Puiseux.q, angle, mul_div_cancel₀ _ hn, Complex.exp_add, ← Complex.ofReal_exp,
    Real.exp_log hr]

omit [Finite ι] [Finite τ] in
/-- Identify the mark of the logarithmic lift in the unpunctured chart
by testing exactly the original polynomial coordinates. -/
private theorem sheet_point (L : Sheet P c) (t : S.H.Mark) (u : ℂ) (hu : u ∈ logs)
    (y : P.Y.Pt) (hy : ∀ a, y (P.p a) =
      evalTime (S.H.loc t) ((radius f t : ℂ) * Complex.exp u) a) :
    P.star.loc.pt (P.star.U.H.loc (L.mark t u)) = y := by
  let := P.p.toRingHom.toAlgebra
  have := P.away
  suffices (P.star.loc.pt (P.star.U.H.loc (L.mark t u))).toRingHom = y.toRingHom from
    Sol.ext (RingHom.congr_fun this)
  apply IsLocalization.ringHom_ext (Submonoid.powers f)
  exact RingHom.ext fun a => (L.loc t u hu a).trans (hy a).symm

/-- Restrict the expansion to the scaled radial slice, keeping its value at
the centre. Every lifted logarithm over a nearby time is compared with this
one expansion. -/
private theorem scaled_expansion (h : P.Boundary V N U) (L : Sheet P c) (s : S.H.Mark) :
    ∃ W : S.H.Mark × ℂ → Matrix n n ℂ,
      W (s, 0) = U (S.H.loc s) ∧
      (∀ᶠ t in 𝓝 s, ContinuousAt (fun t => W (t, 0)) t ∧
        ∃ g : GL n ℚ, W (t, 0) = g.val.map φ * U (S.H.loc t)) ∧
      ∀ᶠ x in 𝓝 (s, (0 : ℂ)), ContinuousAt W x ∧
        ∀ u ∈ logs, Complex.exp u = x.2 → ∃ g : GL n ℚ,
          (1 + angle (radius f x.1) u • N.map φ) * W x =
            g.val.map φ * (V.P (L.mark x.1 u)).val := by
  have D := section_disc P
  obtain ⟨d, hd⟩ := scaled_slice P D s
  have info : ∀ᶠ x in 𝓝 (s, (0 : ℂ)),
      P.x.pt (d x) = S.H.loc x.1 ∧
      d x (P.p (MvPolynomial.X none)) = (radius f x.1 : ℂ) * x.2 := by
    filter_upwards [hd] with x hx
    constructor
    · refine Sol.ext fun a => ?_
      rw [Hom.pt_apply, P.coeff, hx.2, evalTime_C]
    · exact (hx.2 (MvPolynomial.X none)).trans (evalTime_X _ _ _)
  have ht : d (s, 0) (P.p (MvPolynomial.X none)) = 0 :=
    info.self_of_nhds.2.trans (mul_zero _)
  obtain ⟨B, W, centre, hw⟩ := h.expansion _ ht
  have td := hd.self_of_nhds.1.tendsto
  refine ⟨W ∘ d, centre.trans (congrArg U info.self_of_nhds.1), ?_, ?_⟩
  · have zero : Tendsto (fun t => (t, (0 : ℂ))) (𝓝 s) (𝓝 (s, (0 : ℂ))) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    filter_upwards [zero.eventually hd, zero.eventually info,
      zero.eventually (td.eventually hw.eventually_nhds)] with t hdt data patch
    have at0 : d (t, 0) (P.p (MvPolynomial.X none)) = 0 := data.2.trans (mul_zero _)
    obtain ⟨g, _, eq⟩ := h.compare_on_face _ at0 B W patch
    rw [data.1] at eq
    exact ⟨(patch.self_of_nhds.1.comp hdt.1).comp
      (f := fun y : S.H.Mark => (y, (0 : ℂ))) (continuousAt_id.prodMk continuousAt_const), g, eq⟩
  · filter_upwards [hd, info, td.eventually hw] with x hx data patch
    refine ⟨patch.1.comp hx.1, ?_⟩
    intro u hu eq
    have read : Puiseux.q (angle (radius f x.1) u) = d x (P.p (MvPolynomial.X none)) := by
      rw [q_angle (D.pos _), data.2, eq]
    obtain ⟨v, hv, period⟩ := patch.2 _ read
    have proj := sheet_point L x.1 u hu (d x) (by rw [eq]; exact hx.2)
    have same := P.star.inj (proj.trans hv.symm)
    refine ⟨B * V.shift (L.mark x.1 u) v same, ?_⟩
    change (1 + angle (radius f x.1) u • N.map φ) * W (d x) = _
    rw [← period]
    change (GeneralLinearGroup.map φ B * V.P v).val =
      (GeneralLinearGroup.map φ (B * V.shift (L.mark x.1 u) v same) *
        V.P (L.mark x.1 u)).val
    simp only [V.P_eq _ _ same, map_mul, mul_assoc]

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
  obtain ⟨W, centre, patch, germ⟩ := scaled_expansion h L s
  have atZero := continued_germ C s (fun t => W (t, 0)) centre patch
  let w : S.H.Mark × ℂ → S.H.Mark × ℂ := fun x => (x.1, Complex.exp x.2)
  let A (x : S.H.Mark × ℂ) := (1 + angle (radius f x.1) x.2 • N.map φ) * W (w x)
  let B (x : S.H.Mark × ℂ) := (V.P (L.mark x.1 x.2)).val
  let F := (𝓝 s) ×ˢ (comap Complex.re atBot)
  have tw : Tendsto w F (𝓝 (s, (0 : ℂ))) :=
    tendsto_fst.prodMk_nhds (Complex.tendsto_exp_comap_re_atBot.comp tendsto_snd)
  have cw : Continuous w := continuous_fst.prodMk (Complex.continuous_exp.comp continuous_snd)
  have ca : Continuous (fun x : S.H.Mark × ℂ => angle (radius f x.1) x.2) :=
    ((Complex.continuous_ofReal.comp (((continuous_radius f).log
      (fun t => ((section_disc P).pos t).ne')).comp continuous_fst)).add continuous_snd).div_const _
  have inside : ∀ᶠ x in F, x.2 ∈ logs := by
    have h₀ : ∀ᶠ z : ℂ in 𝓝 0, ‖z‖ < 2 :=
      (isOpen_lt continuous_norm continuous_const).mem_nhds (by simp)
    exact (Complex.tendsto_exp_comap_re_atBot.comp tendsto_snd).eventually h₀
  have localData : ∀ᶠ x in F, ContinuousAt A x ∧ ContinuousAt B x ∧ IsUnit (B x) ∧
      ∃ g : GL n ℚ, A x = g.val.map φ * B x := by
    filter_upwards [inside, tw.eventually germ] with x hx data
    have openLogs : IsOpen logs := isOpen_lt Complex.continuous_exp.norm continuous_const
    have lift := L.cont.continuousAt ((isOpen_univ.prod openLogs).mem_nhds
      (show x ∈ Set.univ ×ˢ logs from ⟨Set.mem_univ _, hx⟩))
    have period : Continuous (fun t => (V.P t).val) := Units.continuous_val.comp sound
    exact ⟨(continuousAt_const.add (ca.continuousAt.smul continuousAt_const)).mul
        (data.1.comp cw.continuousAt),
      period.continuousAt.comp lift, (V.P _).isUnit, data.2 x.2 hx rfl⟩
  obtain ⟨g, onTail⟩ := tail_change s A B localData
  refine ⟨GeneralLinearGroup.map φ (C.g s) * GeneralLinearGroup.map φ g, ?_⟩
  have zero : Tendsto (fun t => (t, (0 : ℂ))) (𝓝 s) (𝓝 (s, (0 : ℂ))) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [zero.eventually germ, atZero, onTail] with t ht value same
  refine matches_of_germ C s t (W := fun z => W (t, z))
    (ht.1.comp (continuousAt_const.prodMk continuousAt_id)) value ?_
  filter_upwards [same] with u hu
  exact hu.symm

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
