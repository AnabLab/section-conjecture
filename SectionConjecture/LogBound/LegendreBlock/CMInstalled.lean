import SectionConjecture.LogBound.LegendreBlock.CMExists
import SectionConjecture.LogBound.LegendreBlock.CMPeriods
import SectionConjecture.LogBound.LegendreBlock.CMDeterminant
import SectionConjecture.LogBound.LegendreBlock.CMLoops
import SectionConjecture.LogBound.LegendreBlock.Chart
import SectionConjecture.LogBound.PlaneAnchor.MarkedSegment
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.Evaluation
import OAI.AlgebraicGeometry.ZilberPink.Tangent.Transport
import OAI.AlgebraicGeometry.ZilberPink.Transport.BoundaryRays

/-!
# The CM Tate block on a placed quadratic cover

Fxstart 10–31 and trmark 164–220. Normalize the calibrated system on
the unit Legendre chart over its own field of constants. This gives
the determinant law on the Legendre line itself. Choose the sign of
the geometric complex structure by its eigenvalue on the Hodge line.
The operator, marking and projection are fixed before the exponent.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section

namespace SectionConjecture.LogBound.LegendreBlock.TateLanding

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds
open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily
open Tangent FlagGeneration.CurveDetection Transport Matrix Filter
open PlaneAnchor.PlaneChart.Cubic MarkedCharts.HallFrames
open SeedEstimates.GeneratingLine SeedEstimates.RootedSweep
open scoped Topology unitInterval

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]

section Normalization

/-- A short radial segment gives a marked ray through any given face
point. Its lift is chosen on the punctured part only. -/
private theorem radial {ι : Type} [Finite ι] (B : BoundaryPair E ι) (x : B.D.Pt) :
    Nonempty (MarkedRay B.U B.edge x.toRingHom) := by
  let b := B.face.coord x
  have near : {w : ℂ | splice b w ∈ B.good} ∈ 𝓝 (0 : ℂ) :=
    (B.isOpen_good.preimage (continuous_splice (b := fun _ : ℂ => b)
      continuous_const continuous_id)).mem_nhds ((B.good_face _).mp (B.face.good_coord x))
  obtain ⟨ε, εpos, small⟩ := Metric.mem_nhds_iff.mp near
  have lim : Tendsto Puiseux.q high (𝓝 0) :=
    (tendsto_q.mono_right nhdsWithin_le_nhds).congr fun z => q_eq_exp z
  obtain ⟨z, hz⟩ := (lim.eventually (Metric.ball_mem_nhds _ εpos)).exists
  rw [dist_zero_right] at hz
  let w (i : I) : ℂ := (i : ℝ) * Puiseux.q z
  have cw : Continuous w := (Complex.continuous_ofReal.comp continuous_subtype_val).mul
    continuous_const
  have good (i : I) : splice b (w i) ∈ B.good := by
    apply small
    change dist ((i : ℝ) * Puiseux.q z) 0 < ε
    rw [dist_zero_right, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg i.property.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) i.property.2).trans_lt hz
  let p : C(I, B.edge.A →+* ℂ) := ⟨fun i => (B.point _ (good i)).toRingHom, by
    refine (forget B.H).continuous.comp
      (show Continuous (fun i => B.point _ (good i)) from ?_)
    apply B.continuous_of_coord
    simp only [B.coord_point]
    exact continuous_splice continuous_const cw⟩
  have h0 : p 0 = x.toRingHom.comp B.edge.base := by
    have e : B.point _ (good 0) = B.base.pt x := by
      apply B.injective_coord
      rw [B.coord_point, B.coord_base]
      simp [w, b]
    exact congrArg (forget B.H) e
  have ht (i : I) : p i B.edge.t = (i : ℝ) * Puiseux.q z :=
    congrFun (B.coord_point _ (good i)) none
  have ok (i : ↥(Set.Ioi (0 : I))) : splice b (w i.val) ∈ B.open.good :=
    (B.good_open _).mpr ⟨good i.val, mul_ne_zero (Complex.ofReal_ne_zero.mpr
      (show (0 : ℝ) < i.val from i.property).ne') (Puiseux.q_ne _)⟩
  let u : C(↥(Set.Ioi (0 : I)), B.U.Pt) := ⟨fun i => B.open.point _ (ok i), by
    apply B.open.continuous_of_coord
    simp only [B.open.coord_point]
    exact continuous_splice continuous_const (cw.comp continuous_subtype_val)⟩
  have hu (i : ↥(Set.Ioi (0 : I))) : p i.val = (u i).toRingHom.comp B.edge.loc := by
    have e : B.point _ (good i.val) = B.loc.pt (B.open.point _ (ok i)) := by
      apply B.injective_coord
      rw [B.coord_point, B.coord_loc, B.open.coord_point]
    exact congrArg (forget B.H) e
  obtain ⟨v, hv⟩ := B.U.surjective (u ⟨1, (zero_lt_one : (0 : I) < 1)⟩)
  obtain ⟨a, -⟩ := PlaneAnchor.Transport.marked_segment B.edge x.toRingHom p h0 z ht u hu v hv
  exact ⟨a⟩

/-- Use the first projection of the two-factor chart with c = 1.
The coordinate is the parameter itself, so its face multiplier is one. -/
private theorem unit_chart (E : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E] :
    let B := chart (1 : E)
    ∃ (f : Pass B.U (line E).H) (C : CurveAnchor.Legendre.Coordinate B.edge f),
      B.edge.base C.u = 1 := by
  intro B
  obtain ⟨f, hf⟩ := (Chart.map (1 : E) one_ne_zero false).exists_pass
  have param : Chart.parameter (1 : E) false = B.edge.t := by
    change Chart.parameter (1 : E) false = (chart (1 : E)).X none
    simp [Chart.parameter, Chart.top, Chart.denom, Chart.multiplier]
  have away := Chart.regular (1 : E) false
  rw [param] at away
  have eq : f.ψ ((line E).X ()) = B.edge.loc B.edge.t := by
    change f.ψ ((line E).X ()) = B.loc.ψ B.edge.t
    rw [hf, Chart.map_X, param]
  refine ⟨f, ⟨algebraMap E B.A, ?_, ?_, 1, isUnit_one, by rwa [mul_one],
      by rw [mul_one, eq]⟩, map_one _⟩
  · intro x r
    change x (B.base.ψ _) = _
    rw [show B.base.ψ (algebraMap E B.A r) = algebraMap E B.face.A r from B.base.comm r]
    exact x.commutes _
  · exact fun r => (B.loc.comm r).trans (f.comm r).symm

/-- Keep the given ray and correct its logarithm for the face unit.
The face unit may be i on the actual quadratic projection. -/
theorem endpoint {D U : Hall} {e : Edge D.A U.A} {f : Pass U (line E).H}
    {Z : Panel 2 (line E).H Ix} (F : CurveAnchor.Legendre.Frame Z)
    (C : CurveAnchor.Legendre.Coordinate e f) (x : D.Pt) (a : MarkedRay U e x.toRingHom) :
    ∃ Q : CurveAnchor.Legendre.Endpoint C F x, Q.a = a := by
  let c := Complex.log (x (e.base C.u))
  have hc : Complex.exp c = x (e.base C.u) := Complex.exp_log ((C.unit.map e.base).map x).ne_zero
  have cov : F.A.Covers a f (C.value a) c := by
    refine CurveAnchor.Legendre.covers F a f _ _ (C.value_cont a) ?_ ?_
    · rw [C.value_zero, hc]
    · filter_upwards [self_mem_nhdsWithin] with i hi
      rw [CurveAnchor.Legendre.Coordinate.value, ← map_mul, a.loc i hi,
        RingHom.comp_apply, C.product, coord, f.eval_lift, RingHom.comp_apply]
  obtain ⟨A, hA, -⟩ := F.A.correct a f _ _ cov
  exact ⟨⟨⟨a, A⟩, c, hc, hA⟩, rfl⟩

/-- The determinant law holds at the original mark, with no need to
lift the mark through a second choice of projection. -/
def Determinant (V : Coeff (line E).H Ix) : Prop :=
  ∀ (s t : (line E).H.Mark) (r : (line E).H.Route ((line E).H.loc s) ((line E).H.loc t)),
    algebraMap ℤ_[2] ℚ_[2] ((line E).H.chi 2 r).val * (V.tr s t r).val.det = 1

private theorem determinant [Current] {D U : Hall} {x : D.Pt}
    {e : Edge D.A U.A} {f : Pass U (line E).H}
    {C : CurveAnchor.Legendre.Coordinate e f} {V : Coeff (line E).H Ix}
    (spec : LegendreFamily.Spec V) {P : CurveAnchor.Corrected e Ix x}
    (cusp : IntegralCusp P (spec.good.integral.pull f)) (hc : e.base C.u = 1)
    (le : E ≤ D.E) (ext : D.E ≤ E) : Determinant V := by
  intro s t r
  have up (p : D.Route x x) :
      (V.tr (f.lift P.mark) (f.lift P.mark) (f.sendLift _ _ (P.a.up P.a p))).val.det =
        (((D.chi 2 p)⁻¹).val : ℚ_[2]) := by
    have lift : (algebraMap ℤ_[2] ℚ_[2]).mapMatrix
        ((spec.good.integral.pull f).trZ _ _ (P.a.up P.a p)).val =
        (V.tr (f.lift P.mark) (f.lift P.mark) (f.sendLift _ _ (P.a.up P.a p))).val :=
      congrArg Units.val ((spec.good.integral.pull f).up_trZ _ _ (P.a.up P.a p))
    rw [← lift, ← RingHom.map_det]
    exact (congrArg (algebraMap ℤ_[2] ℚ_[2]) (cusp.det p)).trans (PadicInt.algebraMap_apply _)
  have h := det_from_up (S := (line E).H) (C := C) (x := x) spec P.a hc le up ext
    (Pass.id (line E).H) s t r
  rw [Pass.id_sendLift] at h
  exact h

/-- The normalized panel records both comparisons for subsequent rays. -/
def Aligned (V : Coeff (line E).H Ix) : Prop :=
  ∃ Z : Panel 2 (line E).H Ix, BettiBranches Z ∧ IsLegendre Z ∧
    V.P = Z.P ∧ V.toArithmeticSystem = Z.toArithmeticSystem

/-- Normalize once. The resulting panel can be used again along the
actual ray of the punctured cage. -/
theorem normalized_system (E : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E] :
    ∃ V : Coeff (line E).H Ix,
      LegendreFamily.Spec V ∧ CMMarked.HasCM V ∧ Determinant V ∧ Aligned V := by
  let := Tangent.Edge.current
  obtain ⟨Z, R, br, leg, spec, per, ar, cm⟩ := CMMarked.exists_cm E
  obtain ⟨F⟩ := CurveAnchor.Legendre.frame leg
  let B := chart (1 : E)
  obtain ⟨f, C, hc⟩ := unit_chart E
  obtain ⟨a⟩ := radial B B.D.a
  obtain ⟨Q, -⟩ := endpoint F C B.D.a a
  obtain ⟨Z', V, br', leg', per', ar', -, -, tw, hV, ⟨cusp⟩, -⟩ :=
    CMMarked.normalized br leg spec per ar Q hc le_rfl
  exact ⟨V, hV, tw.cm cm, determinant (C := C) hV cusp hc le_rfl le_rfl,
    Z', br', leg', per', ar'⟩

/-- The normalized panel gives the integral quotient on the given ray,
even when the actual multiplier is different from the normalizing one. -/
theorem actual_integral [Current] {D U : Hall} {e : Edge D.A U.A}
    {f : Pass U (line E).H} {V : Coeff (line E).H Ix}
    (spec : LegendreFamily.Spec V) (det : Determinant V) (aligned : Aligned V)
    (C : CurveAnchor.Legendre.Coordinate e f) (x : D.Pt) (a : MarkedRay U e x.toRingHom) :
    ∃ P : CurveAnchor.Corrected e Ix x, P.a = a ∧
      Nonempty (IntegralCusp P (spec.good.integral.pull f)) := by
  obtain ⟨Z, -, leg, -, ar⟩ := aligned
  obtain ⟨F⟩ := CurveAnchor.Legendre.frame leg
  obtain ⟨Q, ha⟩ := endpoint F C x a
  refine ⟨Q.toCorrected, ha, IntegralCusp.exists_of_loop _ _ F.N₂ ?_ F.square_N₂ ?_ ?_⟩
  · intro h
    apply F.ne_zero
    apply Matrix.map_injective (algebraMap ℚ ℚ_[2]).injective
    exact h.trans (Matrix.map_zero _ (map_zero (algebraMap ℚ ℚ_[2]))).symm
  · change (CurveAnchor.Corrected.loop (V.toArithmeticSystem.pull f) Q.toCorrected).val = _
    rw [ar]
    exact Q.loop
  · intro p
    have hχ : U.chi 2 (Q.a.up Q.a p) = D.chi 2 p :=
      Edge.chi_up 2 (H := D) (J := U) (x := x) (y := x)
        (u := U.loc (Q.a.lift 1)) (v := U.loc (Q.a.lift 1)) Q.a.runs Q.a.runs p
    have k := det (f.lift Q.mark) (f.lift Q.mark) (f.sendLift Q.mark Q.mark (Q.a.up Q.a p))
    rw [Pass.chi_sendLift, hχ, PadicInt.algebraMap_apply] at k
    have inv : (((D.chi 2 p)⁻¹).val : ℚ_[2]) * ((D.chi 2 p).val : ℚ_[2]) = 1 := by
      rw [← PadicInt.coe_mul, Units.inv_mul, PadicInt.coe_one]
    exact (left_inv_eq_right_inv inv k).symm

end Normalization

section Sign

local notation "ι" => algebraMap ℚ ℂ
local notation "ψ" => algebraMap ℚ ℚ_[2]

/-- Choose the square root acting by i on the period column. Negating
the geometric operator keeps every arithmetic commutation relation. -/
private theorem orient (P : GL Ix ℂ) (J : LegendreFamily.Square ℚ)
    (sq : J ^ 2 = -1) (D : LegendreFamily.Sq)
    (cmp : J.map ι * P.val = P.val * D) (upper : D 1 0 = 0) :
    ∃ K : LegendreFamily.Square ℚ, K ^ 2 = -1 ∧ CMAt P.val K ∧
      ∀ A : LegendreFamily.Square ℚ_[2], J.map ψ * A = A * J.map ψ →
        K.map ψ * A = A * K.map ψ := by
  have sqC : J.map ι * J.map ι = -1 := by
    let φ : LegendreFamily.Square ℚ →+* LegendreFamily.Square ℂ := (ι).mapMatrix
    change φ J * φ J = -1
    rw [← map_mul, ← pow_two, sq, map_neg, map_one]
  have dd : D * D = -1 := by
    apply (Units.mul_right_inj P).mp
    rw [← Matrix.mul_assoc, ← cmp, Matrix.mul_assoc, ← cmp, ← Matrix.mul_assoc,
      sqC, neg_mul, one_mul, mul_neg, mul_one]
  have root : D 0 0 ^ 2 = Complex.I ^ 2 := by
    rw [Complex.I_sq, pow_two]
    simpa only [Matrix.mul_apply, Fin.sum_univ_two, upper, mul_zero, add_zero,
      Matrix.neg_apply, Matrix.one_apply_eq] using congrFun (congrFun dd 0) 0
  have col : J.map ι *ᵥ (fun i => P.val i 0) = D 0 0 • (fun i => P.val i 0) := by
    funext i
    change (J.map ι * P.val) i 0 = D 0 0 * P.val i 0
    rw [cmp, Matrix.mul_apply, Fin.sum_univ_two, upper, mul_zero, add_zero, mul_comm]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp root with h|h
  · exact ⟨J, sq, by rw [CMAt, col, h], fun _ e => e⟩
  · refine ⟨-J, by rw [pow_two, neg_mul_neg, ← pow_two, sq], ?_, ?_⟩
    · rw [CMAt, Matrix.map_neg _ (map_neg ι), neg_mulVec, col, h, neg_smul, neg_neg]
    · intro A e
      rw [Matrix.map_neg _ (map_neg ψ), neg_mul, mul_neg, e]

/-- The determinant and arithmetic action are evaluated at precisely
the mark used to read the two complex periods. -/
def Returns (V : Coeff (line E).H Ix) (s : (line E).H.Mark)
    (J : LegendreFamily.Square ℚ) : Prop :=
  ∀ (φ : ℂ →+* ℂ) (p : ∀ k, φ ((line E).H.loc s k) = (line E).H.loc s k),
    let r := (line E).H.via φ p
    J.map ψ * (V.tr s s r).val = (V.tr s s r).val * J.map ψ ∧
      algebraMap ℤ_[2] ℚ_[2] ((line E).H.chi 2 r).val * (V.tr s s r).val.det = 1

theorem oriented_return {V : Coeff (line E).H Ix} (cm : CMMarked.HasCM V)
    (det : Determinant V) (s : (line E).H.Mark) (hs : coord s = Complex.I) :
    ∃ J : LegendreFamily.Square ℚ, J ^ 2 = -1 ∧ CMAt (V.P s).val J ∧ Returns V s J := by
  obtain ⟨J, sq, commute, D, cmp, upper⟩ := cm s (by rw [hs, Complex.I_sq])
  obtain ⟨K, root, atI, move⟩ := orient (V.P s) J sq D cmp upper
  exact ⟨K, root, atI, fun φ p =>
    ⟨move _ (commute φ p), det s s ((line E).H.via φ p)⟩⟩

end Sign

variable {T : Type} [TopologicalSpace T] {P : MarkedLines T}
    {H : Hall} {C : Cage H} {π : T → H.Pt}

/-- The original weight-zero system, its two fixed vectors at the CM
mark, and its integral block with both Hodge conditions at all landings. -/
def Installed (p : Placement C P (fun t => (π t).toRingHom))
    (f : Pass C.W (line H.E).H) (V : Coeff (line H.E).H Ix)
    (s : (line H.E).H.Mark) (J : LegendreFamily.Square ℚ) (a : ℕ) : Prop :=
  let W := (Coeff.plus^[a]) (V.sym (2*a))
  W.Good ∧ W.w = 0 ∧ (∀ i, W.grade i = a - (i.val : ℤ)) ∧
  (∀ (φ : ℂ →+* ℂ) (q : ∀ k, φ ((line H.E).H.loc s k) = (line H.E).H.loc s k),
    let r := (line H.E).H.via φ q
    (W.tr s s r).val *ᵥ (algebraMap ℚ ℚ_[2] ∘ cmColumn a J) =
      algebraMap ℚ ℚ_[2] ∘ cmColumn a J ∧
    (W.toArithmeticSystem.dual.tr s s r).val *ᵥ (algebraMap ℚ ℚ_[2] ∘ cmRow a J) =
      algebraMap ℚ ℚ_[2] ∘ cmRow a J) ∧
  ∃ B : MarkedBlock P (Fin (2*a+1)),
    (∀ x y q e, GeneralLinearGroup.map (algebraMap ℤ ℚ) (B.change x y q) =
      (W.toArithmeticSystem.pull f).shift (p.mark x) (p.mark y) e) ∧
    LandsNaturally (W.toArithmeticSystem.pull f) p.mark B ∧
    ∀ x ∈ P.landing, ∀ (hot : Bool) (i : (B.bell hot).Name),
      Tone hot (W.flag (f.lift (p.mark x))) (fun j => ((B.bell hot).note i x j : ℂ))

/-- Keep the unsquared coordinate of the projection for the integral cusp.
The sign at the puncture determines the unit used on the filled cage. -/
private theorem placed_projection_exact (C : Cage H) (hi : Complex.I ∈ H.E)
    (p : Placement C P (fun t => (π t).toRingHom))
    (cusp : C.cusp) (aux : C.aux = 1)
    (pos : algebraMap H.E H.A ⟨Complex.I,hi⟩ ∈ C.holes)
    (neg : -algebraMap H.E H.A ⟨Complex.I,hi⟩ ∈ C.holes) :
    ∃ (f : Pass C.W (line H.E).H) (s : (line H.E).H.Mark),
      coord s = Complex.I ∧
      f.ψ ((line H.E).X ()) = algebraMap H.E C.B ⟨Complex.I,hi⟩ * C.w ∧
      f.ψ ((line H.E).X () ^ 2) = -(C.w ^ 2) ∧
      (∀ x : C.W.Mark, coord (f.lift x) ^ 2 = -(C.W.eval x C.w ^ 2)) ∧
      (∀ x ∈ P.landing, (line H.E).H.loc s = (line H.E).H.loc (f.lift (p.mark x))) ∧
      CoversLoops (project (placed p) f) := by
  obtain ⟨f, square, eq, par⟩ := projection C hi cusp pos neg
  let i : H.E := ⟨Complex.I, hi⟩
  have exactX : f.ψ ((line H.E).X ()) = algebraMap H.E C.B i * C.w := by
    refine hall_ext (S := C.W) fun x => (eq x).trans ?_
    exact ((map_mul x.toRingHom (algebraMap C.W.E C.W.A i) C.w).trans
      (congrArg (· * x C.w) (x.commutes i))).symm
  have good : (fun _ : Unit => Complex.I) ∈ (line H.E).good :=
    (good_iff H.E _).mpr ⟨Complex.I_ne_zero, by rw [Complex.I_sq]; norm_num⟩
  obtain ⟨s, hs⟩ := (line H.E).H.surjective ((line H.E).point _ good)
  have root : coord s = Complex.I := by
    change (line H.E).coord ((line H.E).H.loc s) () = _
    rw [hs, (line H.E).coord_point]
  refine ⟨f, s, root, exactX, square, par, ?_, ?_⟩
  · intro x hx
    apply loc_of_eq
    have one : C.W.loc (p.mark x) C.w = 1 := by
      rw [p.val, show P.z x = _ from hx, ← p.aux, aux, map_one]
    rw [root]
    change Complex.I = (line H.E).coord ((line H.E).H.loc (f.lift (p.mark x))) ()
    rw [f.loc_lift, eq, one, mul_one]
  · apply covers_of_coordinate _ Complex.I Complex.I_ne_zero
    · intro t
      apply (Set.finite_range (fun h : ↥C.holes => π t h)).subset
      intro w hw
      by_contra n
      exact hw ((p.mem t w).mpr (fun h e => n ⟨h, e.symm⟩))
    · intro z
      change (line H.E).coord (f.pt ((placed p).base z)) () = _
      rw [eq]
      have avoid : ∀ i ∈ C.holes, z.val.2 ≠ π z.val.1 i :=
        fun i hi => (p.mem _ _).mp z.property ⟨i, hi⟩
      exact congrArg (Complex.I * ·) (C.ptW (π z.val.1) z.val.2 avoid)

/-- All twisted even powers work on a single quadratic presentation.
The supplied placement is preserved, including the anchor w = 1. -/
theorem installed (C : Cage H) (hi : Complex.I ∈ H.E)
    (p : Placement C P (fun t => (π t).toRingHom))
    (cusp : C.cusp) (aux : C.aux = 1)
    (pos : algebraMap H.E H.A ⟨Complex.I,hi⟩ ∈ C.holes)
    (neg : -algebraMap H.E H.A ⟨Complex.I,hi⟩ ∈ C.holes) :
    ∃ (V : Coeff (line H.E).H Ix) (f : Pass C.W (line H.E).H)
      (s : (line H.E).H.Mark) (J : LegendreFamily.Square ℚ),
      LegendreFamily.Spec V ∧ Determinant V ∧ Aligned V ∧ coord s = Complex.I ∧
      f.ψ ((line H.E).X ()) = algebraMap H.E C.B ⟨Complex.I,hi⟩ * C.w ∧
      f.ψ ((line H.E).X () ^ 2) = -(C.w ^ 2) ∧
      (∀ x : C.W.Mark, coord (f.lift x) ^ 2 = -(C.W.eval x C.w ^ 2)) ∧
      (∀ x ∈ P.landing, (line H.E).H.loc s = (line H.E).H.loc (f.lift (p.mark x))) ∧
      CoversLoops (project (placed p) f) ∧
      J ^ 2 = -1 ∧ CMAt (V.P s).val J ∧ Returns V s J ∧
      ∀ a : ℕ, Installed p f V s J a := by
  obtain ⟨V, spec, cm, det, aligned⟩ := normalized_system H.E
  obtain ⟨f, s, hs, X, eq, par, anchor, loops⟩ := placed_projection_exact C hi p cusp aux pos neg
  obtain ⟨J, sq, atI, stable⟩ := oriented_return cm det s hs
  obtain ⟨D, cmp, upper, -⟩ := atI.comparison (P := V.P s)
  refine ⟨V, f, s, J, spec, det, aligned, hs, X, eq, par, anchor, loops, sq, atI,
    stable, fun a => ?_⟩
  obtain ⟨B, betti, move, tones⟩ := cm_block spec a (placed p) f s anchor loops J sq stable
  have var := tate_variation spec a
  refine ⟨var.1, var.2.1, var.2.2.2.1, ?_, B, betti, move, tones D cmp upper⟩
  intro φ q
  obtain ⟨commute, cancel⟩ := stable φ q
  exact cmPair_tr spec a s s ((line H.E).H.via φ q) J J commute cancel

end SectionConjecture.LogBound.LegendreBlock.TateLanding
end
