import SectionConjecture.LogBound.PlaneAnchor.FaceContinuation
import SectionConjecture.LogBound.PlaneAnchor.BandMarking
import SectionConjecture.LogBound.PlaneAnchor.PeriodOverlap
import SectionConjecture.LogBound.PlaneAnchor.StripRegular
import SectionConjecture.LogBound.PlaneAnchor.StripLimits
import SectionConjecture.LogBound.PlaneAnchor.TurnWindow
import SectionConjecture.LogBound.PlaneAnchor.FaceResidue
import SectionConjecture.LogBound.PlaneAnchor.StripFace
import SectionConjecture.LogBound.PlaneAnchor.StripLift
import SectionConjecture.LogBound.PlaneAnchor.StripBridge
import SectionConjecture.LogBound.PlaneAnchor.StripPoints

/-!
# Correcting plane markings along the coefficient face

Only the plane moves in this comparison. At the two ends of a short
strip its logarithm and the ray logarithms can differ by a term tending
to zero. Keep the entire positive turn over the strip to identify the
monodromy in the transported marking.
-/
set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneChart

open Matrix Filter
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeometricFamilies
open OAI.AlgebraicGeometry.ZilberPink Jacobi Tangent Coefficients FlagGeneration.CurveDetection
open CurveAnchor LinkFrame LegendreFamily
open scoped Topology unitInterval KaehlerDifferential Kronecker

open GradedPolarizationLaws
local notation "φ" => algebraMap ℚ ℂ
local notation "ψ" => algebraMap ℚ ℚ_[2]

variable [Current] {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {ι τ : Type} [Finite ι] [Finite τ] {S : AffineChart E} {z : ι → S.A}
    {f : MvPolynomial (Option τ) S.A} {P : PlaneChart S z f}
    {n c : Type} [Fintype n] [DecidableEq n] [Fintype c] [DecidableEq c]
    {N : Matrix n n ℚ} {U : S.H.Pt → Matrix n n ℂ}
    {V : Panel 2 P.star.U.H n} {X : Coeff P.star.U.H n}
    {A : S.H.Mark → Matrix n c ℚ} {D : P.ZeroSection}

set_option maxHeartbeats 400000 in
omit [Current] [Finite ι] [Finite τ] in
/-- Express a boundary germ in the original strip marking. Keep the
rational change so that the adapted rows can be recovered at the centre
and at every logarithm of a nearby nonzero time. -/
theorem Boundary.strips_with_rows (h : P.Boundary V N U) (hu : ∀ x, IsUnit (U x))
    (x : P.Y.Pt) (hx : x (P.p (MvPolynomial.X none)) = 0) :
    ∃ (T : MarkedStrip V x (fun y => y (P.p (MvPolynomial.X none)))) (B : GL n ℚ),
      B.val.map φ * T.U x = U (P.x.pt x) ∧
      (∀ᶠ y in 𝓝 x, ∀ u, Puiseux.q u = y (P.p (MvPolynomial.X none)) →
        B.val.map φ * (V.P (T.mark y u)).val =
          (1 + u • N.map φ) * (B.val.map φ * T.U y)) ∧
      ∀ᶠ y in 𝓝 x, ∀ s u,
      P.star.loc.pt (P.star.U.H.loc s) = y → Puiseux.q u = y (P.p (MvPolynomial.X none)) →
      P.star.U.H.loc s = P.star.U.H.loc (T.mark y u) := by
  classical
  obtain ⟨B, W, hW, reg⟩ := h.expansion x hx
  let H := P.star.U.H
  let w (y : P.Y.Pt) := y (P.p (MvPolynomial.X none))
  let mark (y : P.Y.Pt) (u : ℂ) := Classical.epsilon fun s =>
    P.star.loc.pt (H.loc s) = y ∧
      B.val.map φ * (V.P s).val = (1 + u • N.map φ) * W y
  have hmark : ∀ᶠ y in 𝓝 x, ∀ u, Puiseux.q u = w y →
      P.star.loc.pt (H.loc (mark y u)) = y ∧
      B.val.map φ * (V.P (mark y u)).val = (1 + u • N.map φ) * W y := by
    filter_upwards [reg] with y hy u hu
    exact Classical.epsilon_spec (hy.2 u hu)
  have inj : Function.Injective P.star.loc.pt := by
    intro i j e
    apply P.coords_inj
    exact congrArg (fun y : P.Y.Pt => y.toRingHom.comp P.p.toRingHom) e
  have inv : B.inv.map φ * B.val.map φ = 1 := by
    rw [← Matrix.map_mul, B.inv_val, Matrix.map_one _ (map_zero _) (map_one _)]
  have cancel : B.val.map φ * B.inv.map φ = 1 := by
    rw [← Matrix.map_mul, B.val_inv, Matrix.map_one _ (map_zero _) (map_one _)]
  refine ⟨⟨mark, B.inv * N * B.val, ?_, fun y => B.inv.map φ * W y, ?_, ?_, ?_, ?_⟩,
    B, ?_, ?_, ?_⟩
  · simp only [Matrix.mul_assoc, ← Matrix.mul_assoc B.val B.inv, B.val_inv, Matrix.one_mul,
      ← Matrix.mul_assoc N N, h.square, Matrix.zero_mul, Matrix.mul_zero]
  · rw [hW]
    exact (show IsUnit (B.inv.map φ) from
      (GeneralLinearGroup.map φ (B⁻¹)).isUnit).mul (hu (P.x.pt x))
  · exact reg.mono fun _ hy => hy.1.const_mul (B.inv.map φ)
  · filter_upwards [hmark] with y hy z hz
    exact inj ((hy z hz).1.trans (hy _ ((Puiseux.q_add_one z).trans hz)).1.symm)
  · filter_upwards [hmark] with y hy z hz
    have hj := congrArg (B.inv.map φ * ·) (hy z hz).2
    rw [← Matrix.mul_assoc, inv, Matrix.one_mul] at hj
    rw [hj, Matrix.map_mul, Matrix.map_mul, Matrix.add_mul, Matrix.one_mul,
      Matrix.smul_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.add_mul, Matrix.one_mul,
      Matrix.smul_mul]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (B.val.map φ) (B.inv.map φ),
      cancel, Matrix.one_mul]
  · rw [← Matrix.mul_assoc, cancel, Matrix.one_mul, hW]
  · filter_upwards [hmark] with y hy z hz
    rw [← Matrix.mul_assoc (B.val.map φ), cancel, Matrix.one_mul]
    exact (hy z hz).2
  · filter_upwards [hmark] with y hy s z hs hz
    exact inj (hs.trans (hy z hz).1.symm)

namespace Ends

open Set

local notation "ρ" => GeneralLinearGroup.map (n := n) ψ

variable {s t : (polyChart S τ).H.Mark}
    {a : MarkedRay D.M.star.U.H (D.M.edge P.chart.smooth_t D.h0) ((polyChart S τ).H.eval s)}
    {b : MarkedRay D.M.star.U.H (D.M.edge P.chart.smooth_t D.h0) ((polyChart S τ).H.eval t)}

/-- A single lifted path of punctured discs. `z` is a logarithm of the
*plane* coordinate. Its endpoint errors include the inverse multiplier.
The locations close after a turn but the markings need not close. -/
structure Sweep (D : P.ZeroSection) {s t : (polyChart S τ).H.Mark}
    (a : MarkedRay D.M.star.U.H (D.M.edge P.chart.smooth_t D.h0) ((polyChart S τ).H.eval s))
    (b : MarkedRay D.M.star.U.H (D.M.edge P.chart.smooth_t D.h0) ((polyChart S τ).H.eval t))
    (p : Path ((polyChart S τ).H.loc s) ((polyChart S τ).H.loc t)) where
  ε : I
  pos : 0 < ε
  m : (I × I) × I → P.star.U.H.Mark
  cont : ContinuousOn m ((univ ×ˢ Ioo 0 ε) ×ˢ univ)
  z : I × I → ℂ
  arg : ContinuousOn z (univ ×ˢ Ioo 0 ε)
  xy : I → P.Y.Pt
  time : ∀ i, xy i (P.p (MvPolynomial.X none)) = 0
  base : ∀ i, P.x.pt (xy i) = D.π.pt (p i)
  coord : ∀ v : (I × I) × I, v.1.2 ∈ Ioo 0 ε →
    Puiseux.q (z v.1 + (v.2 : ℝ)) =
      P.star.loc.pt (P.star.U.H.loc (m v)) (P.p (MvPolynomial.X none))
  closed : ∀ v : I × I, v.2 ∈ Ioo 0 ε → P.star.U.H.loc (m (v,0)) = P.star.U.H.loc (m (v,1))
  approach : ∀ i θ, Tendsto (fun v => P.star.loc.pt (P.star.U.H.loc (m v)))
    (𝓝[(univ ×ˢ Ioi 0) ×ˢ univ] ((i,(0 : I)),θ)) (𝓝 (xy i))
  left : Tendsto (fun r => z (0,r) - a.ray.z r) (𝓝[>] (0 : I)) (𝓝 0)
  right : Tendsto (fun r => z (1,r) - b.ray.z r) (𝓝[>] (0 : I)) (𝓝 0)
  path : ∀ᶠ r in 𝓝[>] (0 : I), ∀ hr : 0 < r,
    Follows P.star.U.H (D.l.sendLift _ _ ((cut a r hr).up (cut b r hr) ((polyChart S τ).H.sail ⟦p⟧)))
      (fun i => m ((i,r),0))

/-- The plane and multiplier charts with the *given* projection and rays.
For `StripChart.of_points` use the principal open defining P. Evaluation
is unique by localization, including the inverse multiplier. Project
each ray with `FaceRay.of_multiplier_face` using the coefficients of P. -/
structure Charts (D : P.ZeroSection) where
  plane : PlaneAnchor.Transport.StripChart (D := (polyChart S τ).H) (U := D.M.star.U.H)
    (J := P.star.U.H)
    (D.M.edge P.chart.smooth_t D.h0) D.M.δ P.coords
    (D.M.i.ψ.comp P.p.toRingHom) (PlaneAnchor.Transport.stripEval D.π)
  ray : ∀ (s : (polyChart S τ).H.Mark)
    (a : MarkedRay D.M.star.U.H (D.M.edge P.chart.smooth_t D.h0) ((polyChart S τ).H.eval s)),
    PlaneAnchor.Transport.FaceRay (D := (polyChart S τ).H) (U := D.M.star.U.H)
      (D.M.edge P.chart.smooth_t D.h0) D.M.δ
      (D.M.i.ψ.comp P.p.toRingHom) (PlaneAnchor.Transport.stripEval D.π) a

/-- Supply the two fields of `Charts` from the localization of the
polynomial algebra and the free unit (see `Charts` and `StripFace`). -/
theorem charts (D : P.ZeroSection) : Nonempty (Charts D) := by
  sorry

omit [Current] in
private theorem sweep_offset {d : I → ℂ} (hc : Continuous d) (h0 : d 0 = 1) :
    Tendsto (fun r => CurveAnchor.offset 0 (d r)⁻¹) (𝓝[>] (0 : I)) (𝓝 0) := by
  have hd : Tendsto d (𝓝[>] (0 : I)) (𝓝 1) := by
    rw [← h0]
    exact hc.continuousAt.continuousWithinAt
  have hi : Tendsto (fun r => (d r)⁻¹) (𝓝[>] (0 : I)) (𝓝 1) := by
    simpa using hd.inv₀ one_ne_zero
  have hs := CurveAnchor.offset_cont 0 (u := 1) (by simp)
  have ho : CurveAnchor.offset 0 1 = 0 := by simp [CurveAnchor.offset]
  simpa only [Function.comp_def, ho] using hs.tendsto.comp hi

open PlaneAnchor.Transport in
set_option maxHeartbeats 400000 in
/-- Use `StripChart.join` on the given two rays, lift the short band
and its turn by simple connectivity, and apply
`Band.Marking.follows` on the cuts. For the logarithm subtract the
principal log of the multiplier divided by the Tate period. -/
theorem sweep (D : P.ZeroSection) (chart : Charts D) {s t : (polyChart S τ).H.Mark}
    (a : MarkedRay D.M.star.U.H (D.M.edge P.chart.smooth_t D.h0) ((polyChart S τ).H.eval s))
    (b : MarkedRay D.M.star.U.H (D.M.edge P.chart.smooth_t D.h0) ((polyChart S τ).H.eval t))
    (p : Path ((polyChart S τ).H.loc s) ((polyChart S τ).H.loc t)) :
    ∃ q, p.Homotopic q ∧ Nonempty (Sweep D a b q) := by
  obtain ⟨q, hq, ⟨B⟩⟩ := chart.plane.join D.M.one (chart.ray s a) (chart.ray t b) p
  obtain ⟨R⟩ := B.marking (strip_lift P.star.U.H)
  let L (v : I × I) := B.log (v, 0)
  have hc : ContinuousOn L (univ ×ˢ Ioo 0 B.ε) := by
    intro v hv
    have h : Continuous (fun w : I × I => (w, (0 : I))) :=
      continuous_id.prodMk continuous_const
    exact ((B.log_spec (v, 0) hv.2).1.comp
      (f := fun w : I × I => (w, (0 : I))) (x := v) h.continuousAt).continuousWithinAt
  have log_turn (v : (I × I) × I) : L v.1 + (v.2 : ℝ) = B.log v := by
    simp [L, Band.log, turnLog, add_right_comm]
  have small (i : I) : Tendsto (fun r => CurveAnchor.offset 0 (B.u (i, r)).2⁻¹)
      (𝓝[>] (0 : I)) (𝓝 0) := by
    apply sweep_offset (d := fun r => (B.u (i, r)).2)
    · exact (B.u.continuous.comp (continuous_const.prodMk continuous_id)).snd
    · rw [B.bottom]
  have zero (i : I) : ((q i).toRingHom.comp D.ρ).comp P.p.toRingHom =
      stripEval D.π (q i) 0 :=
    (stripEval_zero D.π D.hπ P D.ρ D.hρ (q i)).symm
  have comm (i : I) (e : E) :
      ((q i).toRingHom.comp D.ρ) (algebraMap E P.Y.A e) = algebraMap E ℂ e := by
    rw [← P.p.commutes]
    change (((q i).toRingHom.comp D.ρ).comp P.p.toRingHom)
      (algebraMap E (MvPolynomial (Option τ) S.A) e) = _
    rw [zero, IsScalarTower.algebraMap_apply E S.A (MvPolynomial (Option τ) S.A)]
    exact (MvPolynomial.eval₂Hom_C _ _ _).trans ((D.π.pt (q i)).commutes' e)
  let y (i : I) : P.Y.Pt := ⟨(q i).toRingHom.comp D.ρ, comm i⟩
  -- The lifted marks and the ambient chart have the same plane coordinates.
  have agree (v : (I × I) × I) (hv : v.1.2 ∈ Ioo 0 B.ε) :
      (P.star.loc.pt (P.star.U.H.loc (R.m v))).toRingHom =
        (chart.plane.ambient (B.atTurn v)).comp D.M.i.ψ := by
    let := P.p.toRingHom.toAlgebra
    have := P.away
    apply IsLocalization.ringHom_ext (Submonoid.powers f)
    exact (R.reads v hv).trans (chart.plane.coord _ (B.inside v.1 hv.2 v.2)).symm
  refine ⟨q, hq, ⟨⟨B.ε, B.pos, R.m, R.cont, L, hc, y, ?_, ?_, ?_, R.loop, ?_, ?_, ?_,
    R.follows bridge_of_strip D.l D.hl⟩⟩⟩
  · intro i
    change (q i).toRingHom (D.ρ (P.p (MvPolynomial.X none))) = 0
    rw [D.h0, map_zero]
  · intro i
    refine Sol.ext fun w => ?_
    rw [Hom.pt_apply, P.coeff]
    exact (RingHom.congr_fun (zero i) (MvPolynomial.C w)).trans
      (MvPolynomial.eval₂Hom_C _ _ _)
  · intro v hv
    rw [log_turn, (B.log_spec v hv).2]
    change (B.plane v).2 = P.coords (P.star.U.H.loc (R.m v)) (MvPolynomial.X none)
    rw [R.reads v hv, stripEval, MvPolynomial.eval₂Hom_X']
    rfl
  · intro i θ
    have bottom : B.atTurn ((i, 0), θ) = ((q i, 1), 0) := by
      simp [Band.atTurn, B.bottom, stripTime]
    have ht : ContinuousAt (chart.plane.ambient ∘ B.atTurn) ((i, 0), θ) :=
      (chart.plane.cont.continuousAt (chart.plane.opened.mem_nhds
        (B.inside (i, 0) B.pos θ))).comp (f := B.atTurn)
          (x := ((i, 0), θ)) B.continuous_atTurn.continuousAt
    have short : ∀ᶠ v : (I × I) × I in 𝓝 ((i, 0), θ), v.1.2 < B.ε :=
      (continuous_fst.snd.continuousAt).eventually (Iio_mem_nhds B.pos)
    refine Sol.isEmbedding.tendsto_nhds_iff.mpr (tendsto_pi_nhds.mpr fun w => ?_)
    have ev : Continuous (fun t : D.M.B.A →+* ℂ => t (D.M.i.ψ w)) :=
      continuous_points.mp continuous_id _
    have lim : Tendsto (fun v => chart.plane.ambient (B.atTurn v) (D.M.i.ψ w))
        (𝓝[(univ ×ˢ Ioi 0) ×ˢ univ] ((i, (0 : I)), θ)) (𝓝 (y i w)) := by
      have face : chart.plane.ambient (B.atTurn ((i, 0), θ)) (D.M.i.ψ w) = y i w := by
        rw [bottom, chart.plane.base]
        exact congrArg (q i).toRingHom (RingHom.congr_fun D.M.face w)
      rw [← face]
      exact (ev.continuousAt.comp ht).continuousWithinAt
    apply lim.congr'
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds short]
      with v hv hε
    exact (RingHom.congr_fun (agree v ⟨hv.1.2, hε⟩) w).symm
  · simpa [L, Band.log, turnLog, stripLog] using small 0
  · simpa [L, Band.log, turnLog, stripLog] using small 1

/-- A rational change of the plane rows on one ray. -/
def Reads (D : P.ZeroSection) (X : Coeff P.star.U.H n) (N : Matrix n n ℚ)
    (U : S.H.Pt → Matrix n n ℂ) {s : (polyChart S τ).H.Mark}
    (a : MarkedRay D.M.star.U.H (D.M.edge P.chart.smooth_t D.h0) ((polyChart S τ).H.eval s)) (B : GL n ℚ) : Prop :=
  Tendsto (fun i => (1 - a.ray.z i • N.map φ) *
    (B.val.map φ * ((X.pull D.l).P (a.lift i)).val))
    (𝓝[>] (0 : I)) (𝓝 (U (D.π.pt ((polyChart S τ).H.loc s))))

/-- Plane part of the path comparison. B may jump when the local
rational rows change. R is continuous in the marking on the strip. -/
def Move (D : P.ZeroSection) (X : Coeff P.star.U.H n) (U : S.H.Pt → Matrix n n ℂ)
    {s t : (polyChart S τ).H.Mark}
    (a : MarkedRay D.M.star.U.H (D.M.edge P.chart.smooth_t D.h0) ((polyChart S τ).H.eval s))
    (b : MarkedRay D.M.star.U.H (D.M.edge P.chart.smooth_t D.h0) ((polyChart S τ).H.eval t))
    (p : Path ((polyChart S τ).H.loc s) ((polyChart S τ).H.loc t)) (A B : GL n ℚ) : Prop :=
  ∃ (R : I → GL n ℂ) (G : I → GL n ℚ), Continuous (fun i => (R i).val) ∧
    (∀ i, (G i).val.map φ * (R i).val = U (D.π.pt (p i))) ∧
    ρ B * (X.pull D.l).tr _ _ (a.up b ((polyChart S τ).H.sail ⟦p⟧)) = ρ (G 1 * (G 0)⁻¹) * ρ A

variable (h : P.Boundary V N U) (hu : ∀ x, IsUnit (U x))
    (sound : Continuous V.P) (per : X.P = V.P)
    (arith : X.toArithmeticSystem = V.toArithmeticSystem)
    {p : Path ((polyChart S τ).H.loc s) ((polyChart S τ).H.loc t)}

/-- A connected window about each position, with the entire turn
above it. Its time-zero edge is approached from the positive side. -/
private theorem sweep_patch (w : Sweep D a b p) (i : I)
    (T : MarkedStrip V (w.xy i) (fun y => y (P.p (MvPolynomial.X none))))
    (loc : ∀ᶠ y in 𝓝 (w.xy i), ∀ s u,
      P.star.loc.pt (P.star.U.H.loc s) = y → Puiseux.q u = y (P.p (MvPolynomial.X none)) →
      P.star.U.H.loc s = P.star.U.H.loc (T.mark y u)) :
    ∃ W : Set (I × I), W ∈ 𝓝[univ ×ˢ Ioi 0] (i, (0 : I)) ∧ W ⊆ univ ×ˢ Ioo 0 w.ε ∧
      IsConnected W ∧ ∃ L : T.Patch w.m W,
        (∀ v, L.z (v, 0) = w.z v) ∧
        ∀ v, L.y (v, 0) = P.star.loc.pt (P.star.U.H.loc (w.m (v, 0))) := by
  let y := fun v => P.star.loc.pt (P.star.U.H.loc (w.m v))
  let z := fun v : (I × I) × I => w.z v.1 + (v.2 : ℝ)
  obtain ⟨W, near, sub, conn, hd⟩ := PlaneAnchor.Transport.turn_window i
    (fun v => v.1.2 < w.ε ∧ y v ∈ T.domain ∧ ∀ s u,
      P.star.loc.pt (P.star.U.H.loc s) = y v →
      Puiseux.q u = y v (P.p (MvPolynomial.X none)) →
      P.star.U.H.loc s = P.star.U.H.loc (T.mark (y v) u)) (by
      intro θ
      have small : ∀ᶠ v : (I × I) × I in
          𝓝[(univ ×ˢ Ioi 0) ×ˢ univ] ((i, (0 : I)), θ), v.1.2 < w.ε :=
        (continuous_snd.comp continuous_fst).continuousWithinAt.tendsto.eventually
          (Iio_mem_nhds w.pos)
      exact small.and (((w.approach i θ).eventually T.domain_mem).and
        ((w.approach i θ).eventually loc)))
  have inside : W ⊆ univ ×ˢ Ioo 0 w.ε :=
    fun v hv => ⟨mem_univ _, (sub hv).2, (hd v hv 0).1⟩
  have cy : ContinuousOn y (W ×ˢ univ) := by
    exact (P.star.loc.pt.continuous.comp P.star.U.H.loc.continuous).comp_continuousOn
      (w.cont.mono (prod_mono inside subset_rfl))
  have cz : ContinuousOn z (W ×ˢ univ) :=
    ((w.arg.mono inside).comp continuous_fst.continuousOn (fun _ h => h.1)).add
      ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_snd)).continuousOn)
  refine ⟨W, near, inside, conn, ⟨y, z, cy, cz, ?_, ?_, ?_, ?_, ?_⟩, ?_, fun _ => rfl⟩
  · exact fun v hv => congrArg P.star.loc.pt (w.closed v (inside hv).2).symm
  · intro v _
    simp [z]
  · exact fun v hv => (hd v.1 hv.1 v.2).2.1
  · exact fun v hv => w.coord v (inside hv.1).2
  · exact fun v hv => (hd v.1 hv.1 v.2).2.2 _ _ rfl (w.coord v (inside hv.1).2)
  · intro v
    simp [z]

omit [Current] in
/-- After the two changes of rows the logarithmic factors cancel, even
when the chosen logarithm is unbounded. -/
private theorem corrected_rows {H : Hall} {V : Panel 2 H n}
    {Y : Type} [TopologicalSpace Y] {x : Y} {t : Y → ℂ}
    (T : MarkedStrip V x t) (B F : GL n ℚ) (sq : N * N = 0)
    (rule : ∀ᶠ y in 𝓝 x, ∀ u, Puiseux.q u = t y →
      B.val.map φ * (V.P (T.mark y u)).val =
        (1 + u • N.map φ) * (B.val.map φ * T.U y))
    (y : I → Y) (z : I → ℂ) (m : I → H.Mark) (hy : Tendsto y (𝓝[>] 0) (𝓝 x))
    (time : ∀ᶠ r in 𝓝[>] (0 : I), Puiseux.q (z r) = t (y r))
    (shift : ∀ᶠ r in 𝓝[>] (0 : I), ∃ e, V.shift (m r) (T.mark (y r) (z r)) e = F) :
    Tendsto (fun r => (1 - z r • N.map φ) * ((B * F).val.map φ * (V.P (m r)).val))
      (𝓝[>] (0 : I)) (𝓝 (B.val.map φ * T.U x)) := by
  have sq' : N.map φ * N.map φ = 0 := by
    rw [← Matrix.map_mul, sq, Matrix.map_zero _ (map_zero _)]
  refine (tendsto_const_nhds (x := B.val.map φ) |>.mul (T.limits hy).1).congr' ?_
  filter_upwards [hy.eventually rule, time, shift] with r hr ht hs
  obtain ⟨e, he⟩ := hs
  have read := V.P_eq _ _ e
  rw [he] at read
  have hread : (V.P (T.mark (y r) (z r))).val = F.val.map φ * (V.P (m r)).val :=
    congrArg Units.val read
  have cancel : (1 - z r • N.map φ) * (1 + z r • N.map φ) = 1 := by
    simp [sub_mul, mul_add, sq']
  dsimp only [Function.comp_apply]
  rw [Units.val_mul, Matrix.map_mul, Matrix.mul_assoc (B.val.map φ), ← hread, hr _ ht,
    ← Matrix.mul_assoc, cancel, Matrix.one_mul]

set_option maxHeartbeats 400000 in
include h hu sound in
/-- Apply the marked strip expansion on connected windows through each
angle. As in `Boundary.strips`, undo the rational change in `expansion`,
retaining that change to convert the local regular value back to U.
`MarkedStrip.regular_along_path` gives continuity in the transported
marking. Restore each saved change in G before untwisting by N. -/
theorem regular (w : Sweep D a b p) :
    ∃ (R : I → GL n ℂ) (G : I → GL n ℚ),
      Continuous (fun i => (R i).val) ∧
      (∀ i, (G i).val.map φ * (R i).val = U (D.π.pt (p i))) ∧
      ∀ i, Tendsto (fun r => (1 - w.z (i,r) • N.map φ) *
        ((G i).val.map φ * (V.P (w.m ((i,r),0))).val))
        (𝓝[>] (0 : I)) (𝓝 (U (D.π.pt (p i)))) := by
  classical
  choose T B centre rule located using fun i => h.strips_with_rows hu (w.xy i) (w.time i)
  choose W near inside conn L hz hy using fun i => sweep_patch w i (T i) (located i)
  have point (i) : Tendsto (fun v => (L i).y (v, 0))
      (𝓝[univ ×ˢ Ioi 0] (i, (0 : I))) (𝓝 (w.xy i)) := by
    have zero : Tendsto (fun v : I × I => (v, (0 : I)))
        (𝓝[univ ×ˢ Ioi 0] (i, (0 : I)))
        (𝓝[(univ ×ˢ Ioi 0) ×ˢ univ] ((i, (0 : I)), (0 : I))) := by
      rw [nhdsWithin_prod_eq _ _ (univ ×ˢ Ioi (0 : I)) univ, nhdsWithin_univ]
      exact tendsto_id.prodMk tendsto_const_nhds
    exact ((w.approach i 0).comp zero).congr' (Eventually.of_forall fun v => (hy i v).symm)
  have changes : MarkedStrip.ConstantChanges V := by
    intro Y _ _ b c e hb hc
    exact period_overlap V b c e hb hc
  obtain ⟨R, F, cont, shift, shifts⟩ :=
    MarkedStrip.regular_along_path (X := fun _ => P.Y.Pt) (x := w.xy)
      (w := fun _ y => y (P.p (MvPolynomial.X none)))
      T changes (Units.continuous_val.comp sound) w.pos w.m w.cont w.closed
      W conn near inside L w.z (fun i v _ => hz i v) point
      (fun i => (T i).unit.unit) (fun _ => rfl)
      (fun f v hf => (PlaneAnchor.Transport.strip_limits f v hf).1)
  refine ⟨R, fun i => B i * F i, cont, ?_, ?_⟩
  · intro i
    have eq : (F i).val.map φ * (R i).val = (T i).U (w.xy i) := shift i
    rw [Units.val_mul, Matrix.map_mul, Matrix.mul_assoc, eq, centre i, w.base]
  · intro i
    have line : Tendsto (fun r : I => (i, r)) (𝓝[>] 0)
        (𝓝[univ ×ˢ Ioi 0] (i, (0 : I))) := by
      rw [nhdsWithin_prod_eq, nhdsWithin_univ]
      exact tendsto_const_nhds.prodMk tendsto_id
    have time : ∀ᶠ r in 𝓝[>] (0 : I),
        Puiseux.q (w.z (i, r)) = (L i).y ((i, r), 0) (P.p (MvPolynomial.X none)) := by
      filter_upwards [line.eventually (near i)] with r hr
      rw [← hz i (i, r)]
      exact (L i).time _ ⟨hr, mem_univ _⟩
    rw [← w.base i, ← centre i]
    exact corrected_rows (T i) (B i) (F i) h.square (rule i)
      (fun r => (L i).y ((i, r), 0)) (fun r => w.z (i,r)) (fun r => w.m ((i,r),0))
      ((point i).comp line) time (shifts i)

omit [Current] in
private theorem remove_log_error (sq : N * N = 0)
    {x y : I → ℂ} {W : I → Matrix n n ℂ} {L : Matrix n n ℂ}
    (err : Tendsto (fun r => x r - y r) (𝓝[>] (0 : I)) (𝓝 0))
    (lim : Tendsto (fun r => (1 - x r • N.map φ) * W r) (𝓝[>] (0 : I)) (𝓝 L)) :
    Tendsto (fun r => (1 - y r • N.map φ) * W r) (𝓝[>] (0 : I)) (𝓝 L) := by
  have hn : N.map φ * N.map φ = 0 := by
    rw [← Matrix.map_mul, sq, Matrix.map_zero _ (map_zero _)]
  have ht := ((tendsto_const_nhds (x := (1 : Matrix n n ℂ))).add
    (err.smul_const (N.map φ))).mul lim
  rw [zero_smul, add_zero, Matrix.one_mul] at ht
  refine ht.congr' ?_
  filter_upwards with r
  rw [← Matrix.mul_assoc, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul,
    Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, hn, smul_zero, sub_zero,
    sub_smul, ← add_sub_assoc, sub_add_cancel]

omit [Current] in
include per in
private theorem endpoint_change (sq : N * N = 0)
    (m : I → P.star.U.H.Mark) (x : I → ℂ) (C : GL n ℚ)
    (cm : ∀ᶠ r in 𝓝[>] (0 : I), ContinuousAt m r)
    (loc : ∀ᶠ r in 𝓝[>] (0 : I),
      P.star.U.H.loc (D.l.lift (a.lift r)) = P.star.U.H.loc (m r))
    (err : Tendsto (fun r => x r - a.ray.z r) (𝓝[>] (0 : I)) (𝓝 0))
    (lim : Tendsto (fun r => (1 - x r • N.map φ) * (C.val.map φ * (V.P (m r)).val))
      (𝓝[>] (0 : I)) (𝓝 (U (D.π.pt ((polyChart S τ).H.loc s))))) :
    ∃ B : GL n ℚ, Reads D X N U a (C * B) ∧
      ∀ᶠ r in 𝓝[>] (0 : I), ∃ d, V.shift (D.l.lift (a.lift r)) (m r) d = B := by
  have ca : ∀ᶠ r in 𝓝[>] (0 : I), ContinuousAt (fun j => D.l.lift (a.lift j)) r := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact D.l.lift.continuous.continuousAt.comp (a.cont.continuousAt (isOpen_Ioi.mem_nhds hr))
  obtain ⟨B, hB⟩ := final_shift V.toArithmeticSystem _ _ ca cm loc
  refine ⟨B, ?_, hB⟩
  unfold Reads
  refine (remove_log_error sq err lim).congr' ?_
  filter_upwards [hB] with r hr
  obtain ⟨d, hd⟩ := hr
  have hp : (V.P (m r)).val = B.val.map φ * (V.P (D.l.lift (a.lift r))).val := by
    rw [← hd]
    exact congrArg Units.val (V.P_eq _ _ d)
  rw [hp, Coeff.pull_P, per, Units.val_mul, Matrix.map_mul, Matrix.mul_assoc]

set_option maxHeartbeats 400000 in
include per arith in
/-- Apply `final_shift` at the two ends of the strip. The two shifts
compare the actual lifts with m. Compose them with G at the endpoints,
apply `tr_of_short` to the same cuts, and remove the two vanishing
logarithm errors using square zero. -/
theorem endpoints (sq : N * N = 0) (w : Sweep D a b p)
    (R : I → GL n ℂ) (G : I → GL n ℚ) (cont : Continuous (fun i => (R i).val))
    (eq : ∀ i, (G i).val.map φ * (R i).val = U (D.π.pt (p i)))
    (lim : ∀ i, Tendsto (fun r => (1 - w.z (i,r) • N.map φ) *
      ((G i).val.map φ * (V.P (w.m ((i,r),0))).val))
      (𝓝[>] (0 : I)) (𝓝 (U (D.π.pt (p i))))) :
    ∃ A B, Reads D X N U a A ∧ Reads D X N U b B ∧ Move D X U a b p A B := by
  let m (i r : I) := w.m ((i,r),0)
  have cm (i : I) : ∀ᶠ r in 𝓝[>] (0 : I), ContinuousAt (m i) r := by
    have ct : ContinuousOn (m i) (Ioo 0 w.ε) :=
      w.cont.comp ((continuous_const.prodMk continuous_id).prodMk continuous_const).continuousOn
        (fun _ hr => ⟨⟨mem_univ _, hr⟩, mem_univ _⟩)
    filter_upwards [Ioo_mem_nhdsGT w.pos] with r hr
    exact ct.continuousAt (isOpen_Ioo.mem_nhds hr)
  have loc : ∀ᶠ r in 𝓝[>] (0 : I),
      P.star.U.H.loc (D.l.lift (a.lift r)) = P.star.U.H.loc (m 0 r) ∧
      P.star.U.H.loc (D.l.lift (b.lift r)) = P.star.U.H.loc (m 1 r) := by
    filter_upwards [w.path, self_mem_nhdsWithin] with r hpath hr
    obtain ⟨_, q, _, he⟩ := hpath hr
    constructor
    · simpa only [cut, mul_one] using q.source.symm.trans (he 0)
    · simpa only [cut, mul_one] using q.target.symm.trans (he 1)
  obtain ⟨A, ha, hA⟩ := endpoint_change (D := D) (s := s) (a := a) (U := U) per sq
    (m 0) (fun r => w.z (0,r)) (G 0) (cm 0) (loc.mono fun _ h => h.1) w.left
    (by simpa only [p.source] using lim 0)
  obtain ⟨B, hb, hB⟩ := endpoint_change (D := D) (s := t) (a := b) (U := U) per sq
    (m 1) (fun r => w.z (1,r)) (G 1) (cm 1) (loc.mono fun _ h => h.2) w.right
    (by simpa only [p.target] using lim 1)
  refine ⟨G 0 * A, G 1 * B, ha, hb, R, G, cont, eq, ?_⟩
  have tr := tr_of_short a b D.l V.toArithmeticSystem ((polyChart S τ).H.sail ⟦p⟧)
    (m := m 0) (u := m 1) hA hB
    (w.path.mono fun r h hr => ⟨fun i => m i r, rfl, rfl, h hr⟩)
  rw [← arith] at tr
  change ρ (G 1 * B) * (X.toArithmeticSystem.pull D.l).tr _ _
    (a.up b ((polyChart S τ).H.sail ⟦p⟧)) = _
  rw [map_mul, mul_assoc]
  refine (congrArg (fun z => ρ (G 1) * z) tr).trans ?_
  rw [← map_mul, ← map_mul, mul_assoc, inv_mul_cancel_left]

/-- The two normalized matrices have the same invertible limit.
Their quotient tends to 1 and is a degree at most two polynomial in the
ray logarithm, whose norm tends to infinity. All positive-degree
coefficients vanish, and the constant term forces the same correction. -/
theorem unique (sq : N * N = 0) (hu : ∀ x, IsUnit (U x)) {A B : GL n ℚ}
    (ha : Reads D X N U a A) (hb : Reads D X N U a B) : A = B := by
  sorry

omit [Current] in
private theorem turn_normalized (sq : N * N = 0) (w : ℂ) (B : GL n ℚ) (W : Matrix n n ℂ) :
    (1 - (w + ((1 : ℤ) : ℂ)) • N.map φ) * (((turnMatrix N sq) * B).val.map φ * W) =
      (1 - w • N.map φ) * (B.val.map φ * W) := by
  have zero : N.map φ * N.map φ = 0 := by
    rw [← Matrix.map_mul, sq, Matrix.map_zero _ (map_zero _)]
  have turn : (turnMatrix N sq).val.map φ = 1 + N.map φ := by
    change (1 + N).map φ = _
    rw [Matrix.map_add _ (map_add _), Matrix.map_one _ (map_zero _) (map_one _)]
  have step : (1 - (w + 1) • N.map φ) * (1 + N.map φ) = 1 - w • N.map φ := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_add,
      Matrix.mul_one, zero, add_zero, add_smul, one_smul]
    abel
  rw [Int.cast_one, Units.val_mul, Matrix.map_mul, turn,
    Matrix.mul_assoc (1 + N.map φ), ← Matrix.mul_assoc, step]

omit [Current] in
private theorem loop_rows {J H : Hall} (π : Pass J H) {V₀ : H.Pt → Matrix n n ℂ}
    (C : Continued H N V₀) (u : J.Mark) (q : Path (J.loc u) (J.loc u))
    (hq : (Path.refl (J.loc u)).Homotopic q)
    (R : I → GL n ℂ) (G : I → GL n ℚ) (cont : Continuous fun i => (R i).val)
    (eq : ∀ i, (G i).val.map φ * (R i).val = V₀ (π.pt (q i))) :
    G 1 = G 0 := by
  -- The representative returned by the strip need only be null-homotopic.
  let l := J.covering.liftPath q u q.source
  have start : l 0 = u := J.covering.liftPath_zero q u q.source
  have stop : l 1 = u := by
    have h : J.covering.monodromy ⟦q⟧ ⟨u, rfl⟩ = ⟨u, rfl⟩ := by
      rw [← show ⟦Path.refl (J.loc u)⟧ = ⟦q⟧ from Quotient.sound hq]
      exact congrFun J.covering.monodromy_refl _
    exact congrArg Subtype.val h
  have loc (i : I) : H.loc (π.lift (l i)) = π.pt (q i) := by
    rw [π.loc_lift, show J.loc (l i) = q i from
      congrFun (J.covering.liftPath_lifts q u q.source) i]
  -- In the two continuous frames the rational change is C.g * G.
  let F (i : I) := C.g (π.lift (l i)) * G i
  have hi : Continuous fun i => (R i).inv := by
    change Continuous fun i => ((R i)⁻¹).val
    simpa only [GeneralLinearGroup.coe_inv] using
      PlaneAnchor.Transport.FaceResidue.continuous_inv cont (fun i => (R i).isUnit)
  have hf : Continuous fun i => (F i).val.map φ := by
    have hc : Continuous fun i => (C.value (π.lift (l i))).val :=
      C.cont.comp (π.lift.continuous.comp l.continuous)
    refine (hc.matrix_mul hi).congr fun i => ?_
    change (C.value (π.lift (l i))).val * (R i).inv =
      (C.g (π.lift (l i)) * G i).val.map φ
    rw [C.eq, loc, ← eq, Units.val_mul, Matrix.map_mul, Matrix.mul_assoc,
      Matrix.mul_assoc, (R i).val_inv, Matrix.mul_one]
  have same : F 1 = F 0 := by
    apply Units.ext
    ext i j
    exact PlaneAnchor.Transport.FaceResidue.eq_of_continuous_ratCast
      (f := fun t => (F t).val i j) (hf.matrix_elem i j) 1 0
  dsimp only [F] at same
  rw [start, stop] at same
  exact mul_left_cancel same

/-- Recover inertia by moving to the same ray with logarithm increased
by one. Its new correction is the positive turn times the old one.
Lift the constant path up to homotopy and use the continuity of the
strip reading to identify its two endpoint rows. -/
theorem inertia (sq : N * N = 0) (C : Continued S.H N U)
    (all : ∀ (s t : (polyChart S τ).H.Mark)
      (a : MarkedRay D.M.star.U.H (D.M.edge P.chart.smooth_t D.h0) ((polyChart S τ).H.eval s))
      (b : MarkedRay D.M.star.U.H (D.M.edge P.chart.smooth_t D.h0) ((polyChart S τ).H.eval t))
      (p : Path ((polyChart S τ).H.loc s) ((polyChart S τ).H.loc t))
      (A B), Reads D X N U a A → Reads D X N U b B →
        ∃ q, p.Homotopic q ∧ Move D X U a b q A B)
    {A : GL n ℚ} (ha : Reads D X N U a A) :
    ρ A * (X.pull D.l).tr _ _ a.inertia = ρ (turnMatrix N sq)⁻¹ * ρ A := by
  have ht : Reads D X N U (turned a) (turnMatrix N sq * A) := by
    unfold Reads at ha ⊢
    apply ha.congr'
    filter_upwards with i
    exact (turn_normalized sq (a.ray.z i) A ((X.pull D.l).P (a.lift i)).val).symm
  obtain ⟨q, hq, R, G, cont, eq, tr⟩ :=
    all s s a (turned a) (Path.refl _) A (turnMatrix N sq * A) ha ht
  have same := loop_rows D.π C s q hq R G cont eq
  have route : (polyChart S τ).H.sail ⟦q⟧ = .refl _ := by
    rw [← show ⟦Path.refl ((polyChart S τ).H.loc s)⟧ = ⟦q⟧ from Quotient.sound hq]
    exact (polyChart S τ).H.sail_refl
  rw [route, same, mul_inv_cancel, map_one, one_mul, map_mul, mul_assoc] at tr
  rw [map_inv, eq_inv_mul_iff_mul_eq]
  exact tr

omit [Current] [Fintype c] [DecidableEq c] in
include per in
/-- Push through the strict square. The projected ray has exactly the
original lift and logarithm, and the projected base point is unchanged
by the section equation. -/
theorem section_reads (v : SectionValues D V N U A) (s : S.H.Mark) :
    Reads D X N U (sectionRay D.square v.ray s) (v.change s) := by
  let T := fun x : (polyChart S τ).H.Pt =>
    MarkedRay D.M.star.U.H (D.M.edge P.chart.smooth_t D.h0) x.toRingHom
  have cast_reads {x y} (e : x = y) (a : T x) :
      (cast (congrArg T e) a).lift = a.lift ∧ (cast (congrArg T e) a).ray.z = a.ray.z := by
    subst y
    exact ⟨rfl, rfl⟩
  have facts := cast_reads (D.s.loc_lift s).symm
    (D.square.push (x := S.H.loc s) (v.ray s))
  have hz : (sectionRay D.square v.ray s).ray.z = (v.ray s).ray.z := facts.2
  have hl (i : I) : D.l.lift ((sectionRay D.square v.ray s).lift i) = (v.ray s).lift i := by
    have h : (sectionRay D.square v.ray s).lift = D.k.lift ∘ (v.ray s).lift := facts.1
    rw [h]
    exact congrArg (fun p : Pass P.star.U.H P.star.U.H => p.lift ((v.ray s).lift i)) D.marked
  unfold Reads
  rw [← D.π.loc_lift, Calibration.retract, hz]
  apply (v.reads s).congr'
  filter_upwards with i
  change _ = (1 - (v.ray s).ray.z i • N.map φ) *
    ((v.change s).val.map φ * (X.P (D.l.lift ((sectionRay D.square v.ray s).lift i))).val)
  rw [hl, per]

include h hu sound per arith in
theorem crossing (D : P.ZeroSection) {s t : (polyChart S τ).H.Mark}
    (a : MarkedRay D.M.star.U.H (D.M.edge P.chart.smooth_t D.h0) ((polyChart S τ).H.eval s))
    (b : MarkedRay D.M.star.U.H (D.M.edge P.chart.smooth_t D.h0) ((polyChart S τ).H.eval t))
    (p : Path ((polyChart S τ).H.loc s) ((polyChart S τ).H.loc t)) :
    ∃ A B q, Reads D X N U a A ∧ Reads D X N U b B ∧ p.Homotopic q ∧ Move D X U a b q A B := by
  obtain ⟨q, hq, ⟨w⟩⟩ := sweep D (charts D).some a b p
  obtain ⟨R, G, hc, eq, lim⟩ := regular h hu sound w
  obtain ⟨A, B, ha, hb, mv⟩ := endpoints per arith h.square w R G hc eq lim
  exact ⟨A, B, q, ha, hb, hq, mv⟩

include h hu sound per arith in
theorem move {A B : GL n ℚ} (ha : Reads D X N U a A) (hb : Reads D X N U b B)
    (p : Path ((polyChart S τ).H.loc s) ((polyChart S τ).H.loc t)) :
    ∃ q, p.Homotopic q ∧ Move D X U a b q A B := by
  obtain ⟨A', B', q, hA, hB, hq, mv⟩ := crossing h hu sound per arith D a b p
  rw [unique h.square hu ha hA, unique h.square hu hb hB]
  exact ⟨q, hq, mv⟩

omit [Current] in
theorem restore {m : Type} [Fintype m] [DecidableEq m]
    {N : Matrix m m ℚ} (sq : N * N = 0) (z : ℂ) (W : Matrix m m ℂ) :
    W = (1 + z • N.map φ) * ((1 - z • N.map φ) * W) := by
  have h : N.map φ * N.map φ = 0 := by
    rw [← Matrix.map_mul, sq, Matrix.map_zero _ (map_zero _)]
  rw [← Matrix.mul_assoc, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul,
    Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, h, smul_zero, sub_zero,
    sub_add_cancel, Matrix.one_mul]

end Ends
end SectionConjecture.LogBound.PlaneAnchor.PlaneChart
