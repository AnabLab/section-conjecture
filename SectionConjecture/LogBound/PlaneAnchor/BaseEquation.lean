import SectionConjecture.LogBound.PlaneAnchor.AdaptedPeriods
import SectionConjecture.LogBound.PlaneAnchor.AlongHit
import SectionConjecture.LogBound.PlaneAnchor.ChartAnalytic
import SectionConjecture.LogBound.PlaneAnchor.PeriodOverlap
import SectionConjecture.LogBound.PlaneAnchor.PlotThrough
import SectionConjecture.LogBound.PlaneAnchor.RationalGerm
import SectionConjecture.LogBound.PlaneAnchor.SheetDerivative
import SectionConjecture.LogBound.PlaneAnchor.TangentCoefficient
import SectionConjecture.LogBound.PlaneAnchor.TangentExpansion
import SectionConjecture.LogBound.PlaneAnchor.CollectFractions
import SectionConjecture.LogBound.PlaneAnchor.TangentTensor
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.AnalyticCoordinates
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Restriction of the plane connection along the zero section

For C2.13 of the comparison in trperiod, Lemma `lem:gen`, the plots
vary only in the base. The regular matrix on each plot comes from one
neighbourhood in the plane chart. This gives a common disc on which to
take the time limit of the derivatives. The algebraic one-form realizing
that limit is chosen on the base before the plot.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneChart.BaseSlice

open Matrix Filter
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.NumberTheory.Transcendence.IteratedPeriods (HasMatrixDerivAtZero)
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Transport
open scoped Topology KaehlerDifferential

local notation "φ" => algebraMap ℚ ℂ

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {ι τ : Type} [Finite ι] [Finite τ] {S : AffineChart E} {z : ι → S.A}
    {f : MvPolynomial (Option τ) S.A} (P : PlaneChart S z f)
    {n : Type} [Fintype n] [DecidableEq n]
    {N : Matrix n n ℚ} {U : S.H.Pt → Matrix n n ℂ}
    {V : Panel 2 P.star.U.H n} {X : Coeff P.star.U.H n}

include P in
omit [Finite ι] [Finite τ] in
/-- The equation `f` is a unit on the zero section. -/
private lemma section_unit {R : Type} [CommRing R] (s : S.A →+* R) :
    IsUnit (MvPolynomial.eval₂Hom s (splice (fun _ => 0) 0) f) := by
  obtain ⟨j, hj, ht, hG⟩ := P.sectionAt (fun _ => 0)
  have hc (c : S.A) : j.ψ (P.x.ψ c) = c := RingHom.congr_fun (congrArg Hom.ψ hj) c
  have h : MvPolynomial.eval₂Hom s (splice (fun _ => 0) 0) =
      (s.comp j.ψ).comp P.p.toRingHom := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
    · simp [← P.coeff, hc]
    · cases i <;> simp [splice, ht, hG]
  let := P.p.toRingHom.toAlgebra
  have := P.away
  rw [h]
  exact (IsLocalization.Away.algebraMap_isUnit (S := P.Y.A) f).map (s.comp j.ψ)

/-- Clear powers of time, then the localization at `f`, as in
`PlaneChart.face_fraction`. Use the radial polynomials of the numerator
and the power of `f`, with every free coefficient zero. Apply the map
from `P.sectionAt 0` to the unit `P.p f` to see that the constant
coefficient of the latter is a unit. This works under just the section
hypothesis of `PlaneChart`, even if the entire face is unavailable. -/
theorem section_fraction (a : P.star.U.H.A) :
    ∃ (Q H : Polynomial S.H.A) (k : ℕ), IsUnit (H.coeff 0) ∧
      ∀ (g : Plot S.H) (r : ℂ) (p : Plot P.star.U.H),
        P.Along (Hom.id S.H) (fun _ => 0) g r p →
        (Q.map (S.H.eval (g.pt 0))).eval r =
          r ^ k * (H.map (S.H.eval (g.pt 0))).eval r * P.star.U.H.eval (p.pt 0) a := by
  obtain ⟨k, b, hb⟩ : ∃ (k : ℕ) (b : P.Y.A),
      a * P.star.loc.ψ (P.p (MvPolynomial.X none)) ^ k = P.star.loc.ψ b := by
    let := P.star.loc.ψ.toAlgebra
    have := P.star.inlet.away
    exact IsLocalization.Away.surj (P.p (MvPolynomial.X none)) a
  obtain ⟨m, q, hq⟩ : ∃ (m : ℕ) (q : MvPolynomial (Option τ) S.A), b * P.p f ^ m = P.p q := by
    let := P.p.toRingHom.toAlgebra
    have := P.away
    exact IsLocalization.Away.surj f b
  let e : MvPolynomial (Option τ) S.A →+* Polynomial S.A :=
    MvPolynomial.eval₂Hom Polynomial.C (splice (fun _ => 0) Polynomial.X)
  have value {R : Type} [CommRing R] (s : S.A →+* R) (r : R) (q : MvPolynomial (Option τ) S.A) :
      ((e q).map s).eval r = MvPolynomial.eval₂Hom s (splice (fun _ => 0) r) q := by
    suffices h : ((Polynomial.evalRingHom r).comp (Polynomial.mapRingHom s)).comp e =
        MvPolynomial.eval₂Hom s (splice (fun _ => 0) r) from RingHom.congr_fun h q
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
    · simp [e]
    · cases i <;> simp [e, splice]
  refine ⟨e q, e (f ^ m), k, ?_, fun g r p hp => ?_⟩
  · rw [Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.map_id (p := e _), value, map_pow]
    exact (section_unit P _).pow m
  let u := P.star.U.H.eval (p.pt 0)
  have hu (q) : u (P.star.loc.ψ (P.p q)) =
      MvPolynomial.eval₂Hom (S.H.eval (g.pt 0)) (splice (fun _ => 0) r) q :=
    (RingHom.congr_fun hp.self_of_nhds q).trans (by simp)
  have time : u (P.star.loc.ψ (P.p (MvPolynomial.X none))) = r :=
    (hu _).trans (MvPolynomial.eval₂Hom_X' _ _ _)
  rw [value, value, ← hu, ← hu, ← hq, map_mul P.star.loc.ψ, ← hb, ← time]
  simp only [map_mul, map_pow]
  ring

/-- The constant term of a removable tangential coefficient descends.
We extract it on the section by the same argument as `along_hit`. -/
theorem hit (ω : Ω[P.star.U.H.A⁄ℚ]) :
    ∃ η : Ω[S.H.A⁄ℚ], ∀ (g : Plot S.H) (a : ℂ → ℂ), ContinuousAt a 0 →
      (∀ᶠ r in 𝓝[≠] (0 : ℂ), ∃ p, P.Along (Hom.id S.H) (fun _ => 0) g r p ∧
        p.hit ω = a r) → a 0 = g.hit η := by
  obtain ⟨m, b, ξ, hξ⟩ := P.tangent_expansion (Hom.id S.H) (fun _ => 0) ω
  let Y := {x : Plot S.H × ℂ × Plot P.star.U.H //
    P.Along (Hom.id S.H) (fun _ => 0) x.1 x.2.1 x.2.2}
  obtain ⟨Q, H, k, hu, he⟩ := collect_fractions (fun x : Y => S.H.eval (x.val.1.pt 0))
    (fun x => x.val.2.1) (fun x i => P.star.U.H.eval (x.val.2.2.pt 0) (b i)) (by
      intro i
      obtain ⟨q, h, l, unit, eq⟩ := section_fraction P (b i)
      exact ⟨q, h, l, unit, fun x => eq _ _ _ x.property⟩)
  obtain ⟨η, hη⟩ := tangent_coefficient ξ Q H k hu
  refine ⟨η, fun g a ha hp => hη g a ha ?_⟩
  filter_upwards [hp] with r hr
  obtain ⟨p, h, e⟩ := hr
  rw [← e, hξ g r p h, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_assoc]
  exact congrArg (· * g.hit (ξ i)) (he ⟨(g, r, p), h⟩ i)

omit [Finite ι] [Finite τ] in
/-- Near time zero, a base point and a time lift continuously to the chart, with every free
coefficient zero. -/
private lemma exists_lift :
    ∃ y : S.H.Pt × ℂ → P.Y.H.Pt, ∀ s, ∀ᶠ x in 𝓝 (s, (0 : ℂ)), ContinuousAt y x ∧
      (y x).toRingHom.comp P.p.toRingHom = Face.evalTime x.1 x.2 ∧
      y x (P.p (MvPolynomial.X none)) = x.2 ∧ P.x.pt (y x) = x.1 := by
  let := P.p.toRingHom.toAlgebra
  have : IsLocalization.Away f P.Y.A := P.away
  let D := {x : S.H.Pt × ℂ | Face.evalTime x.1 x.2 f ≠ 0}
  have cont (q : MvPolynomial (Option τ) S.A) :
      Continuous fun x : S.H.Pt × ℂ => Face.evalTime x.1 x.2 q :=
    Face.continuous_evalTime continuous_fst continuous_snd q
  have openD : IsOpen D := isOpen_ne_fun (cont f) continuous_const
  have lift (x : S.H.Pt × ℂ) (hx : x ∈ D) :
      ∃ y : P.Y.H.Pt, y.toRingHom.comp P.p.toRingHom = Face.evalTime x.1 x.2 := by
    have h := IsLocalization.Away.lift_comp (S := P.Y.A) f (Ne.isUnit hx)
    refine ⟨⟨IsLocalization.Away.lift f (Ne.isUnit hx), fun r => ?_⟩, h⟩
    rw [← P.p.commutes, IsScalarTower.algebraMap_apply E S.A (MvPolynomial (Option τ) S.A)]
    exact (RingHom.congr_fun h _).trans ((Face.evalTime_C _ _ _).trans (x.1.commutes' r))
  have : Nonempty P.Y.H.Pt := ⟨P.Y.a⟩
  choose! y hy using lift
  have cy : ContinuousOn y D := continuousOn_iff_continuous_domRestrict.mpr <|
    (Sol.continuous_iff _).mpr <| continuous_of_away f (fun x : D => (y x).toRingHom) fun q =>
      ((cont q).comp continuous_subtype_val).congr fun x => (RingHom.congr_fun (hy x x.2) q).symm
  refine ⟨y, fun s => ?_⟩
  filter_upwards [openD.mem_nhds (section_unit P s.toRingHom).ne_zero] with x hx
  have h := RingHom.congr_fun (hy x hx)
  exact ⟨cy.continuousAt (openD.mem_nhds hx), hy x hx, (h _).trans (Face.evalTime_X _ _ _),
    Sol.ext fun a => (congrArg (y x) (P.coeff a)).trans ((h _).trans (Face.evalTime_C _ _ _))⟩

variable {P}

omit [Finite ι] [Finite τ] in
/-- At a point of the face, the regular part of an expansion in any rational frame is a rational
multiple of the adapted value at its base point. -/
private lemma regular_face (h : P.Boundary V N U) {x : P.Y.H.Pt}
    (hx : x (P.p (MvPolynomial.X none)) = 0) (B : GL n ℚ) (W : P.Y.H.Pt → Matrix n n ℂ)
    (hW : ∀ᶠ y in 𝓝 x, ContinuousAt W y ∧
      ∀ v, Puiseux.q v = y (P.p (MvPolynomial.X none)) →
        ∃ t, P.star.loc.pt (P.star.U.H.loc t) = y ∧
          B.val.map φ * (V.P t).val = (1 + v • N.map φ) * W y) :
    ∃ g : GL n ℚ, W x = g.val.map φ * U (P.x.pt x) := by
  obtain ⟨C, Z, hz, hZ⟩ := h.expansion x hx
  obtain ⟨d, rfl, hd⟩ := P.time_slice x hx
  have td : Tendsto d (𝓝 0) (𝓝 (d 0)) := hd.self_of_nhds.1
  obtain ⟨g, -, e⟩ := compare_regular h.square (W ∘ d) (Z ∘ d) (by
    filter_upwards [hd, td.eventually hW, td.eventually hZ] with w hw hw₁ hw₂
    refine ⟨hw₁.1.comp hw.1, hw₂.1.comp hw.1, fun v hv => ?_⟩
    obtain ⟨u, hu, eu⟩ := hw₁.2 v (hv.trans hw.2.symm)
    obtain ⟨l, hl, el⟩ := hw₂.2 v (hv.trans hw.2.symm)
    have e := P.star.inj (hl.trans hu.symm)
    simp only [Function.comp_apply, ← eu, ← el]
    refine ⟨(GeneralLinearGroup.map φ C * V.P l).isUnit, B * V.shift l u e * C⁻¹, ?_⟩
    change (GeneralLinearGroup.map φ B * V.P u).val =
      (GeneralLinearGroup.map φ (B * V.shift l u e * C⁻¹) *
        (GeneralLinearGroup.map φ C * V.P l)).val
    simp only [V.P_eq l u e, map_mul, map_inv, mul_assoc, inv_mul_cancel_left])
  exact ⟨g, hz ▸ e⟩

/-- The base plot and time give a single strip with a constant rational
change at time zero. On a neighbourhood of the origin use the chart with
free coordinates zero, `g.glass.eventually` and `h.expansion`. Absorb the
left rational factor by conjugating the nilpotent and multiplying the
regular part on the left by its inverse. For the zero slice use
`compare_regular` as in `Boundary.base_patches` at each point of the
plot. The ratio to `C.value` is continuous, rational and hence constant
on a small disc. Invertibility at the origin follows from `C.eq`. -/
theorem strip (h : P.Boundary V N U) (C : Continued S.H N U) (g : Plot S.H) :
    ∃ (T : MarkedStrip V ((0 : ℂ), (0 : ℂ)) Prod.snd) (B : GL n ℚ),
      P.Located T.mark (fun z => S.H.loc (g.pt z.1)) (fun _ _ => 0) (0, 0) Prod.snd ∧
      ∀ᶠ t in 𝓝 (0 : ℂ), (C.value (g.pt t)).val = B.val.map φ * T.U (t, 0) := by
  obtain ⟨y, lift⟩ := exists_lift P
  obtain ⟨cy, -, time, base⟩ := (lift (S.H.loc (g.pt 0))).self_of_nhds
  obtain ⟨B, W, hW₀, hW⟩ := h.expansion _ time
  let c (x : ℂ × ℂ) := (S.H.loc (g.pt x.1), x.2)
  have hc : ∀ᶠ x in 𝓝 ((0 : ℂ), (0 : ℂ)), ContinuousAt c x := by
    filter_upwards [(continuous_fst.tendsto ((0 : ℂ), (0 : ℂ))).eventually g.glass.eventually]
      with x hx
    have := hx.cont
    fun_prop
  have hy := hc.self_of_nhds.eventually (lift _)
  have near := hc.self_of_nhds.eventually (cy.eventually hW)
  let ρ : GL n ℚ →* GL n ℂ := GeneralLinearGroup.map φ
  -- The strip in the original marking.
  let Good (x : ℂ × ℂ) (v : ℂ) (s : P.star.U.H.Mark) : Prop :=
    P.star.loc.pt (P.star.U.H.loc s) = y (c x) ∧
      (ρ B).val * (V.P s).val = (1 + v • N.map φ) * W (y (c x))
  let mark (x : ℂ × ℂ) (v : ℂ) : P.star.U.H.Mark := Classical.epsilon (Good x v)
  have hmark : ∀ᶠ x in 𝓝 ((0 : ℂ), (0 : ℂ)), ∀ v, Puiseux.q v = x.2 → Good x v (mark x v) := by
    filter_upwards [hy, near] with x ⟨_, _, time, _⟩ hx v hv
    exact Classical.epsilon_spec (hx.2 v (hv.trans time.symm))
  let T : MarkedStrip V ((0 : ℂ), (0 : ℂ)) Prod.snd :=
    { mark := mark
      N := B⁻¹.val * N * B.val
      square := by rw [← sq, Units.conj_pow', sq, h.square, mul_zero, zero_mul]
      U := fun x => (ρ B)⁻¹.val * W (y (c x))
      unit := by
        rw [hW₀, base]
        refine (ρ B)⁻¹.isUnit.mul (((ρ (C.g (g.pt 0))).isUnit_units_mul _).mp ?_)
        exact C.eq (g.pt 0) ▸ (C.value (g.pt 0)).isUnit
      regular := by
        filter_upwards [hc, hy, near] with x h₀ h₁ h₂
        exact ((h₂.1.comp h₁.1).comp h₀).const_mul _
      loc := by
        filter_upwards [hmark] with x h v hv
        exact P.star.inj ((h v hv).1.trans (h _ ((Puiseux.q_add_one v).trans hv)).1.symm)
      period := by
        filter_upwards [hmark] with x h v hv
        have hN : (B⁻¹.val * N * B.val).map φ = (ρ B)⁻¹.val * N.map φ * (ρ B).val := by
          simp only [Matrix.map_mul]
          rfl
        rw [← (ρ B).inv_mul_cancel_left (V.P _).val, (h v hv).2, hN]
        simp only [add_mul, mul_add, one_mul, smul_mul_assoc, mul_smul_comm, mul_assoc,
          Units.mul_inv_cancel_left] }
  obtain ⟨R, hR⟩ := Transport.rational_germ C.value C.cont (x := g.pt 0)
    (fun s => (ρ B)⁻¹.val * W (y (S.H.loc s, 0))) (by
      have cs : Continuous fun s : S.H.Mark => (S.H.loc s, (0 : ℂ)) := by fun_prop
      filter_upwards [(cs.tendsto (g.pt 0)).eventually (lift _),
        (cs.tendsto (g.pt 0)).eventually (cy.eventually hW.eventually_nhds)]
        with s ⟨cy, _, time, base⟩ hs
      refine ⟨((hs.self_of_nhds.1.comp cy).comp
        (f := fun s : S.H.Mark => (S.H.loc s, (0 : ℂ))) cs.continuousAt).const_mul _, ?_⟩
      obtain ⟨R, hR⟩ := regular_face h time B W hs
      refine ⟨B⁻¹ * R * (C.g s)⁻¹, ?_⟩
      rw [hR, base, C.eq]
      change (ρ B)⁻¹.val * ((ρ R).val * _) =
        (ρ (B⁻¹ * R * (C.g s)⁻¹)).val * ((ρ (C.g s)).val * _)
      simp only [map_mul, map_inv, Units.val_mul, mul_assoc, Units.inv_mul_cancel_left])
  refine ⟨T, R, ?_, g.cont.eventually hR⟩
  unfold Located
  filter_upwards [hmark, hy] with x h ⟨_, coords, _⟩ v hv
  exact (congrArg (fun p : P.Y.H.Pt => p.toRingHom.comp P.p.toRingHom) (h v hv).1).trans coords

omit [Finite ι] [Finite τ] in
/-- At each point near the origin with nonzero time, the regular factor of the strip satisfies
the equation of the connection in the base direction, along a lift of the translated base plot. -/
private lemma slide (good : X.Good) (per : X.P = V.P) (sound : Continuous V.P)
    (g : Plot S.H) (T : MarkedStrip V ((0 : ℂ), (0 : ℂ)) Prod.snd)
    (loc : P.Located T.mark (fun z => S.H.loc (g.pt z.1)) (fun _ _ => 0) (0, 0) Prod.snd) :
    ∀ᶠ y in 𝓝 ((0 : ℂ), (0 : ℂ)), y.2 ≠ 0 → ∃ p : Plot P.star.U.H,
      (∀ᶠ t in 𝓝 (0 : ℂ), P.coords (P.star.U.H.loc (p.pt t)) =
        Face.evalTime (S.H.loc (g.pt (y.1 + t))) y.2) ∧
      HasMatrixDerivAtZero (fun t => T.U (y.1 + t, y.2)) (T.U y * X.omega.map p.hit) := by
  unfold Located at loc
  filter_upwards [(continuous_fst.tendsto ((0 : ℂ), (0 : ℂ))).eventually g.glass.eventually,
    loc.eventually_nhds, T.regular.eventually_nhds, T.period.eventually_nhds] with y hg hl hr hp hy
  obtain ⟨d, hd⟩ : ∃ d, Puiseux.q d = y.2 := by
    rw [Puiseux.q_eq]
    exact ⟨_, Function.Periodic.qParam_right_inv one_ne_zero hy⟩
  have cy : Continuous fun t : ℂ => (y.1 + t, y.2) := by fun_prop
  have hy₀ : (y.1 + 0, y.2) = y := by rw [add_zero]
  have ty : Tendsto (fun t : ℂ => (y.1 + t, y.2)) (𝓝 0) (𝓝 y) := cy.tendsto' _ _ hy₀
  let s (t : ℂ) := T.mark (y.1 + t, y.2) d
  have coords : ∀ᶠ t in 𝓝 (0 : ℂ), P.coords (P.star.U.H.loc (s t)) =
      Face.evalTime (S.H.loc (g.pt (y.1 + t))) y.2 :=
    (ty.eventually hl).mono fun t ht => ht d hd
  -- Lift the translated plot through the chosen mark.
  have move : Glass (fun t => g.pt (y.1 + t)) 0 :=
    hg.comp_of_eq (f := fun t : ℂ => y.1 + t) (by fun_prop) (add_zero _)
  obtain ⟨ha, hu⟩ := P.chart_analytic (fun t => P.star.U.H.loc (s t))
    (fun t => S.H.loc (g.pt (y.1 + t))) (fun _ _ => 0) (fun _ => y.2) move.hol
    (fun _ => analyticAt_const) analyticAt_const (move.eventually.mono fun t ht =>
      ⟨S.H.loc.continuous.continuousAt.comp ht.cont, continuousAt_const, continuousAt_const⟩) coords
  obtain ⟨p, -, hp'⟩ := plot_through (fun t => P.star.U.H.loc (s t)) (s 0) rfl hu ha
  refine ⟨p, ?_, ?_⟩
  · filter_upwards [hp', coords] with t ht hc using ht.1 ▸ hc
  let L := T.N.map φ
  have deriv : HasMatrixDerivAtZero (fun t => (1 + d • L) * T.U (y.1 + t, y.2))
      ((1 + d • L) * T.U (y.1 + 0, y.2) * X.omega.map p.hit) := by
    refine sheet_derivative V X.omega (fun g i j => per ▸ good.fits g i j)
      (period_overlap V) p s (fun t => (1 + d • L) * T.U (y.1 + t, y.2)) ?_
    filter_upwards [hp', ty.eventually hp, ty.eventually hr] with t ht hq hc
    exact ⟨ht.1.symm, hq d hd,
      (hc.comp (f := fun t : ℂ => (y.1 + t, y.2)) cy.continuousAt).const_mul (1 + d • L),
      (Units.continuous_val.comp sound).continuousAt.comp ht.2⟩
  have cancel : (1 - d • L) * (1 + d • L) = 1 := by simp [L, sub_mul, mul_add, T.square_map]
  refine ((HasMatrixDerivAtZero.const (1 - d • L)).mul deriv).congr (.of_forall fun t => ?_) ?_
  · simp only [← mul_assoc, cancel, one_mul]
  · simp only [← mul_assoc, cancel, one_mul, zero_mul, zero_add, hy₀]

/-- Work near each point of the bidisc with nonzero time. Choose a
logarithm of that time, constant along the slice. Use the germ of the
translated plot (`g.glass.eventually`), `chart_analytic` and
`plot_through` as in `Located.parallel`. Apply `sheet_derivative` using
`good.P_eq` and `good.fits` transported by `per`. Cancel the constant
unipotent factor. At base parameter zero retain the same lifted plot
for all entries of the connection. -/
theorem parallel (good : X.Good) (per : X.P = V.P) (sound : Continuous V.P)
    (g : Plot S.H) (T : MarkedStrip V ((0 : ℂ), (0 : ℂ)) Prod.snd)
    (loc : P.Located T.mark (fun z => S.H.loc (g.pt z.1)) (fun _ _ => 0) (0, 0) Prod.snd) :
    (∀ᶠ y in 𝓝 ((0 : ℂ), (0 : ℂ)), y.2 ≠ 0 → ∀ i j,
      DifferentiableAt ℂ (fun t => T.U (t, y.2) i j) y.1) ∧
    ∀ᶠ r in 𝓝[≠] (0 : ℂ), ∃ p, P.Along (Hom.id S.H) (fun _ => 0) g r p ∧
      HasMatrixDerivAtZero (fun t => T.U (t, r)) (T.U (0, r) * X.omega.map p.hit) := by
  have key := slide good per sound g T loc
  constructor
  · filter_upwards [key] with y hy h i j
    obtain ⟨p, -, hp⟩ := hy h
    simpa using (differentiableAt_comp_add_left (f := fun t => T.U (t, y.2) i j) y.1).mp
      (hp i j).differentiableAt
  · have ht : Tendsto (fun r : ℂ => ((0 : ℂ), r)) (𝓝[≠] 0) (𝓝 (0, 0)) :=
      tendsto_const_nhds.prodMk_nhds (tendsto_id.mono_left nhdsWithin_le_nhds)
    filter_upwards [ht.eventually key, self_mem_nhdsWithin] with r h hr
    obtain ⟨p, along, hp⟩ := h hr
    exact ⟨p, by simpa [Along, Face.evalTime, Hall.eval] using along, by simpa using hp⟩

/-- Take the limit on a smaller common disc. Joint continuity gives
locally uniform convergence in the first variable as the second tends
to zero. Use the theorem on limits of holomorphic functions and their
derivatives, entry by entry. Define `G r` by multiplying that derivative
at zero on the left by the inverse of `Y (0,r)`. The inverse is continuous
near zero. Derivative uniqueness and cancellation give the last clause. -/
theorem removable (Y : ℂ × ℂ → Matrix n n ℂ)
    (reg : ∀ᶠ y in 𝓝 ((0 : ℂ), (0 : ℂ)), ContinuousAt Y y)
    (unit : IsUnit (Y (0, 0)))
    (hol : ∀ᶠ y in 𝓝 ((0 : ℂ), (0 : ℂ)), y.2 ≠ 0 → ∀ i j,
      DifferentiableAt ℂ (fun t => Y (t, y.2) i j) y.1) :
    ∃ G : ℂ → Matrix n n ℂ, (∀ i j, ContinuousAt (fun r => G r i j) 0) ∧
      HasMatrixDerivAtZero (fun t => Y (t, 0)) (Y (0, 0) * G 0) ∧
      ∀ᶠ r in 𝓝[≠] (0 : ℂ), ∀ M, HasMatrixDerivAtZero (fun t => Y (t, r)) (Y (0, r) * M) →
        M = G r := by
  obtain ⟨ε, hε, hY⟩ := Metric.eventually_nhds_iff_ball.mp (reg.and hol)
  rw [← ball_prod_same] at hY
  have zero : (0 : ℂ) ∈ Metric.ball (0 : ℂ) ε := Metric.mem_ball_self hε
  have unif (i j : n) : TendstoLocallyUniformlyOn (fun r t => Y (t, r) i j)
      (fun t => Y (t, 0) i j) (𝓝[≠] 0) (Metric.ball 0 ε) := by
    rw [Metric.isOpen_ball.tendstoLocallyUniformlyOn_iff_forall_tendsto]
    intro t ht
    have hc : ContinuousAt (fun y => Y y i j) (t, 0) :=
      (continuous_id.matrix_elem i j).continuousAt.comp (hY (t, 0) ⟨ht, zero⟩).1
    have h : ContinuousAt (fun x : ℂ × ℂ => (Y (x.2, 0) i j, Y (x.2, x.1) i j)) (0, t) :=
      (hc.comp_of_eq (f := fun x : ℂ × ℂ => (x.2, 0)) (by fun_prop) rfl).prodMk
        (hc.comp_of_eq (f := Prod.swap) (by fun_prop) rfl)
    exact (h.tendsto.mono_left ((prod_mono_left _ nhdsWithin_le_nhds).trans
      nhds_prod_eq.ge)).mono_right (nhds_le_uniformity _)
  have diff (i j : n) : ∀ᶠ r in 𝓝[≠] (0 : ℂ),
      DifferentiableOn ℂ (fun t => Y (t, r) i j) (Metric.ball 0 ε) := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hε)] with r hr hb t ht
    exact ((hY (t, r) ⟨ht, hb⟩).2 hr i j).differentiableWithinAt
  let D (r : ℂ) : Matrix n n ℂ := .of fun i j => deriv (fun t => Y (t, r) i j) 0
  have cD : ContinuousAt D 0 := continuousAt_iff_punctured_nhds.mpr <|
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j =>
      ((unif i j).deriv (diff i j) Metric.isOpen_ball).tendsto_at zero
  have cY : ContinuousAt (fun r => Y (0, r)) 0 :=
    reg.self_of_nhds.comp (f := fun r : ℂ => ((0 : ℂ), r)) (by fun_prop)
  have det : (Y (0, 0)).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp unit).ne_zero
  have cI : ContinuousAt (fun r => (Y (0, r))⁻¹) 0 :=
    (continuousAt_matrix_inv _ (by
      simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ det)).comp cY
  refine ⟨fun r => (Y (0, r))⁻¹ * D r, fun i j => ?_, fun i j => ?_, ?_⟩
  · exact (continuous_id.matrix_elem i j).continuousAt.comp (cI.mul cD)
  · rw [Matrix.mul_nonsing_inv_cancel_left _ _ det.isUnit]
    exact (((unif i j).differentiableOn (diff i j) Metric.isOpen_ball).differentiableAt
      (Metric.ball_mem_nhds _ hε)).hasDerivAt
  · filter_upwards [nhdsWithin_le_nhds
      ((continuous_id.matrix_det.continuousAt.comp cY).eventually_ne det)]
      with r (hr : (Y (0, r)).det ≠ 0) M hM
    have hd : D r = Y (0, r) * M := Matrix.ext fun i j => (hM i j).deriv
    rw [hd, Matrix.nonsing_inv_mul_cancel_left _ _ hr.isUnit]

end SectionConjecture.LogBound.PlaneAnchor.PlaneChart.BaseSlice
