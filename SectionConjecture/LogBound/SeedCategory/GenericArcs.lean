import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection.CoordinateSlopes
import OAI.AlgebraicGeometry.ZilberPink.Availability.ArcInput
import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Linear.Flags
import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Linear.GL
import OAI.NumberTheory.Transcendence.MumfordTate.Laurent.Basic
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.Comparison
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.TransportLaws
import SectionConjecture.LogBound.SeedCategory.ArcFrames

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedCategory.GenericArcs

open Matrix
open scoped PowerSeries LaurentSeries
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems FormalFlags
open OAI.AlgebraicGeometry.ZilberPink OAI.AlgebraicGeometry.ZilberPink.FlagGeneration
open GeometricDetection Transport HodgeMetric Availability Period Nonstandard

section Algebra

variable {I K : Type} [Field K]

/-- The line `x = η + X • a` substituted into a polynomial in the coordinates. -/
def lineSubst (η a : I → K) (P : MvPolynomial I K) : K⟦X⟧ :=
  MvPolynomial.eval₂ PowerSeries.C
    (fun k => PowerSeries.C (η k) + PowerSeries.X * PowerSeries.C (a k)) P

/-- The rational function `P / Q` along the line `x = η + X • a`, as a power series. -/
def lineSeries (η a : I → K) (P Q : MvPolynomial I K) : K⟦X⟧ :=
  lineSubst η a P * (lineSubst η a Q)⁻¹

variable {n : Type} [DecidableEq I]

/-- The generic formal transport along the axis `j` with slope one: frame `Pg / Qg`,
connection `Pω / Qω` (entrywise rational functions of the coordinates), labels `e₀`. -/
def genericTransport (η : I → K) (j : I) (Pg Qg Pω Qω : Matrix n n (MvPolynomial I K))
    (e₀ : n → ℤ) : FormalTransport K n where
  ω := Matrix.of fun r c => lineSeries η (Pi.single j 1) (Pω r c) (Qω r c)
  G := Matrix.of fun r c => lineSeries η (Pi.single j 1) (Pg r c) (Qg r c)
  e := e₀

/-- The value at the centre `η` of an entrywise rational matrix `P / Q`. -/
def centreValue (η : I → K) (P Q : Matrix n n (MvPolynomial I K)) : Matrix n n K :=
  Matrix.of fun r c => (P r c).eval η / (Q r c).eval η

omit [DecidableEq I] in
/-- The substitution of a line is the power series of a polynomial in the line parameter. -/
theorem lineSubst_eq_coe (η a : I → K) (P : MvPolynomial I K) :
    lineSubst η a P = ((MvPolynomial.eval₂ Polynomial.C
      (fun k => Polynomial.C (η k) + Polynomial.X * Polynomial.C (a k)) P : Polynomial K) :
        K⟦X⟧) := by
  rw [lineSubst, ← Polynomial.coeToPowerSeries.ringHom_apply, MvPolynomial.eval₂_comp_left]
  congr 1
  · ext c
    simp
  · funext k
    simp only [Function.comp_apply, map_add, map_mul, Polynomial.coeToPowerSeries.ringHom_apply,
      Polynomial.coe_C, Polynomial.coe_X]

omit [DecidableEq I] in
/-- The constant coefficient of the substitution of a line is the value at its centre. -/
theorem constantCoeff_lineSubst (η a : I → K) (P : MvPolynomial I K) :
    PowerSeries.constantCoeff (lineSubst η a P) = P.eval η := by
  rw [lineSubst, MvPolynomial.eval₂_comp_left]
  show _ = MvPolynomial.eval₂ (RingHom.id K) η P
  congr 1
  funext k
  simp

omit [DecidableEq I] in
/-- The constant coefficient of `lineSeries` is the value of `P / Q` at the centre. -/
theorem constantCoeff_lineSeries (η a : I → K) (P Q : MvPolynomial I K) :
    PowerSeries.constantCoeff (lineSeries η a P Q) = P.eval η / Q.eval η := by
  rw [lineSeries, map_mul, PowerSeries.constantCoeff_inv, constantCoeff_lineSubst,
    constantCoeff_lineSubst, div_eq_mul_inv]

omit [DecidableEq I] in
/-- `P / Q` along the line `x = η + X • a` specializes, along `τ`, at parameters `s y`, to values
`b y` with `b y * Q = P` at the points `x y = τ η + s y • τ a`, if `Q` does not vanish at them nor
at the centre. -/
theorem lineSeries_spec {L : Type} [Field L] (τ : K →+* L) (η a : I → K)
    (P Q : MvPolynomial I K) (hQ : Q.eval η ≠ 0) {Y : Type*} (s : Y → L) (x : Y → I → L)
    (b : Y → L) (hx : ∀ y k, x y k = τ (η k) + s y * τ (a k))
    (hb : ∀ y, Q.eval₂ τ (x y) ≠ 0 ∧ b y * Q.eval₂ τ (x y) = P.eval₂ τ (x y)) :
    RationalSpecialization τ s (lineSeries η a P Q) b := by
  have ev (R : MvPolynomial I K) (y : Y) :
      (MvPolynomial.eval₂ Polynomial.C
        (fun k => Polynomial.C (η k) + Polynomial.X * Polynomial.C (a k)) R).eval₂ τ (s y) =
        R.eval₂ τ (x y) := by
    rw [← Polynomial.coe_eval₂RingHom, MvPolynomial.eval₂_comp_left]
    congr 1
    · ext c
      simp
    · funext k
      simp only [Function.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_add,
        Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X, hx]
  have hq : PowerSeries.constantCoeff (lineSubst η a Q) ≠ 0 := by
    rwa [constantCoeff_lineSubst]
  refine ⟨MvPolynomial.eval₂ Polynomial.C
    (fun k => Polynomial.C (η k) + Polynomial.X * Polynomial.C (a k)) P,
    MvPolynomial.eval₂ Polynomial.C
    (fun k => Polynomial.C (η k) + Polynomial.X * Polynomial.C (a k)) Q, ?_, ?_, fun y => ?_⟩
  · rwa [← Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.constantCoeff_coe,
      ← lineSubst_eq_coe, constantCoeff_lineSubst]
  · rw [← lineSubst_eq_coe, ← lineSubst_eq_coe, lineSeries, mul_left_comm,
      PowerSeries.mul_inv_cancel _ hq, mul_one]
  · rw [ev, ev]
    exact ⟨(hb y).1, by rw [mul_comm]; exact (hb y).2⟩

end Algebra

/-- A specialization along `τ.comp σ` is a specialization, along `τ`, of the series mapped
coefficientwise by `σ`. -/
theorem rationalSpecialization_map {K₀ K L : Type} [Field K₀] [Field K] [Field L]
    (σ : K₀ →+* K) (τ : K →+* L) {Y : Type*} {z : Y → L} {f : K₀⟦X⟧} {b : Y → L}
    (h : RationalSpecialization (τ.comp σ) z f b) :
    RationalSpecialization τ z (PowerSeries.map σ f) b := by
  obtain ⟨p, q, hq, hf, hb⟩ := h
  refine ⟨p.map σ, q.map σ, ?_, ?_, fun y => ?_⟩
  · rw [Polynomial.eval_zero_map]
    exact (map_ne_zero σ).mpr hq
  · rw [Polynomial.polynomial_map_coe, Polynomial.polynomial_map_coe, ← map_mul, hf]
  · rw [Polynomial.eval₂_map, Polynomial.eval₂_map]
    exact hb y

/-- The arc flag of a formal transport base-changed coefficientwise along a field embedding `σ`
is the base change of its arc flag: the transport is the unique solution of its initial value
problem (characteristic zero), so it commutes with `σ`, and `framed` commutes with `vecScale`. -/
theorem transport_F_map {K L : Type} [Field K] [Field L] [CharZero K] [CharZero L]
    {n : Type} [DecidableEq n] [Fintype n] (σ : K →+* L) (W : FormalTransport K n)
    (W' : FormalTransport L n) (hω : W'.ω = W.ω.map (PowerSeries.map σ))
    (hG : W'.G = W.G.map (PowerSeries.map σ)) (he : W'.e = W.e) :
    W'.F = W.F.vecScale (LaurentSeries.mapHom σ) := by
  have dmap (f : K⟦X⟧) : PowerSeries.derivative (R := L) (PowerSeries.map σ f) =
      PowerSeries.map σ (PowerSeries.derivative (R := K) f) := by
    ext k
    simp [PowerSeries.coeff_derivative]
  have hP : W'.P = W.P.map (PowerSeries.map σ) := by
    refine IVP.unique (B := W'.ω) W'.ode ?_ ?_
    · have e : (W.P.map (PowerSeries.map σ)).map (PowerSeries.derivative (R := L)) =
          (W.P.map (PowerSeries.derivative (R := K))).map (PowerSeries.map σ) := by
        exact Matrix.ext fun a b => dmap _
      rw [e, W.ode, Matrix.map_mul, hω]
    · have e : (W.P.map (PowerSeries.map σ)).map PowerSeries.constantCoeff =
          (W.P.map PowerSeries.constantCoeff).map σ := by
        refine Matrix.ext fun a b => ?_
        rw [Matrix.map_apply, Matrix.map_apply, Matrix.map_apply, Matrix.map_apply,
          ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
          PowerSeries.coeff_zero_eq_constantCoeff_apply]
      rw [W'.init, e, W.init, Matrix.map_one _ σ.map_zero σ.map_one]
  have hM : W'.M = W.M.map (PowerSeries.map σ) := by
    rw [FormalTransport.M, FormalTransport.M, hP, hG, Matrix.map_mul]
  unfold FormalTransport.F
  rw [ModuleFlag.scale_frame, hM, he, Matrix.map_map, Matrix.map_map]
  congr 2
  funext f
  exact (LaurentSeries.mapHom_coe σ f).symm

/-- A matrix specialization only depends on the values of the specialized matrices. -/
theorem matrixSpecialization_congr {K L : Type} [Field K] [Field L] {Y : Type*} {n : Type}
    {σ : K →+* L} {z : Y → L} {A : Matrix n n K⟦X⟧} {B B' : Y → Matrix n n L}
    (h : MatrixSpecialization σ z A B) (e : ∀ y, B y = B' y) : MatrixSpecialization σ z A B' := by
  rwa [← funext e]

open OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation (push std) in
/-- `arcFlag_eq_of_adapted` (`ArcFrames.lean`) for an arc whose points are indexed by any type
`Y`, through their parameters `z : Y → C` (several points may share a parameter), with
infinitely many parameters. -/
theorem arcFlag_eq_of_spec {K C : Type} [Field K] [Field C] [CharZero K] {n : Type}
    [DecidableEq n] [Fintype n] (σ : K →+* C) {Y : Type*} (z : Y → C)
    (hz : (Set.range z).Infinite) (W₁ W₂ : FormalTransport K n) (h₁ : W₁.Ready)
    (h₂ : W₂.Ready) (ω G₁ G₂ : Y → Matrix n n C)
    (hω₁ : MatrixSpecialization σ z W₁.ω ω) (hω₂ : MatrixSpecialization σ z W₂.ω ω)
    (hG₁ : MatrixSpecialization σ z W₁.G G₁) (hG₂ : MatrixSpecialization σ z W₂.G G₂)
    (adapt : ∀ y, IsUnit (G₁ y) → IsUnit (G₂ y) →
      push (G₁ y) (std W₁.e) = push (G₂ y) (std W₂.e)) :
    W₁.F = W₂.F := by
  classical
  let lift (A : Y → Matrix n n C) (c : C) : Matrix n n C :=
    if h : c ∈ Set.range z then A h.choose else 0
  have spec (f : Matrix n n K⟦X⟧) (A : Y → Matrix n n C) (h : MatrixSpecialization σ z f A)
      (r c : n) : SpecializesOn σ (Set.range z) (f r c) (fun t => lift A t r c) := by
    have h' := (h r c).pull (fun t : Set.range z => t.2.choose)
    unfold SpecializesOn
    convert h' using 1
    · funext t
      exact t.2.choose_spec.symm
    · funext t
      simp only [lift, Function.comp_apply, dite_eq_left t.2]
  refine SeedCategory.arcFlag_eq_of_adapted σ hz W₁ W₂ h₁ h₂ (lift ω) (lift G₁) (lift G₂)
    (spec _ _ hω₁) (spec _ _ hω₂) (spec _ _ hG₁) (spec _ _ hG₂) ?_
  intro c hc u₁ u₂
  simp only [lift, dite_eq_left hc] at u₁ u₂ ⊢
  exact adapt _ u₁ u₂

variable [Tangent.Current]

/-- The frame of a Hodge estimate in another gauge `g`. -/
def chartFrame {n : Type} [DecidableEq n] [Fintype n] (Y : HodgeEstimate n)
    (g : Matrix n n Y.B.A) (y : Y.B.D.Mark) : Matrix n n ℂ :=
  g.map (faceVal Y.B y)

/-- Comparison of the packet's two test flags with generic ones (statement only). -/
theorem tread_generic : ∀ᵂ M, ∀ [AutWorld M] {n : Ix} [Finite n.E] {Y : EstimateFamily n}
    [Finite (Ax Y)] {S : Scale} {y : Y.Mark} (r : CompatibleFrame Y S y) (j : Ax Y)
    {K₀ : Type} [Field K₀] [CharZero K₀] (σ : K₀ →+* S.K) (η : Ax Y → K₀)
    (g₀ : ★(Matrix n.α n.α Y.B.A)) (e : ★(n.α → ℤ)) (e₀ : n.E → ℤ)
    (Pg Qg Pω Qω : Matrix n.E n.E (MvPolynomial (Ax Y) K₀)),
    -- (a) σ evaluates the generic centre `η` at the centre `y` of the stage
    (∀ k, σ (η k) = r.b k) →
    -- (b) the stage gauge and the chart `(g₀, e)` are adapted; `e₀` are the chart's labels
    ☆(Y.V.Adapts Y.g Y.e) → ☆(Y.V.Adapts g₀ e) →
    (fun r => (e₀ r : ★ℤ)) = asVec ℤ n.E ✧e →
    -- (c) the chart's frame is `Pg / Qg` in the coordinates, at every point
    (∀ (z : Y.Mark) (a b : n.E),
      (Qg a b).eval₂ (S.K.subtype.comp σ) (loc Y z) ≠ 0 ∧
      asMat ℂ n.E n.E ✧(chartFrame Y g₀ ⬡z) a b * (Qg a b).eval₂ (S.K.subtype.comp σ) (loc Y z)
        = (Pg a b).eval₂ (S.K.subtype.comp σ) (loc Y z)) →
    -- (d) the connection along the axis `j` is `Pω / Qω` in the coordinates, at every point
    (∀ (z : Y.Mark) (a b : n.E),
      (Qω a b).eval₂ (S.K.subtype.comp σ) (loc Y z) ≠ 0 ∧
      formAt Y j z a b * (Qω a b).eval₂ (S.K.subtype.comp σ) (loc Y z)
        = (Pω a b).eval₂ (S.K.subtype.comp σ) (loc Y z)) →
    -- (e) regular, with invertible frame, at the generic centre
    (∀ a b, (Qg a b).eval η ≠ 0 ∧ (Qω a b).eval η ≠ 0) →
    (centreValue η Pg Qg).det ≠ 0 →
    (r.tread j 1).F = (genericTransport η j Pg Qg Pω Qω e₀).F.vecScale (LaurentSeries.mapHom σ) ∧
      r.frameFamily.flag = (framed (centreValue η Pg Qg) e₀).vecScale σ := by
  eventually M =>
  intro _ n _ Y _ S y r j K₀ _ _ σ η g₀ e e₀ Pg Qg Pω Qω hb hY hg he₀ hc hd hreg hdet
  -- The two adapted gauges give the same filtered flag wherever both frames are units.
  have adapt (z : Y.Mark) (u₁ : IsUnit (Y.frame z))
      (u₂ : IsUnit (asMat ℂ n.E n.E ✧(chartFrame Y g₀ ⬡z))) :
      FlagInterpolation.push (Y.frame z) (FlagInterpolation.std r.e) =
        FlagInterpolation.push (asMat ℂ n.E n.E ✧(chartFrame Y g₀ ⬡z))
          (FlagInterpolation.std e₀) := by
    rw [‡(asFlt_std ℂ) n.E _ _ r.labels, ‡(asFlt_std ℂ) n.E _ _ he₀, ‡(asFlt_push ℂ),
      ‡(asFlt_push ℂ)]
    rw [‡(asMat_isUnit ℂ)] at u₁ u₂
    congr 1
    transfer [hY, hg, u₁, u₂]
    exact (hY _ u₁).symm.trans (hg _ u₂)
  -- The generic transport, its base change `W₂` along `σ`, and their readiness.
  set W₀ := genericTransport η j Pg Qg Pω Qω e₀
  let W₂ : FormalTransport S.K n.E :=
    ⟨W₀.ω.map (PowerSeries.map σ), W₀.G.map (PowerSeries.map σ), e₀⟩
  have hF : W₂.F = W₀.F.vecScale (LaurentSeries.mapHom σ) :=
    transport_F_map σ W₀ W₂ rfl rfl rfl
  have hG₀ : W₀.G.map PowerSeries.constantCoeff = centreValue η Pg Qg :=
    Matrix.ext fun a b => constantCoeff_lineSeries _ _ _ _
  have uc : IsUnit (centreValue η Pg Qg) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
  have u₀ : IsUnit W₀.G := by
    rw [Matrix.isUnit_iff_isUnit_det, PowerSeries.isUnit_iff_constantCoeff, RingHom.map_det,
      RingHom.mapMatrix_apply, hG₀, ← Matrix.isUnit_iff_isUnit_det]
    exact uc
  have h₂ : W₂.Ready := by
    show IsUnit (W₀.G.map (PowerSeries.map σ))
    exact (RingHom.mapMatrix (PowerSeries.map σ)).isUnit_map u₀
  -- The stage arc of slope one along the axis `j`, through the home pick: its points `d` lie
  -- on the line `x = σ η + d.s • σ (Pi.single j 1)`.
  set V := r.frameFamily.arcFrame (Pi.single j (1 : S.K))
  have hx (d : r.restrictedCoordinates.ArcPoint (Pi.single j (1 : S.K))
      r.restrictedCoordinates.home) (k : Ax Y) :
      loc Y d.y.val k = (S.K.subtype.comp σ) (η k) +
        d.s * (S.K.subtype.comp σ) ((Pi.single j 1 : Ax Y → K₀) k) := by
    have h := d.on_arc k
    change loc Y d.y.val k = ((r.b k : S.K) : ★ℂ) +
      d.s * (((Pi.single j 1 : Ax Y → S.K) k : S.K) : ★ℂ) at h
    have hs : σ ((Pi.single j 1 : Ax Y → K₀) k) = (Pi.single j 1 : Ax Y → S.K) k := by
      rcases eq_or_ne k j with rfl | hk
      · simp
      · simp [Pi.single_eq_of_ne hk]
    rw [h, ← hb k, RingHom.comp_apply, RingHom.comp_apply, hs]
    rfl
  -- The stage transport specializes to the connection along `j` and to the stage frame.
  have hsum (d : r.restrictedCoordinates.ArcPoint (Pi.single j (1 : S.K))
      r.restrictedCoordinates.home) :
      ∑ i, r.restrictedCoordinates.home ((Pi.single j 1 : Ax Y → S.K) i) •
        r.frameFamily.ω i d.y = formAt Y j d.y.val := by
    rw [Finset.sum_eq_single j]
    · simp only [Pi.single_eq_same, map_one, one_smul]
      rfl
    · intro i _ hi
      simp only [Pi.single_eq_of_ne hi, map_zero, zero_smul]
    · intro h
      exact absurd (Finset.mem_univ j) h
  have hω₁ : MatrixSpecialization S.K.subtype
      (fun d : r.restrictedCoordinates.ArcPoint (Pi.single j (1 : S.K))
        r.restrictedCoordinates.home => d.s) (r.tread j 1).ω
      (fun d => formAt Y j d.y.val) :=
    matrixSpecialization_congr (V.ω_spec _ r.restrictedCoordinates.member) hsum
  have hG₁ : MatrixSpecialization S.K.subtype
      (fun d : r.restrictedCoordinates.ArcPoint (Pi.single j (1 : S.K))
        r.restrictedCoordinates.home => d.s) (r.tread j 1).G
      (fun d => Y.frame d.y.val) :=
    V.g_spec _ r.restrictedCoordinates.member
  -- `W₂` specializes to the same connection, by (d), and to the chart's frame, by (c).
  have hω₂ : MatrixSpecialization S.K.subtype
      (fun d : r.restrictedCoordinates.ArcPoint (Pi.single j (1 : S.K))
        r.restrictedCoordinates.home => d.s) W₂.ω (fun d => formAt Y j d.y.val) := by
    intro a b
    have h := lineSeries_spec (S.K.subtype.comp σ) η (Pi.single j 1) (Pω a b) (Qω a b)
      (hreg a b).2 (fun d : r.restrictedCoordinates.ArcPoint (Pi.single j (1 : S.K))
        r.restrictedCoordinates.home => d.s) (fun d => loc Y d.y.val) _ hx
        (fun d => hd d.y.val a b)
    have e₁ : W₂.ω a b = PowerSeries.map σ (W₀.ω a b) := rfl
    have e₂ : W₀.ω a b = lineSeries η (Pi.single j 1) (Pω a b) (Qω a b) := rfl
    rw [e₁, e₂]
    exact rationalSpecialization_map σ S.K.subtype h
  have hG₂ : MatrixSpecialization S.K.subtype
      (fun d : r.restrictedCoordinates.ArcPoint (Pi.single j (1 : S.K))
        r.restrictedCoordinates.home => d.s) W₂.G
      (fun d => asMat ℂ n.E n.E ✧(chartFrame Y g₀ ⬡d.y.val)) := by
    intro a b
    have h := lineSeries_spec (S.K.subtype.comp σ) η (Pi.single j 1) (Pg a b) (Qg a b)
      (hreg a b).1 (fun d : r.restrictedCoordinates.ArcPoint (Pi.single j (1 : S.K))
        r.restrictedCoordinates.home => d.s) (fun d => loc Y d.y.val) _ hx
        (fun d => hc d.y.val a b)
    have e₁ : W₂.G a b = PowerSeries.map σ (W₀.G a b) := rfl
    have e₂ : W₀.G a b = lineSeries η (Pi.single j 1) (Pg a b) (Qg a b) := rfl
    rw [e₁, e₂]
    exact rationalSpecialization_map σ S.K.subtype h
  -- Same flag on the infinitely many points of the arc (`CompatibleFrame.wide`).
  have adapt' : ∀ d : r.restrictedCoordinates.ArcPoint (Pi.single j (1 : S.K))
      r.restrictedCoordinates.home, IsUnit (Y.frame d.y.val) →
      IsUnit (asMat ℂ n.E n.E ✧(chartFrame Y g₀ ⬡d.y.val)) →
      FlagInterpolation.push (Y.frame d.y.val) (FlagInterpolation.std (r.tread j 1).e) =
        FlagInterpolation.push (asMat ℂ n.E n.E ✧(chartFrame Y g₀ ⬡d.y.val))
          (FlagInterpolation.std W₂.e) :=
    fun d u₁ u₂ => adapt d.y.val u₁ u₂
  have w := ‡CompatibleFrame.wide r
  refine ⟨(arcFlag_eq_of_spec S.K.subtype _ (w _) (r.tread j 1) W₂ V.ready h₂ _ _ _ hω₁ hω₂
    hG₁ hG₂ adapt').trans hF, ?_⟩
  -- Second conjunct. At the centre `y`, the chart's frame is the base change of `centreValue`.
  have hy : loc Y y = (S.K.subtype.comp σ) ∘ η := by
    funext k
    rw [r.here k, Function.comp_apply, RingHom.comp_apply, hb k]
    rfl
  have ev (R : MvPolynomial (Ax Y) K₀) :
      R.eval₂ (S.K.subtype.comp σ) (loc Y y) = S.K.subtype (σ (R.eval η)) := by
    rw [hy, ← RingHom.comp_apply]
    show _ = (S.K.subtype.comp σ) (MvPolynomial.eval₂ (RingHom.id K₀) η R)
    rw [MvPolynomial.eval₂_comp_left, RingHom.comp_id]
  have chart : asMat ℂ n.E n.E ✧(chartFrame Y g₀ ⬡y) =
      ((centreValue η Pg Qg).map σ).map S.K.subtype := by
    refine Matrix.ext fun a b => ?_
    obtain ⟨h1, h2⟩ := hc y a b
    rw [ev] at h1
    rw [ev, ev] at h2
    rw [Matrix.map_apply, Matrix.map_apply, centreValue, Matrix.of_apply, map_div₀, map_div₀,
      eq_div_iff h1, h2]
  have u₁ : IsUnit (Y.frame y) := by
    rw [← r.g_home]
    exact r.frameFamily.unit.map (RingHom.mapMatrix S.K.subtype)
  have u₂ : IsUnit (asMat ℂ n.E n.E ✧(chartFrame Y g₀ ⬡y)) := by
    rw [chart]
    exact (uc.map (RingHom.mapMatrix σ)).map (RingHom.mapMatrix S.K.subtype)
  -- `Adapts` at `y`, then the base change along the inclusion `S.K → ★ℂ` is injective.
  have key := adapt y u₁ u₂
  rw [chart, ← r.g_home] at key
  show framed r.g r.e = _
  rw [ModuleFlag.scale_frame]
  apply ModuleFlag.scale_injective S.K.subtype
  rw [ModuleFlag.scale_frame, ModuleFlag.scale_frame]
  exact key

end SectionConjecture.LogBound.SeedCategory.GenericArcs
