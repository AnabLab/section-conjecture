import SectionConjecture.LogBound.PlaneAnchor.FermatChart
import SectionConjecture.LogBound.PlaneAnchor.SweptStiff
import SectionConjecture.LogBound.PlaneAnchor.FermatSpanInputs

/-!
# The two rotation sweeps of the Fermat fibre

Prefix piece III (part of #2920). The fibre of the universal plane curve at the Fermat form
`X 2 ^ d + X 0 ^ d - X 1 ^ d` has the rotations `x ↦ ζ x` and `y ↦ ζ y`. Each comes from a loop
in the space of forms: on the loop `θ ↦ X 0 ^ d - X 1 ^ d + exp (-2πiθ) X 2 ^ d` (and the
same with `X 0` in place of `X 2`) the fibres move by the diagonal scaling of the coordinate
`X 2` by `exp (2πiθ/d)`. `plane_point_lift` makes this a sweep of the whole fibre, and
`Smoothing.swept_stiff` reads the transport along the loop through it.

* `diagAct u y`: the point with homogeneous coordinates `u * v` when `y` has coordinates `v`;
* `exists_axis`: one loop and its sweep, for the coordinate `i₀`;
* `exists_sweeps`: both rotations, in the form of the hypothesis `sweeps` of
  `FermatSpanInputs.fermat_fibre_span_of_sweeps`;
* `fermat_fibre_span_of_charts`: that theorem with the chart (`FermatChart.exists_chart`) and
  the sweeps supplied; the diagonal forms must lie in the coefficient open (`diag`, from
  `good_diagonal`), and the restriction to the chart (`hinj`) and the single twist (`twist`)
  remain as inputs for every chart.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.FermatSweeps

open AlgebraicGeometry MvPolynomial Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic PeriodBounds
open MarkedSystems IteratedPeriods
open OAI.AlgebraicGeometry.ZilberPink Jacobi Tangent
open OAI.NumberTheory.Transcendence.Betti
open PlaneEquation FermatTwist FermatGraph RotationLaws FermatFibreSpan
open scoped unitInterval

section Diagonal

open PSpace

/-- A chosen vector of homogeneous coordinates of a point of the plane. -/
def repVec (y : CP (Fin 3)) : Fin 3 → ℂ := (exists_rep y).choose

theorem rep_repVec (y : CP (Fin 3)) : Rep y (repVec y) := (exists_rep y).choose_spec

/-- Scale the homogeneous coordinates entrywise by `u`. -/
def diagAct (u : Fin 3 → ℂ) (y : CP (Fin 3)) : CP (Fin 3) := CP.proj (u * repVec y)

theorem mul_ne_zero_vec {u v : Fin 3 → ℂ} (hu : ∀ i, u i ≠ 0) (hv : v ≠ 0) : u * v ≠ 0 := by
  intro h
  apply hv
  funext i
  have e := congrFun h i
  simp only [Pi.mul_apply, Pi.zero_apply, mul_eq_zero] at e
  exact e.resolve_left (hu i)

/-- The scaled point has the scaled coordinates, whatever coordinates of `y` are used. -/
theorem rep_diagAct {u : Fin 3 → ℂ} (hu : ∀ i, u i ≠ 0) {y : CP (Fin 3)} {v : Fin 3 → ℂ}
    (h : Rep y v) : Rep (diagAct u y) (u * v) := by
  obtain ⟨a, ha⟩ := (rep_repVec y).exists_unit_smul h
  have e : u * v = a • (u * repVec y) := by
    rw [← ha]
    funext i
    simp only [Pi.mul_apply, Pi.smul_apply, Units.smul_def, smul_eq_mul]
    ring
  rw [e]
  exact (CP.rep_proj (mul_ne_zero_vec hu (CP.rep_ne_zero (rep_repVec y)))).unit_smul a

/-- A map into the plane is continuous where it has continuous homogeneous coordinates. -/
theorem continuousAt_of_rep {T : Type*} [TopologicalSpace T] {p : T → CP (Fin 3)}
    {v : T → Fin 3 → ℂ} {t : T} (hv : ContinuousAt v t)
    (h : ∀ᶠ s in 𝓝 t, Rep (p s) (v s)) : ContinuousAt p t :=
  ((CP.regAt_proj (k := .smooth) (CP.rep_ne_zero h.self_of_nhds)).continuousAt.comp hv).congr
    (h.mono fun _ hs => CP.proj_of_rep hs)

/-- The diagonal action is jointly continuous in the scaling and the point. -/
theorem continuous_diagAct {T : Type*} [TopologicalSpace T] {u : T → Fin 3 → ℂ}
    (hu : Continuous u) (hu0 : ∀ t i, u t i ≠ 0) {y : T → CP (Fin 3)} (hy : Continuous y) :
    Continuous fun t => diagAct (u t) (y t) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  obtain ⟨i, hi⟩ := exists_inChart (y t)
  refine continuousAt_of_rep (v := fun s => u s * normVec i (y s))
    (hu.continuousAt.mul
      ((CP.regAt_normVec (k := .smooth) hi).continuousAt.comp hy.continuousAt)) ?_
  exact (hy.continuousAt.tendsto.eventually (CP.eventually_inChart hi)).mono
    fun s hs => rep_diagAct (hu0 s) hs.rep

end Diagonal

section Axis

variable {d : ℕ}

/-- The coefficients `![1, -1, 1]` of the Fermat form `X 2 ^ d + X 0 ^ d - X 1 ^ d`. -/
def fermatC : Fin 3 → ℂ := ![1, -1, 1]

theorem fermatC_ne_zero (i : Fin 3) : fermatC i ≠ 0 := by
  fin_cases i <;> simp [fermatC]

theorem sum_fermatC :
    (∑ i, C (fermatC i) * X i ^ d : MvPolynomial (Fin 3) ℂ) = X 2 ^ d + X 0 ^ d - X 1 ^ d := by
  simp only [Fin.sum_univ_three, fermatC]
  simp
  ring

/-- Scale the coordinate `i₀` by `exp (2πiθ/d)`. -/
def scale (d : ℕ) (i₀ : Fin 3) (θ : ℝ) : Fin 3 → ℂ :=
  fun i => if i = i₀ then Complex.exp (2 * Real.pi * Complex.I * θ / d) else 1

/-- The diagonal coefficients whose fibre is the scaled Fermat fibre: `exp (-2πiθ)` at `i₀`. -/
def coeffs (i₀ : Fin 3) (θ : ℝ) : Fin 3 → ℂ :=
  fun i => if i = i₀ then fermatC i * Complex.exp (-(2 * Real.pi * Complex.I * θ)) else fermatC i

theorem scale_ne_zero (i₀ : Fin 3) (θ : ℝ) (i : Fin 3) : scale d i₀ θ i ≠ 0 := by
  by_cases h : i = i₀ <;> simp [scale, h, Complex.exp_ne_zero]

theorem coeffs_ne_zero (i₀ : Fin 3) (θ : ℝ) (i : Fin 3) : coeffs i₀ θ i ≠ 0 := by
  by_cases h : i = i₀ <;> simp [coeffs, h, Complex.exp_ne_zero, fermatC_ne_zero]

theorem coeffs_mul_scale [NeZero d] (i₀ : Fin 3) (θ : ℝ) (i : Fin 3) :
    coeffs i₀ θ i * scale d i₀ θ i ^ d = fermatC i := by
  by_cases h : i = i₀
  · have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
    simp only [coeffs, scale, h, ite_true]
    rw [← Complex.exp_nat_mul, show (d : ℂ) * (2 * Real.pi * Complex.I * θ / d) =
      2 * Real.pi * Complex.I * θ by field_simp, mul_assoc, ← Complex.exp_add, neg_add_cancel,
      Complex.exp_zero, mul_one]
  · simp [coeffs, scale, h]

theorem coeffs_zero (i₀ : Fin 3) : coeffs i₀ 0 = fermatC := by
  funext i
  simp [coeffs]

theorem coeffs_one (i₀ : Fin 3) : coeffs i₀ 1 = fermatC := by
  funext i
  simp [coeffs, Complex.exp_neg, Complex.exp_two_pi_mul_I]

theorem scale_zero (i₀ : Fin 3) : scale d i₀ 0 = 1 := by
  funext i
  simp [scale]

theorem scale_one_self (i₀ : Fin 3) : scale d i₀ 1 i₀ = ζ d := by
  simp [scale, ζ]

theorem scale_one_pow [NeZero d] (i₀ : Fin 3) : scale d i₀ 1 ^ d = 1 := by
  funext i
  rw [Pi.pow_apply, Pi.one_apply]
  by_cases h : i = i₀
  · subst h
    rw [scale_one_self]
    simpa using ζ_pow_pow d 1
  · simp [scale, h]

theorem continuous_scale (i₀ : Fin 3) : Continuous (scale d i₀) := by
  refine continuous_pi fun i => ?_
  by_cases h : i = i₀ <;> simp only [scale, h, ite_true, ite_false]
  · fun_prop
  · exact continuous_const

theorem continuous_coeffs (i₀ : Fin 3) : Continuous (coeffs i₀) := by
  refine continuous_pi fun i => ?_
  by_cases h : i = i₀ <;> simp only [coeffs, h, ite_true, ite_false]
  · fun_prop
  · exact continuous_const

/-- The coefficient vector of the diagonal form `∑ a i X i ^ d`. -/
def diagCoeff (d : ℕ) (a : Fin 3 → ℂ) : Terms d → ℂ :=
  fun m => (∑ i, C (a i) * X i ^ d : MvPolynomial (Fin 3) ℂ).coeff m.val

theorem form_diagCoeff (a : Fin 3 → ℂ) :
    form (diagCoeff d a) = ∑ i, C (a i) * X i ^ d :=
  form_coeff (IsHomogeneous.sum _ _ _ fun i _ => (isHomogeneous_X_pow i d).C_mul (a i))

theorem coeff_form {R : Type} [CommRing R] (a : Terms d → R) (m : Terms d) : (form a).coeff m.val = a m := by
  classical
  simp only [form, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Subtype.val_inj]
  simp

theorem continuous_diagCoeff {T : Type*} [TopologicalSpace T] {a : T → Fin 3 → ℂ}
    (ha : Continuous a) : Continuous fun t => diagCoeff d (a t) := by
  refine continuous_pi fun m => ?_
  simp only [diagCoeff, MvPolynomial.coeff_sum, coeff_C_mul]
  exact continuous_finsetSum _ fun i _ => ((continuous_apply i).comp ha).mul continuous_const

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] (A : Plain E (Terms d))

/-- The fibre of the universal plane curve at a point of the coefficient space. -/
abbrev Fib (s : A.H.Pt) := (universal A).pt (A.H.seat s)

/-- A diagonal point with the Fermat coefficients is the Fermat point `s₀`. -/
theorem point_eq {s₀ : A.H.Pt} (heq : form (A.coord s₀) = X 2 ^ d + X 0 ^ d - X 1 ^ d)
    {a : Fin 3 → ℂ} (ha : a = fermatC) (h : diagCoeff d a ∈ A.good) :
    A.point (diagCoeff d a) h = s₀ := by
  subst ha
  apply A.injective_coord
  rw [A.coord_point]
  funext m
  change (∑ i, C (fermatC i) * X i ^ d : MvPolynomial (Fin 3) ℂ).coeff m.val = A.coord s₀ m
  rw [sum_fermatC, ← heq, coeff_form]

variable (diag : ∀ a : Fin 3 → ℂ, (∀ i, a i ≠ 0) → diagCoeff d a ∈ A.good)

/-- The loop of diagonal forms with coefficients `coeffs i₀ θ`, at the Fermat point. -/
def axisLoop (i₀ : Fin 3) {s₀ : A.H.Pt}
    (heq : form (A.coord s₀) = X 2 ^ d + X 0 ^ d - X 1 ^ d) : Path s₀ s₀ where
  toFun θ := A.point (diagCoeff d (coeffs i₀ θ)) (diag _ (coeffs_ne_zero i₀ θ))
  continuous_toFun := A.continuous_of_coord (by
    simp only [A.coord_point]
    exact continuous_diagCoeff ((continuous_coeffs i₀).comp continuous_subtype_val))
  source' := point_eq A heq (coeffs_zero i₀) _
  target' := point_eq A heq (coeffs_one i₀) _

theorem coord_axisLoop (i₀ : Fin 3) {s₀ : A.H.Pt}
    (heq : form (A.coord s₀) = X 2 ^ d + X 0 ^ d - X 1 ^ d) (θ : I) :
    A.coord (axisLoop A diag i₀ heq θ) = diagCoeff d (coeffs i₀ θ) :=
  A.coord_point _ (diag _ (coeffs_ne_zero i₀ θ))

/-- The scaled Fermat fibre lies in the fibre at the form with coefficients `coeffs i₀ θ`. -/
theorem mem_image_axis [NeZero d] (i₀ : Fin 3) (θ : ℝ) {s₀ : A.H.Pt}
    (heq : form (A.coord s₀) = X 2 ^ d + X 0 ^ d - X 1 ^ d) (s : A.H.Pt)
    (hs : A.coord s = diagCoeff d (coeffs i₀ θ)) (a : Fib A s₀) :
    diagAct (scale d i₀ θ) ((model A.X).j.pt a.val) ∈ (model A.X).image (A.H.seat s) := by
  set v := repVec ((model A.X).j.pt a.val)
  have h0 : eval v (form (A.coord s₀)) = 0 :=
    (mem_fibre A s₀ (rep_repVec _)).mp ((model A.X).mem_image_iff.mpr ⟨a.val, a.property, rfl⟩)
  rw [heq] at h0
  rw [mem_fibre A s (rep_diagAct (scale_ne_zero i₀ θ) (rep_repVec _)), hs, form_diagCoeff]
  have e : ∀ i, coeffs i₀ θ i * (scale d i₀ θ i * v i) ^ d = fermatC i * v i ^ d := fun i => by
    rw [mul_pow, ← mul_assoc, coeffs_mul_scale]
  have e2 : eval (scale d i₀ θ * v) (∑ i, C (coeffs i₀ θ i) * X i ^ d) =
      ∑ i, fermatC i * v i ^ d := by
    simp only [map_sum, map_mul, eval_C, map_pow, eval_X, Pi.mul_apply]
    exact Finset.sum_congr rfl fun i _ => e i
  rw [e2]
  simp only [map_sub, map_add, map_pow, eval_X] at h0
  simp [Fin.sum_univ_three, fermatC]
  linear_combination h0

variable (h : Etale.BettiStiff (Cell.single (universal A)))

include diag in
/-- **One rotation sweep.** The transport along the loop `axisLoop i₀` moves loops of the
Fermat fibre by a map `ρ` which scales the coordinate `i₀` by `ζ`. -/
theorem exists_axis [NeZero d] (i₀ : Fin 3) {s₀ : A.H.Pt}
    (heq : form (A.coord s₀) = X 2 ^ d + X 0 ^ d - X 1 ^ d) :
    ∃ (r : Path s₀ s₀) (ρ : C(Fib A s₀, Fib A s₀)),
      RotLaw (Cell.singleB _ ℚ 1 (universal A)) (trAt h 1 r) ρ ∧
      ∀ (a : Fib A s₀) (v : Fin 3 → ℂ), PSpace.Rep ((model A.X).j.pt a.val) v →
        PSpace.Rep ((model A.X).j.pt (ρ a).val) (scale d i₀ 1 * v) := by
  let r := axisLoop A diag i₀ heq
  let b : C(I × Fib A s₀, (Sp A.H.A).pt ℂ) :=
    ⟨fun ta => A.H.seat (r ta.1), (map_continuous A.H.seat).comp
      ((map_continuous r).comp continuous_fst)⟩
  let p : C(I × Fib A s₀, CP (Fin 3)) :=
    ⟨fun ta => diagAct (scale d i₀ ta.1) ((model A.X).j.pt ta.2.val),
      continuous_diagAct ((continuous_scale i₀).comp (continuous_subtype_val.comp continuous_fst))
        (fun _ => scale_ne_zero i₀ _)
        ((Scheme.Hom.continuous_pt _).comp (continuous_subtype_val.comp continuous_snd))⟩
  obtain ⟨g, hb, hj, huniq⟩ := plane_point_lift (model A.X) b p fun ta =>
    mem_image_axis A i₀ ta.1 heq _ (coord_axisLoop A diag i₀ heq ta.1) ta.2
  let ρ : C(Fib A s₀, Fib A s₀) :=
    ⟨fun a => ⟨g (1, a), (hb (1, a)).trans (congrArg A.H.seat r.target)⟩,
      ((map_continuous g).comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  have hρ : ∀ (a : Fib A s₀) (v : Fin 3 → ℂ), PSpace.Rep ((model A.X).j.pt a.val) v →
      PSpace.Rep ((model A.X).j.pt (ρ a).val) (scale d i₀ 1 * v) := fun a v hv => by
    change PSpace.Rep ((model A.X).j.pt (g (1, a))) _
    rw [hj (1, a)]
    exact rep_diagAct (scale_ne_zero i₀ 1) hv
  have start : ∀ a : Fib A s₀, g (0, a) = a.val := fun a => by
    refine huniq (0, a) a.val (a.property.trans (congrArg A.H.seat r.source).symm) ?_
    change _ = diagAct (scale d i₀ 0) _
    refine (rep_repVec _).unique ?_
    simpa [scale_zero] using rep_diagAct (scale_ne_zero (d := d) i₀ 0) (rep_repVec ((model A.X).j.pt a.val))
  refine ⟨r, ρ, fun w x q => ?_, hρ⟩
  exact Smoothing.swept_stiff (universal A) h (r.map (map_continuous A.H.seat)) w q
    (q.map (map_continuous ρ))
    ⟨fun ts => g (ts.1, q ts.2), (map_continuous g).comp
      (continuous_fst.prodMk ((map_continuous q).comp continuous_snd))⟩
    (fun t a => hb (t, q a)) (fun a => start (q a)) (fun _ => rfl)
    (fun t => by simp only [ContinuousMap.coe_mk, Path.source, Path.target])

include diag in
/-- **Both rotation sweeps**, in the form of the hypothesis `sweeps` of
`FermatSpanInputs.fermat_fibre_span_of_sweeps`. -/
theorem exists_sweeps [NeZero d] {s₀ : A.H.Pt} (heq : form (A.coord s₀) = X 2 ^ d + X 0 ^ d - X 1 ^ d)
    (j : C(Curve d, Fib A s₀))
    (hj : ∀ q, PSpace.Rep ((model A.X).j.pt (j q).val) (chartVec q.val)) :
    ∃ (rx ry : Path s₀ s₀) (ρx ρy : C(Fib A s₀, Fib A s₀)),
      RotLaw (Cell.singleB _ ℚ 1 (universal A)) (trAt h 1 rx) ρx ∧
      RotLaw (Cell.singleB _ ℚ 1 (universal A)) (trAt h 1 ry) ρy ∧
      (∀ a, (⇑ρx)^[d] a = a) ∧ (∀ a, (⇑ρy)^[d] a = a) ∧ (∀ a, ρx (ρy a) = ρy (ρx a)) ∧
      (∀ q, ρx (j q) = j (rot d 1 0 q)) ∧ (∀ q, ρy (j q) = j (rot d 0 1 q)) := by
  obtain ⟨rx, ρx, hx, hρx⟩ := exists_axis A diag h 2 heq
  obtain ⟨ry, ρy, hy, hρy⟩ := exists_axis A diag h 0 heq
  have ext : ∀ {a b : Fib A s₀} {v : Fin 3 → ℂ}, PSpace.Rep ((model A.X).j.pt a.val) v →
      PSpace.Rep ((model A.X).j.pt b.val) v → a = b := fun {a b _} ha hb =>
    Subtype.ext ((model A.X).pt_ext (a.property.trans b.property.symm) (ha.unique hb))
  have iter : ∀ (ρ : C(Fib A s₀, Fib A s₀)) (u : Fin 3 → ℂ),
      (∀ (a : Fib A s₀) (v : Fin 3 → ℂ), PSpace.Rep ((model A.X).j.pt a.val) v →
        PSpace.Rep ((model A.X).j.pt (ρ a).val) (u * v)) →
      ∀ (k : ℕ) (a : Fib A s₀) (v : Fin 3 → ℂ), PSpace.Rep ((model A.X).j.pt a.val) v →
        PSpace.Rep ((model A.X).j.pt ((⇑ρ)^[k] a).val) (u ^ k * v) := by
    intro ρ u hρ k
    induction k with
    | zero => intro a v hv; simpa using hv
    | succ k ih =>
      intro a v hv
      rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
      exact hρ _ _ (ih a v hv)
  have chart_x : ∀ q : Curve d, scale d 2 1 * chartVec q.val = chartVec (rot d 1 0 q).val :=
    fun q => by
      funext i
      fin_cases i <;> simp [scale, chartVec, FermatRotations.rot_apply, ζ]
  have chart_y : ∀ q : Curve d, scale d 0 1 * chartVec q.val = chartVec (rot d 0 1 q).val :=
    fun q => by
      funext i
      fin_cases i <;> simp [scale, chartVec, FermatRotations.rot_apply, ζ]
  refine ⟨rx, ry, ρx, ρy, hx, hy, fun a => ?_, fun a => ?_, fun a => ?_, fun q => ?_,
    fun q => ?_⟩
  · exact ext (by simpa [scale_one_pow] using iter ρx _ hρx d a _ (rep_repVec _)) (rep_repVec _)
  · exact ext (by simpa [scale_one_pow] using iter ρy _ hρy d a _ (rep_repVec _)) (rep_repVec _)
  · refine ext (hρx _ _ (hρy _ _ (rep_repVec _))) ?_
    rw [mul_left_comm]
    exact hρy _ _ (hρx _ _ (rep_repVec _))
  · exact ext (hρx _ _ (hj q)) (by rw [chart_x]; exact hj _)
  · exact ext (hρy _ _ (hj q)) (by rw [chart_y]; exact hj _)

end Axis

section Assembly

open GeometricFamilies Coefficients FlagGeneration.CurveDetection CurveAnchor LegendreFamily

variable [Current] {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {ι : Type} {d : ℕ} [NeZero d] {S : AffineChart E} {z : ι → S.A}
    {F : MvPolynomial (Option (Terms d)) S.A} {n : Type} [Fintype n] [DecidableEq n]
    {P : PlaneChart S z F} {Y : Panel 2 S.H n}

attribute [local instance] VerticalLoops.varPt

/-- **The span on one vertical fibre**, with the chart and the two rotation sweeps supplied.
The remaining geometric inputs are stated for every chart `j` with the coordinates
`chartVec`: the restriction to the chart (`hinj`) and the single twist (`twist`). -/
theorem fermat_fibre_span_of_charts [BettiMarkingLaws] [MetricVelocity.Rules]
    {B : PlaneSection P Y} {A : Plain E (Terms d)} (M : PlaneSmoothing B A)
    (s : P.star.U.H.Mark)
    (vert : ∃ (U : Set (A.H.Pt × (line E).H.Pt)) (_ : AG.ZO U)
      (e : {x // P.base.pt x = P.base.pt (P.star.U.H.loc s)} ≃ₜ U),
      ∀ x, (e x).val = (M.c.pt x.val, B.g.pt x.val))
    (L : Coeff P.star.U.H (Fin 2))
    (leg : MonodromySpan B.g.pt L.dual.toArithmeticSystem s)
    (diag : ∀ a : Fin 3 → ℂ, (∀ i, a i ≠ 0) → diagCoeff d a ∈ A.good)
    (hinj : ∀ j : C(Curve d, Fib A M.fermat),
      (∀ q, PSpace.Rep ((model A.X).j.pt (j q).val) (chartVec q.val)) →
      ∀ c : cohom ℚ (Fib A M.fermat) 1,
        (∀ (q₀ : Curve d) (q : Path q₀ q₀), loopValue (q.map j.continuous) c = 0) → c = 0)
    (twist : ∀ j : C(Curve d, Fib A M.fermat),
      (∀ q, PSpace.Rep ((model A.X).j.pt (j q).val) (chartVec q.val)) →
      ∃ γ : Path M.fermat M.fermat, ∀ w,
        M.stiff.tr ℚ 1 ((Path.Homotopic.Quotient.mk γ).map A.H.seat) w = w ↔
          loopValue ((square d 0 0).map j.continuous)
            (Cell.singleB _ ℚ 1 (universal A) w) = 0) :
    ∃ t, FibreSpan P.base (B.X.tensor L.dual).toArithmeticSystem t := by
  obtain ⟨j, hj⟩ := FermatChart.exists_chart M
  exact FermatSpanInputs.fermat_fibre_span_of_sweeps M s vert L leg j
    (exists_sweeps A diag M.stiff M.equation j hj) (hinj j hj) (twist j hj)

end Assembly

end SectionConjecture.LogBound.PlaneAnchor.FermatSweeps
