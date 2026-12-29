import SectionConjecture.LogBound.CurveAnchor.Residue
import SectionConjecture.LogBound.PlaneAnchor.LegendreColumn
/-!
# The bounded Legendre period at the split cusp

Choose a nonzero residue row in the original marking. The ratio of
the corresponding unbounded period to it tends to the cusp. Recover
the scale in the ground field using the fourth Eisenstein series.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.LegendreScale

open Matrix Filter Topology
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily
open SectionConjecture.LogBound.CurveAnchor.Legendre
open MixedTate.Elliptic

local notation "φ" => algebraMap ℚ ℂ

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {X : Panel 2 (line E).H Ix}

/-- The period lattice has a basis consisting of a rational multiple of
the bounded period and that multiple times a rational affine function of
the ratio. Only its fourth power is used. -/
def AdaptedLattice (t b r : ℂ) : Prop :=
  ∃ a d e : ℚ, a ≠ 0 ∧ 0 < d ∧ ∃ τ : UpperHalfPlane,
    (τ : ℂ) = d * r + e ∧
    IteratedPeriods.Legendre.g₂ t * ((a : ℂ) * b)^4 = (stdPair τ).g₂


open IteratedPeriods in
/-- The first column in the given Betti marking consists of rational
combinations of an actual period basis. -/
private theorem table_rows {t : ℂ} (U : GL Ix ℂ)
    (table : Legendre.IsComparisonMatrix t (U⁻¹).val) :
    ∃ L : _root_.PeriodPair, L.g₂ = Legendre.g₂ t ∧
      ∀ l : Ix → ℚ, ∃ a b : ℚ, ((φ ∘ l) ᵥ* U.val) 0 = a * L.ω₁ + b * L.ω₂ := by
  let : JTheory := JTheory.assemblyStep
  obtain ⟨T, sol⟩ := Legendre.localSolutions_of_period_branches
    ellipticPeriodBranchTheory t table.choose
  have p := Legendre.periodRecovery.markings.pointwise
  obtain ⟨m, hm⟩ := p.transitive (p.table table.choose sol.self_of_nhds.1) table
  have unit : IsUnit (T t).det := by
    apply isUnit_iff_ne_zero.mpr
    intro hz
    apply (U⁻¹).det_ne_zero
    rw [hm, det_mul, det_transpose, det_nonsing_inv, hz, Ring.inverse_zero, zero_mul]
  let M := GeneralLinearGroup.map φ m
  have product : U.val = (M⁻¹).val * (T t)ᵀ := by
    have eq := congrArg (fun A : Sq => A⁻¹) hm
    rw [← Matrix.coe_units_inv, inv_inv, Matrix.mul_inv_rev, ← transpose_nonsing_inv,
      nonsing_inv_nonsing_inv _ unit] at eq
    rw [Matrix.coe_units_inv]
    exact eq
  obtain ⟨L, q, h, -, -, ht⟩ := sol.self_of_nhds.1
  refine ⟨L, h, fun l => ?_⟩
  let v := l ᵥ* (m⁻¹).val
  have e : (φ ∘ l) ᵥ* (M⁻¹).val = φ ∘ v := by
    unfold M
    rw [← map_inv]
    exact (funext ((φ).map_vecMul (m⁻¹).val l)).symm
  refine ⟨v 0, v 1, ?_⟩
  rw [product, ← vecMul_vecMul, e, ht, vecMul_apply, dotProduct, Fin.sum_univ_two]
  rfl

/-- Use the reduced slope so that the first lattice vector is primitive. -/
private theorem primitive_row (x y : ℚ) (ne : x ≠ 0 ∨ y ≠ 0) :
    ∃ a : ℚ, a ≠ 0 ∧ ∃ m n : ℤ, IsCoprime m n ∧ a * x = m ∧ a * y = n := by
  by_cases hy : y = 0
  · have hx := ne.resolve_right (not_not.mpr hy)
    refine ⟨x⁻¹, inv_ne_zero hx, 1, 0, ⟨1, 0, by simp⟩, ?_, ?_⟩ <;> simp [hy, hx]
  let r := x / y
  have hd : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_ne_zero
  refine ⟨r.den / y, div_ne_zero hd hy, r.num, r.den, r.isCoprime_num_den, ?_, ?_⟩
  · rw [div_mul_eq_mul_div, mul_comm, ← div_mul_eq_mul_div]
    exact (eq_div_iff hd).mp r.num_div_den.symm
  · rw [div_mul_cancel₀ _ hy, Int.cast_natCast]

/-- Bézout complements the primitive row to a basis. Either sign of
the complementary vector gives the same lattice. -/
private theorem lattice_basis (L : _root_.PeriodPair) (m n s t : ℤ)
    (bez : s * m + t * n = 1) (z : ℂ) :
    z ∈ L.lattice ↔ ∃ i j : ℤ, (i : ℂ) * (-t * L.ω₁ + s * L.ω₂) +
      (j : ℂ) * (m * L.ω₁ + n * L.ω₂) = z := by
  rw [PeriodPair.mem_lattice]
  constructor
  · rintro ⟨x, y, rfl⟩
    refine ⟨m * y - n * x, s * x + t * y, ?_⟩
    have h : (s : ℂ) * m + t * n = 1 := by exact_mod_cast bez
    push_cast
    linear_combination ((x : ℂ) * L.ω₁ + y * L.ω₂) * h
  · rintro ⟨x, y, rfl⟩
    refine ⟨y * m - x * t, x * s + y * n, ?_⟩
    push_cast
    ring

/-- The standard pair is ordered as the period ratio followed by one.
Changing the sign of the complementary period preserves the lattice. -/
private theorem scale_pair (L : _root_.PeriodPair) (A V : ℂ) (hA : A ≠ 0)
    (basis : ∀ z, z ∈ L.lattice ↔ ∃ i j : ℤ, i * V + j * A = z)
    (τ : UpperHalfPlane) (hv : A * (τ : ℂ) = V ∨ A * (τ : ℂ) = -V) :
    LatticeScale (stdPair τ) L A := by
  refine ⟨hA, fun z => ?_⟩
  rw [basis, mem_lat]
  constructor
  · rintro ⟨i, j, h⟩
    rcases hv with hv|hv
    · refine ⟨i, j, mul_left_cancel₀ hA ?_⟩
      rw [← h, ← hv]
      ring
    · refine ⟨-i, j, mul_left_cancel₀ hA ?_⟩
      rw [← h, ← neg_eq_iff_eq_neg.mpr hv, Int.cast_neg]
      ring
  · rintro ⟨i, j, rfl⟩
    rcases hv with hv|hv
    · refine ⟨i, j, ?_⟩
      rw [← hv]
      ring
    · refine ⟨-i, j, ?_⟩
      rw [← neg_eq_iff_eq_neg.mpr hv, Int.cast_neg]
      ring

/-- Send the ratio to the upper half-plane using the sign of the
rational coefficient. -/
private theorem orient_ratio {A V r : ℂ} (hA : A ≠ 0) (hr : 0 < r.im)
    (x y : ℚ) (eq : A * r = x * A + y * V) :
    ∃ d e : ℚ, 0 < d ∧ ∃ τ : UpperHalfPlane,
      (τ : ℂ) = d * r + e ∧ (A * (τ : ℂ) = V ∨ A * (τ : ℂ) = -V) := by
  have ne : y ≠ 0 := by
    intro h
    rw [h, Rat.cast_zero, zero_mul, add_zero, mul_comm (x : ℂ)] at eq
    have f := mul_left_cancel₀ hA eq
    simp [f] at hr
  have pos (d e : ℚ) (hd : 0 < d) : 0 < ((d : ℂ) * r + e).im := by
    simp only [Complex.add_im, Complex.mul_im, Complex.ratCast_im, Complex.ratCast_re,
      zero_mul, add_zero]
    exact mul_pos (by exact_mod_cast hd) hr
  let d := y⁻¹
  let e := -(x / y)
  have mul : A * ((d : ℂ) * r + e) = V := by
    have hy : (y : ℂ) ≠ 0 := by exact_mod_cast ne
    unfold d e
    push_cast
    field_simp
    linear_combination eq
  rcases lt_or_gt_of_ne (inv_ne_zero ne) with hn|hp
  · refine ⟨-d, -e, neg_pos.mpr hn,
      ⟨_, pos (-d) (-e) (neg_pos.mpr hn)⟩, rfl, Or.inr ?_⟩
    change A * (((-d : ℚ) : ℂ) * r + ((-e : ℚ) : ℂ)) = -V
    rw [← mul, Rat.cast_neg, Rat.cast_neg]
    ring
  · exact ⟨d, e, hp, ⟨_, pos d e hp⟩, rfl, Or.inl mul⟩

/-- Apply the unimodular change of basis to both rational rows. -/
private theorem adapt_rows {b p t : ℂ} (L : _root_.PeriodPair)
    (hL : L.g₂ = IteratedPeriods.Legendre.g₂ t)
    (h : ∃ u v : ℚ, b = u * L.ω₁ + v * L.ω₂)
    (k : ∃ u v : ℚ, p = u * L.ω₁ + v * L.ω₂)
    (hb : b ≠ 0) (hr : 0 < (p / b).im) : AdaptedLattice t b (p / b) := by
  obtain ⟨u,v,h⟩ := h
  obtain ⟨x,y,k⟩ := k
  have ne : u ≠ 0 ∨ v ≠ 0 := by
    by_contra! hh
    simp [hh.1, hh.2, hb] at h
  obtain ⟨a,ha,m,n,⟨s,w,bez⟩,hu,hv⟩ := primitive_row u v ne
  let A := (a : ℂ) * b
  let V := -(w : ℂ) * L.ω₁ + s * L.ω₂
  have hA : A ≠ 0 := mul_ne_zero (by exact_mod_cast ha) hb
  have eq : A = m * L.ω₁ + n * L.ω₂ := by
    have hm : (a : ℂ) * u = m := by exact_mod_cast hu
    have hn : (a : ℂ) * v = n := by exact_mod_cast hv
    unfold A
    rw [h, mul_add, ← mul_assoc, hm, ← mul_assoc, hn]
  have basis : ∀ z, z ∈ L.lattice ↔ ∃ i j : ℤ, i * V + j * A = z := by
    intro z
    rw [eq]
    exact lattice_basis L m n s w bez z
  have ratio : A * (p / b) =
      ((a * (s * x + w * y) : ℚ) : ℂ) * A + ((a * (m * y - n * x) : ℚ) : ℂ) * V := by
    rw [show A * (p / b) = (a : ℂ) * p by unfold A; field_simp, eq, k]
    have e : (s : ℂ) * m + w * n = 1 := by exact_mod_cast bez
    unfold V
    push_cast
    linear_combination -((a : ℂ) * (x * L.ω₁ + y * L.ω₂)) * e
  obtain ⟨d, f, hd, τ, ht, hτ⟩ := orient_ratio hA hr _ _ ratio
  refine ⟨a, d, f, ha, hd, τ, ht, ?_⟩
  rw [← hL]
  exact (eq_div_iff (pow_ne_zero 4 hA)).mp (scale_pair L A V hA basis τ hτ).g₂

/-- Recover the lattice at an individual smooth parameter.
Use the comparison torsor
`Legendre.periodRecovery.markings.pointwise` and a local period table
(`localSolutions_of_period_branches`) to write the first column as a
rational change of two actual periods. Clear the coefficients of the
bounded row, divide by their gcd and complete the primitive vector by
Bézout. Choose the sign of the complement to give positive imaginary
part. In this basis the ratio is a rational affine function of the old
one. Apply `LatticeScale.g₂` to the equality of lattices. -/
theorem adapted_lattice {t : ℂ} (U : GL Ix ℂ)
    (table : IteratedPeriods.Legendre.IsComparisonMatrix t (U⁻¹).val)
    (l : Ix → ℚ) (i : Ix) (hb : ((φ ∘ l) ᵥ* U.val) 0 ≠ 0)
    (hr : 0 < (U.val i 0 / ((φ ∘ l) ᵥ* U.val) 0).im) :
    AdaptedLattice t (((φ ∘ l) ᵥ* U.val) 0) (U.val i 0 / ((φ ∘ l) ᵥ* U.val) 0) := by
  obtain ⟨L, hL, rows⟩ := table_rows U table
  refine adapt_rows L hL (rows l) ?_ hb hr
  have h := rows (Pi.single i 1)
  rw [show φ ∘ (Pi.single i (1 : ℚ)) = Pi.single i (1 : ℂ) by
    ext k; by_cases hk : k = i <;> simp [hk], single_one_vecMul] at h
  exact h

/-- Recover the Tate scale in the given ground field. On a high open
half-plane the imaginary part of the ratio is positive. For each
rational triple the equation in `AdaptedLattice` is analytic there by
`std_g₂`. Countability and the identity principle give one triple
working throughout the half-plane. Take the limit at infinity using
the limit 1 of E₄ and g₂(0) = 4/3. Thus (2aB / tatePeriod)⁴ = 1.
All four roots lie in E by the hypothesis on i. This calibrates the
auxiliary cubic for trperiod, Lemma `lem:gen`. -/
theorem lattice_limit (hi : Complex.I ∈ E) (b r : ℂ → ℂ) {B : ℂ} (ne : B ≠ 0)
    (lim : Tendsto b high (𝓝 B)) (top : Tendsto (fun z => (r z).im) high atTop)
    (hol : ∀ᶠ z in high, AnalyticAt ℂ b z ∧ AnalyticAt ℂ r z)
    (lattice : ∀ᶠ z in high, AdaptedLattice (Puiseux.q z ^ 2) (b z) (r z)) :
    ∃ c : E, c ≠ 0 ∧ B = tatePeriod * algebraMap E ℂ c := by
  sorry

private theorem top_inverse (m : ℂ → GL Ix ℂ) (z : ℂ)
    (ha : ∀ i j, AnalyticAt ℂ (fun x => ((m x)⁻¹).val i j) z) (i : Ix) :
    AnalyticAt ℂ (fun x => (m x).val i 0) z := by
  let u x := ((m x)⁻¹).val
  have d : AnalyticAt ℂ (fun x => (u x).det) z := by
    simp only [det_fin_two]
    exact ((ha 0 0).mul (ha 1 1)).sub ((ha 0 1).mul (ha 1 0))
  have a : AnalyticAt ℂ (fun x => (u x).adjugate i 0) z := by
    simp only [adjugate_fin_two]
    fin_cases i
    · exact ha 1 1
    · exact (ha 1 0).neg
  refine ((d.inv ((m z)⁻¹).det_ne_zero).mul a).congr (Eventually.of_forall fun x => ?_)
  change ((u x).det)⁻¹ * (u x).adjugate i 0 = (m x).val i 0
  rw [← Ring.inverse_eq_inv', ← smul_eq_mul, ← Matrix.smul_apply, ← Matrix.inv_def]
  unfold u
  rw [← Matrix.coe_units_inv, inv_inv]

private theorem branch_analytic (h : BettiBranches X) (F : Frame X) :
    ∀ᶠ z in high, ∀ i, AnalyticAt ℂ (fun x => (X.P (F.A.mark x)).val i 0) z := by
  filter_upwards [F.A.cont, high_nhds F.coord_eq] with z hc he
  obtain ⟨B, hz, hu⟩ := h (F.A.mark z)
  apply top_inverse (fun x => X.P (F.A.mark x)) z
  intro i j
  rw [he.self_of_nhds] at hz
  have av : AnalyticAt ℂ (fun x => Puiseux.q x ^ 2) z := by
    unfold Puiseux.q
    fun_prop
  have hb := IteratedPeriods.Legendre.periodRecovery.markings.analytic B i j _ hz
  refine (hb.comp (f := fun x => Puiseux.q x ^ 2) (x := z) av).congr ?_
  filter_upwards [hc.eventually hu, he] with x hx he'
  rw [he'] at hx
  exact (congrArg (fun M => M i j) hx).symm

/-- One of the rational residue rows has a nonzero limiting first period.
Use the first column of the residue rather than a rank calculation. -/
private theorem pick_row (F : Frame X) : ∃ i, (F.A.N * F.A.C.val) i 0 ≠ 0 := by
  by_contra! h
  rw [sector_residue F] at h
  have w : (-num 0).col 0 = 0 := by
    apply Matrix.mulVec_injective_of_isUnit F.A.C.isUnit
    rw [mulVec_zero]
    funext i
    exact (mul_eq_zero.mp (show tatePeriod * (F.A.C.val * (-num 0)) i 0 = 0
      from h i)).resolve_left tatePeriod_ne_zero
  have h1 := congrFun w 1
  norm_num [Matrix.col, num] at h1

private theorem row_limits (F : Frame X) (i : Ix)
    (hi : (F.A.N * F.A.C.val) i 0 ≠ 0) :
    let b z := (F.A.N * (X.P (F.A.mark z)).val) i 0
    let p z := (X.P (F.A.mark z)).val i 0
    Tendsto b high (𝓝 ((F.A.N * F.A.C.val) i 0)) ∧
    Tendsto (fun z => (p z / b z).im) high atTop := by
  intro b p
  have coord (s t : Ix) : Tendsto (fun z => F.A.reg z s t) high (𝓝 (F.A.C.val s t)) :=
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp F.A.limit s) t
  have e : ∀ᶠ z in high, b z = (F.A.N * F.A.reg z) i 0 ∧
      p z = F.A.reg z i 0 + z * b z := by
    filter_upwards [F.A.period] with z hz
    dsimp only [p, b]
    rw [hz, ← Matrix.mul_assoc, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul,
      F.A.square, smul_zero, add_zero, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul]
    simp
  have hb : Tendsto b high (𝓝 ((F.A.N * F.A.C.val) i 0)) := by
    refine Tendsto.congr' (e.mono fun z hz => hz.1.symm) ?_
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    exact ((coord 0 0).const_mul _).add ((coord 1 0).const_mul _)
  refine ⟨hb, ?_⟩
  have hh : Tendsto Complex.im high atTop := tendsto_comap
  have hlim := Complex.continuous_im.continuousAt.tendsto.comp ((coord i 0).div hb hi)
  refine (hh.atTop_add hlim).congr' ?_
  filter_upwards [e, hb.eventually_ne hi] with z hz hne
  change z.im + (F.A.reg z i 0 / b z).im = (p z / b z).im
  rw [hz.2, add_div, mul_div_cancel_right₀ _ hne, Complex.add_im, add_comm]

/-- The bounded period in the original rational marking. -/
theorem bounded_period (h : BettiBranches X) (F : Frame X) (hi : Complex.I ∈ E) :
    ∃ (l : Ix → ℚ) (c : E), c ≠ 0 ∧ l ᵥ* F.N = 0 ∧
      Tendsto (fun y : ℝ =>
        ((φ ∘ l) ᵥ* (X.P (F.A.mark (y * Complex.I))).val) 0)
        atTop (𝓝 (tatePeriod * algebraMap E ℂ c)) := by
  obtain ⟨i, hne⟩ := pick_row F
  let U z := X.P (F.A.mark z)
  let b z := (F.A.N * (U z).val) i 0
  let r z := (U z).val i 0 / b z
  let l := F.N.row i
  have row (z : ℂ) : ((φ ∘ l) ᵥ* (U z).val) 0 = b z := by
    dsimp only [b]
    rw [← F.complex_N]
    rfl
  obtain ⟨lim, top⟩ := row_limits F i hne
  have hol : ∀ᶠ z in high, AnalyticAt ℂ b z ∧ AnalyticAt ℂ r z := by
    filter_upwards [branch_analytic h F, lim.eventually_ne hne] with z hz hz'
    have hb : AnalyticAt ℂ b z := by
      simp only [b, Matrix.mul_apply, Fin.sum_univ_two]
      exact (analyticAt_const.mul (hz 0)).add (analyticAt_const.mul (hz 1))
    exact ⟨hb, (hz i).div hb hz'⟩
  have lattice : ∀ᶠ z in high, AdaptedLattice (Puiseux.q z ^ 2) (b z) (r z) := by
    filter_upwards [F.coord_eq, lim.eventually_ne hne, top.eventually (eventually_gt_atTop 0)]
      with z eq hb hr
    obtain ⟨B, hz, e⟩ := h (F.A.mark z)
    have tbl : IteratedPeriods.Legendre.IsComparisonMatrix (Puiseux.q z ^ 2) ((U z)⁻¹).val := by
      unfold U
      rw [e.self_of_nhds, ← eq]
      exact B.comparison _ hz
    dsimp only [r]
    rw [← row]
    exact adapted_lattice (U z) tbl l i (by rw [row]; exact hb) (by rw [row]; exact hr)
  obtain ⟨c, hc, eq⟩ := lattice_limit hi b r hne lim top hol lattice
  refine ⟨l, c, hc, ?_, ?_⟩
  · funext j
    exact congrArg (fun M => M i j) F.square_N
  · rw [← eq]
    exact (show Tendsto b high _ from lim).comp
      (show Tendsto (fun y : ℝ => y * Complex.I) atTop high from imray_le_high)
      |>.congr' (Eventually.of_forall fun y => (row _).symm)

end SectionConjecture.LogBound.PlaneAnchor.LegendreScale
