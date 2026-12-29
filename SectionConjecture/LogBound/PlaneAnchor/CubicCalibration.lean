import SectionConjecture.LogBound.PlaneAnchor.CuspCharacter
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.Evaluation
import SectionConjecture.LogBound.PlaneAnchor.PencilBoundary
import SectionConjecture.LogBound.PlaneAnchor.LegendreColumn
import SectionConjecture.LogBound.PlaneAnchor.BoundedPeriod
import SectionConjecture.LogBound.CurveAnchor.MultiplierCoordinate
import SectionConjecture.LogBound.CurveAnchor.Endpoint

/-!
# The split cubic on the multiplier edge

At the strict section of the pencil there are two comparisons to make.
A rational vanishing cycle gives a period in the ground field times the
Tate period. For the second comparison we choose
an auxiliary coefficient with an arithmetic invariant, twisting the
panel and the coefficient by a common character. This keeps the
geometric periods and Betti shifts of the calibrated family.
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

namespace Cubic

variable {X : Panel 2 (line E).H Ix} {R : Coeff (line E).H Ix}

/-- The period of the vanishing oval on the positive real axis, in the
chosen sector marking. The parameter of the cubic is the square of the
coordinate on the line. For the period of the first form, substitute
`x = w² u` on the interval between 0 and w² and double the integral.
Equivalently, uniformize the real family and take the bounded period of
its lattice. For this route put b = cN nonzero for a rational c. The
ratio cp/bp for the first column p is z plus a bounded term. In a
lattice basis make the first period a rational multiple of bp by an
integral basis change. By countability and analytic continuation one
rational change works throughout a high half-plane for the g₂ equation.
Taking its limit using std_g₂ gives a fourth root of π⁴. -/
theorem real_cycle (h : BettiBranches X) (F : CurveAnchor.Legendre.Frame X)
    (hi : Complex.I ∈ E) :
    ∃ (l : Ix → ℚ) (c : E), c ≠ 0 ∧ l ᵥ* F.N = 0 ∧
      Tendsto (fun y : ℝ =>
        ((φ ∘ l) ᵥ* (X.P (F.A.mark (y * Complex.I))).val) 0)
        atTop (𝓝 (tatePeriod * algebraMap E ℂ c)) := by
  exact LegendreScale.bounded_period h F hi

/-- Read the rational Jordan basis and the scale from the same period.
In the limit the row annihilates the logarithmic term. The first column
of the residue equation expresses `C (-1/3,1)` as `N C₀ / tatePeriod`.
Since N has rank one, its rows are rational multiples of l. Thus this
column lies over E and spans the rational kernel after scalar extension.
Scale it to the *given* j, and take a rational preimage k of j under N. -/
theorem scaled_basis (F : CurveAnchor.Legendre.Frame X) (j : Ix → ℚ)
    (hj : j ≠ 0) (fix : F.N *ᵥ j = 0)
    (l : Ix → ℚ) (c : E) (hc : c ≠ 0) (hl : l ᵥ* F.N = 0)
    (period : Tendsto (fun y : ℝ =>
      ((φ ∘ l) ᵥ* (X.P (F.A.mark (y * Complex.I))).val) 0)
      atTop (𝓝 (tatePeriod * algebraMap E ℂ c))) :
    ∃ (k : Ix → ℚ) (d : E), IsUnit (LimitColumns.frame j k) ∧
      F.N *ᵥ k = j ∧ d ≠ 0 ∧
      F.A.C.val *ᵥ (algebraMap E ℂ d • ![-(1 : ℂ) / 3, 1]) = fun i => (j i : ℂ) := by
  -- a nonzero matrix of size two with square zero maps onto its kernel
  have ker : LinearMap.range F.N.mulVecLin = LinearMap.ker F.N.mulVecLin := by
    refine Submodule.eq_of_le_of_finrank_le ?_ ?_
    · rw [LinearMap.range_le_ker_iff, ← mulVecLin_mul, F.square_N, mulVecLin_zero]
    · have pos : 1 ≤ Module.finrank ℚ (LinearMap.range F.N.mulVecLin) := by
        rw [Submodule.one_le_finrank_iff, Ne, LinearMap.range_eq_bot]
        exact fun h => F.ne_zero (Matrix.toLin'.map_eq_zero_iff.mp h)
      have dim := F.N.mulVecLin.finrank_range_add_finrank_ker
      rw [Module.finrank_fin_fun] at dim
      omega
  obtain ⟨k, hk⟩ : ∃ k, F.N *ᵥ k = j := ker.ge (LinearMap.mem_ker.mpr fix)
  have unit : IsUnit (LimitColumns.frame j k) := by
    rw [← linearIndependent_cols_iff_isUnit]
    refine (LinearIndependent.pair_iff (x := j) (y := k)).mpr fun s t h => ?_
    have ht : t = 0 := by
      simpa [mulVec_add, mulVec_smul, fix, hk, hj] using congrArg (F.N *ᵥ ·) h
    exact ⟨by simpa [ht, hj] using h, ht⟩
  -- compare the two sides on the basis j, k
  have rank : (l ⬝ᵥ k) • F.N = vecMulVec j l := by
    have orth : l ⬝ᵥ j = 0 := by rw [← hk, dotProduct_mulVec, hl, zero_dotProduct]
    refine unit.mul_left_injective (Matrix.ext fun a t => ?_)
    have ja := congrFun fix a
    have ka := congrFun hk a
    simp only [mulVec, dotProduct, Fin.sum_univ_two, Pi.zero_apply] at ja ka orth
    fin_cases t <;>
      simp only [LimitColumns.frame, mul_apply, dotProduct, Fin.sum_univ_two, Matrix.smul_apply,
        smul_eq_mul, vecMulVec_apply, transpose_apply, of_apply, cons_val_zero, cons_val_one,
        Fin.zero_eta, Fin.mk_one]
    · linear_combination (l 0 * k 0 + l 1 * k 1) * ja - j a * orth
    · linear_combination (l 0 * k 0 + l 1 * k 1) * ka
  -- the first column of the limit and of the residue equation
  let x := F.A.C.val *ᵥ ![1, 0]
  let v := F.A.C.val *ᵥ ![-(1 : ℂ) / 3, 1]
  have res : F.A.N *ᵥ x = tatePeriod • v := by
    unfold x v
    rw [mulVec_mulVec, LegendreScale.sector_residue, smul_mulVec, ← mulVec_mulVec]
    congr 2
    ext i
    fin_cases i <;> norm_num [num]
  have first : (φ ∘ l) ⬝ᵥ x = tatePeriod * algebraMap E ℂ c := by
    have kill : (φ ∘ l) ᵥ* F.A.N = 0 := by
      ext i
      rw [← F.complex_N, ← RingHom.map_vecMul, hl]
      exact map_zero _
    have axis : Tendsto (fun y : ℝ => (y : ℂ) * Complex.I) atTop high := imray_le_high
    have lim : Tendsto (fun y : ℝ => (φ ∘ l) ⬝ᵥ (F.A.reg (y * Complex.I) *ᵥ ![1, 0])) atTop
        (𝓝 ((φ ∘ l) ⬝ᵥ x)) :=
      ((continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)).tendsto
        F.A.C.val).comp (F.A.limit.comp axis)
    refine tendsto_nhds_unique (lim.congr' ?_) period
    filter_upwards [axis.eventually F.A.period] with y hy
    rw [hy, ← vecMul_vecMul, vecMul_add, vecMul_one, vecMul_smul, kill, smul_zero, add_zero,
      dotProduct_mulVec]
    simp [dotProduct]
  have key : φ (l ⬝ᵥ k) • v = algebraMap E ℂ c • (φ ∘ j) := by
    have h := congrArg (fun M : Matrix Ix Ix ℚ => M.map φ *ᵥ x) rank
    have h₁ : ((l ⬝ᵥ k) • F.N).map φ = φ (l ⬝ᵥ k) • F.A.N := by
      rw [← F.complex_N]
      ext
      simp
    have h₂ : (vecMulVec j l).map φ = vecMulVec (φ ∘ j) (φ ∘ l) := by
      ext
      simp [vecMulVec_apply]
    simp only [h₁, h₂, smul_mulVec, res, vecMulVec_mulVec, first, op_smul_eq_smul] at h
    refine smul_right_injective _ tatePeriod_ne_zero ?_
    simpa only [smul_smul, mul_comm] using h
  have ne : l ⬝ᵥ k ≠ 0 := by
    intro h
    rw [h, map_zero, zero_smul] at key
    refine hj (funext fun i => ?_)
    simpa [hc] using (congrFun key i).symm
  refine ⟨k, algebraMap ℚ E (l ⬝ᵥ k) / c, unit, hk, div_ne_zero ((map_ne_zero _).mpr ne) hc, ?_⟩
  rw [mulVec_smul, map_div₀, ← IsScalarTower.algebraMap_apply, div_eq_inv_mul, mul_smul]
  change _ • φ (l ⬝ᵥ k) • v = _
  rw [key, inv_smul_smul₀ ((map_ne_zero _).mpr hc)]
  ext i
  simp

variable (D : P.ZeroSection) (g : Pass P.star.U.H (line E).H)
    (r : ∀ s, MarkedRay P.star.U.H (P.sectionEdge D.ρ D.h0 D.s) (S.H.eval s))

/-- Identify the time coordinate on this actual multiplier chart.
Recover equality of functions from the marked points, descend the unit
`t² - 1` across the divisor (it is -1 there), then use
`coordinate_of_multiplier`. The multiplier has value one on the face. -/
theorem time_coordinate
    (time : ∀ t, coord (g.lift t) = P.star.U.H.eval t (P.star.loc.ψ (P.p (MvPolynomial.X none)))) :
    ∃ H : CurveAnchor.Legendre.Coordinate (D.M.edge P.chart.smooth_t D.h0) (g.comp D.l),
      (D.M.edge P.chart.smooth_t D.h0).base H.u = 1 := by
  let t := P.p (MvPolynomial.X none)
  have ht : g.ψ ((line E).X ()) = P.star.loc.ψ t := by
    refine hall_ext (S := P.star.U.H) fun x => ?_
    obtain ⟨s, rfl⟩ := P.star.U.H.surjective x
    have eq := time s
    rw [coord, g.eval_lift] at eq
    exact eq
  have hu : IsUnit (P.star.loc.ψ (t ^ 2 - 1)) := by
    have h := (line E).unit
    change IsUnit ((line E).alg (MvPolynomial.X () * (MvPolynomial.X () ^ 2 - 1))) at h
    rw [map_mul, map_sub, map_pow, map_one] at h
    rw [map_sub, map_pow, map_one, ← ht]
    have hm := (isUnit_of_mul_isUnit_right h).map g.ψ
    rw [map_sub, map_pow, map_one] at hm
    exact hm
  have good : IsUnit (t ^ 2 - 1) := by
    let := P.star.loc.ψ.toAlgebra
    have : IsLocalization.Away t P.star.U.A := P.star.inlet.away
    obtain ⟨n, hn⟩ := (IsLocalization.Away.algebraMap_isUnit_iff t
      (S := P.star.U.A) (y := t ^ 2 - 1)).mp hu
    have cop : IsCoprime (t ^ 2 - 1) t := ⟨-1, t, by ring⟩
    exact cop.pow_right.isUnit_of_dvd hn
  have hρ (a : E) : D.ρ (algebraMap E P.Y.A a) = algebraMap E (polyChart S τ).A a := by
    rw [← P.p.commutes, D.hρ]
    exact ((MvPolynomial.aeval (R := S.A)
      (OAI.AlgebraicGeometry.ZilberPink.Transport.splice
        (MvPolynomial.X : τ → MvPolynomial τ S.A) 0)).restrictScalars E).commutes a
  obtain ⟨H, hH⟩ := CurveAnchor.Legendre.coordinate_of_multiplier hρ D.M
    P.chart.smooth_t D.h0 good P.star g ht D.l D.hl
  refine ⟨H, ?_⟩
  have eq := (map_mul D.M.r (H.u : D.M.B.A) D.M.δ).symm.trans
    ((congrArg D.M.r hH).trans (map_one D.M.r))
  exact (mul_one (D.M.r H.u)).symm.trans
    ((congrArg (D.M.r H.u * ·) D.M.one.symm).trans eq)

omit [Current] in
private theorem covered {J U : Hall} {e : Edge J.A U.A}
    {p : Pass U (line E).H} {s : J.Pt} (F : CurveAnchor.Legendre.Frame X)
    (H : CurveAnchor.Legendre.Coordinate e p) (hu : e.base H.u = 1)
    (x : MarkedRay U e s.toRingHom) :
    F.A.Covers x p (H.value x) 0 := by
  refine CurveAnchor.Legendre.covers F x p _ _ (H.value_cont x) ?_ ?_
  · rw [H.value_zero, hu, map_one, Complex.exp_zero]
  · filter_upwards [self_mem_nhdsWithin] with i hi
    rw [CurveAnchor.Legendre.Coordinate.value, ← map_mul, x.loc i hi,
      RingHom.comp_apply, H.product, coord, Pass.eval_lift, RingHom.comp_apply]

open scoped Matrix.Norms.Elementwise in
/-- All changes are actual shifts to one sector, with log of the face
unit zero. Use `Legendre.covers` and `LogSector.correct`. The residual
offset of the ray logarithm tends to zero, and the residue squares to
zero. Keep the shift equality for both types of transport. -/
theorem correct_ray (F : CurveAnchor.Legendre.Frame X) (per : R.P = X.P)
    (H : CurveAnchor.Legendre.Coordinate (D.M.edge P.chart.smooth_t D.h0) (g.comp D.l))
    (hu : (D.M.edge P.chart.smooth_t D.h0).base H.u = 1)
    (u : (polyChart S τ).H.Mark)
    (x : MarkedRay D.M.star.U.H (D.M.edge P.chart.smooth_t D.h0) ((polyChart S τ).H.eval u)) :
    ∃ B : GL Ix ℚ, F.A.Changes x (g.comp D.l) (H.value x) 0 B ∧
      Tendsto (fun i => (1 - x.ray.z i • F.N.map φ) *
        (B.val.map φ * ((R.pull (g.comp D.l)).P (x.lift i)).val))
        (𝓝[>] (0 : I)) (𝓝 F.A.C.val) := by
  have cov := covered (s := (polyChart S τ).H.loc u) F H hu x
  obtain ⟨B, hb, he⟩ := F.A.correct x _ _ _ cov
  refine ⟨B, hb, ?_⟩
  obtain ⟨_, hz, hd⟩ := rayLog_properties x _ _ cov.cont cov.value
  rw [zero_div] at hd
  have ht := (tendsto_const_nhds (x := (1 : Matrix Ix Ix ℂ))).add (hd.smul_const F.A.N)
  rw [zero_smul, add_zero] at ht
  have lim := ht.mul (F.A.limit.comp hz)
  rw [one_mul] at lim
  refine lim.congr' ?_
  filter_upwards [he] with i hi
  let z := rayLog x (H.value x) 0 i
  change B.val.map φ * (X.P ((g.comp D.l).lift (x.lift i))).val =
    (1 + z • F.A.N) * F.A.reg z at hi
  change (1 + (z - x.ray.z i) • F.A.N) * F.A.reg z =
    (1 - x.ray.z i • F.N.map φ) * (B.val.map φ *
      (R.P ((g.comp D.l).lift (x.lift i))).val)
  rw [per, hi, F.complex_N, ← Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul,
    Matrix.mul_add, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, F.A.square,
    smul_zero, smul_zero, add_zero, sub_smul, add_sub_assoc]

/-- Choose the auxiliary panel and its coefficient at the original ray.
The time coordinate has face unit one. Project the ray to the common
chart and cancel the arithmetic action on the kernel by a character.
The resulting class is rational in the original ray marking. -/
theorem split_class [BettiMarkingLaws] [MarkedGeneratorLaws] [GriffithsVariation]
    [Cell.Frames.PeriodBC] [Cell.HBFinite] (hi : Complex.I ∈ E)
    (time : ∀ t, coord (g.lift t) = P.star.U.H.eval t (P.star.loc.ψ (P.p (MvPolynomial.X none)))) :
    ∃ (Z : Panel 2 (line E).H Ix) (R : Coeff (line E).H Ix),
      BettiBranches Z ∧ IsLegendre Z ∧ LegendreFamily.Spec R ∧ R.P = Z.P ∧
      R.toArithmeticSystem = Z.toArithmeticSystem ∧
    let Y := R.pull (g.comp D.l)
    let s := S.H.zero
    let a := sectionRay D.square r s
    ∃ v : Ix → ℚ, v ≠ 0 ∧
      (Y.tr _ _ a.inertia).val *ᵥ (ψ ∘ v) = ψ ∘ v ∧
      ∀ p, ((Y.toArithmeticSystem.pull D.k).tr _ _ ((r s).up (r s) p)).val *ᵥ
        (ψ ∘ v) = ψ ∘ v := by
  obtain ⟨Z,R,hb,hz,hs,per,ar⟩ := LegendreScale.calibrated E
  obtain ⟨F⟩ := CurveAnchor.Legendre.frame hz
  obtain ⟨H,hH⟩ := time_coordinate D g time
  let u := D.s.lift S.H.zero
  let a := sectionRay D.square r S.H.zero
  obtain ⟨B,change,_⟩ := correct_ray D g F per H hH u a
  let Q : CurveAnchor.Legendre.Endpoint H F ((polyChart S τ).H.loc u) :=
    { a := a, B := B, log := 0, exp := by rw [hH, map_one, Complex.exp_zero]
      changes := change }
  obtain ⟨Z',R',hb',hz',hs',per',ar',v,hv,fix,loops⟩ :=
    normalized hb hz hs per ar Q hH (le_refl E)
  refine ⟨Z',R',hb',hz',hs',per',ar',v,hv,fix,fun p => ?_⟩
  exact (congrArg (fun A : GL Ix ℚ_[2] => A.val *ᵥ (ψ ∘ v))
    (section_tr D.square r (R'.pull (g.comp D.l)).toArithmeticSystem S.H.zero S.H.zero p)).trans (loops _)

/-- A section transported along the marking paths from one point is
horizontal for all arithmetic routes if its initial value is fixed by
the loops at that point. -/
private theorem along_rays {H U : Hall} {E₀ : Edge H.A U.A}
    (a : ∀ s, MarkedRay U E₀ (H.eval s)) (V : ArithmeticSystem 2 U Ix)
    (v : Ix → ℚ_[2]) (w : H.Mark → Ix → ℚ_[2])
    (base : ∀ s, (V.tr _ _ ((a H.zero).up (a s) (H.rope s))).val *ᵥ v = w s)
    (closed : ∀ p, (V.tr _ _ ((a H.zero).up (a H.zero) p)).val *ᵥ v = v) :
    ∀ s t p, (V.tr _ _ ((a s).up (a t) p)).val *ᵥ w s = w t := by
  intro s t p
  let z := H.zero
  have split (i j k : H.Mark) (u : H.Route (H.loc i) (H.loc j))
      (q : H.Route (H.loc j) (H.loc k)) :
      V.tr _ _ ((a i).up (a k) (u.trans q)) =
        V.tr _ _ ((a j).up (a k) q) * V.tr _ _ ((a i).up (a j) u) := by
    have eq : (a i).up (a k) (u.trans q) =
        ((a i).up (a j) u).trans ((a j).up (a k) q) :=
      E₀.up_trans (a i).runs (a j).runs (a k).runs u q
    rw [eq, V.tr_trans _ ((a j).lift 1)]
  have back : (a t).up (a z) (H.rope t).symm = ((a z).up (a t) (H.rope t)).symm :=
    E₀.up_symm (a z).runs (a t).runs (H.rope t)
  have fix := closed (((H.rope s).trans p).trans (H.rope t).symm)
  erw [split z t z ((H.rope s).trans p) (H.rope t).symm, split z s t (H.rope s) p,
    back, V.tr_symm, Units.val_mul,
    Units.val_mul, ← mulVec_mulVec, ← mulVec_mulVec, base] at fix
  rw [← base t, ← fix, mulVec_mulVec, Units.mul_inv, one_mulVec]

omit [Current] in
private theorem inertia_kernel (F : CurveAnchor.Legendre.Frame X) (B : GL Ix ℚ)
    (T : GL Ix ℚ_[2]) (v : Ix → ℚ)
    (comm : GeneralLinearGroup.map ψ B * T =
      GeneralLinearGroup.map ψ F.T⁻¹ * GeneralLinearGroup.map ψ B)
    (fixed : T.val *ᵥ (ψ ∘ v) = ψ ∘ v) :
    F.N *ᵥ B.val *ᵥ v = 0 := by
  let j := B.val *ᵥ v
  have eq := congrArg (fun A : GL Ix ℚ_[2] => A.val *ᵥ (ψ ∘ v)) comm
  have mapped : ψ ∘ j = (GeneralLinearGroup.map ψ B).val *ᵥ (ψ ∘ v) :=
    funext ((ψ).map_mulVec B.val v)
  change (GeneralLinearGroup.map ψ B * T).val *ᵥ (ψ ∘ v) =
    (GeneralLinearGroup.map ψ F.T⁻¹ * GeneralLinearGroup.map ψ B).val *ᵥ (ψ ∘ v) at eq
  rw [Units.val_mul, Units.val_mul, ← mulVec_mulVec, ← mulVec_mulVec, fixed,
    ← mapped] at eq
  have h : j = F.T⁻¹.val *ᵥ j := by
    funext i
    exact (ψ).injective ((congrFun eq i).trans ((ψ).map_mulVec F.T⁻¹.val j i).symm)
  change F.N *ᵥ j = 0
  rw [CurveAnchor.Legendre.Frame.N, sub_mulVec, one_mulVec, sub_eq_zero]
  exact (congrArg (F.T.val *ᵥ ·) h).trans (by rw [mulVec_mulVec, Units.mul_inv, one_mulVec])

/-- Propagate from one mark. Take `j = C₀ v` and `line s = (C s)⁻¹ j`
using the pushed section rays. For any path from the base mark, apply
`section_tr` and the sail equation. Close an arbitrary arithmetic route
by these paths at both ends and use the single loop hypothesis. -/
theorem propagate (F : CurveAnchor.Legendre.Frame X)
    (C : ∀ u : (polyChart S τ).H.Mark,
      MarkedRay D.M.star.U.H (D.M.edge P.chart.smooth_t D.h0) ((polyChart S τ).H.eval u) →
      GL Ix ℚ)
    (inertia : ∀ u x, GeneralLinearGroup.map ψ (C u x) *
      (R.pull (g.comp D.l)).tr _ _ x.inertia =
      GeneralLinearGroup.map ψ F.T⁻¹ * GeneralLinearGroup.map ψ (C u x))
    (paths : ∀ u t x y (p : Path ((polyChart S τ).H.loc u) ((polyChart S τ).H.loc t)),
      GeneralLinearGroup.map ψ (C t y) *
      (R.pull (g.comp D.l)).tr _ _ (x.up y ((polyChart S τ).H.sail ⟦p⟧)) =
      GeneralLinearGroup.map ψ (C u x))
    (v : Ix → ℚ) (hv : v ≠ 0)
    (fix : ((R.pull (g.comp D.l)).tr _ _ (sectionRay D.square r S.H.zero).inertia).val *ᵥ
      (ψ ∘ v) = ψ ∘ v)
    (loops : ∀ p, (((R.pull (g.comp D.l)).toArithmeticSystem.pull D.k).tr _ _
      ((r S.H.zero).up (r S.H.zero) p)).val *ᵥ (ψ ∘ v) = ψ ∘ v) :
    ∃ (j : Ix → ℚ) (line : S.H.Mark → Ix → ℚ), j ≠ 0 ∧ F.N *ᵥ j = 0 ∧
      (∀ s, line s ≠ 0) ∧
      (∀ s, (C (D.s.lift s) (sectionRay D.square r s)).val *ᵥ line s = j) ∧
      ∀ s t p, (((R.pull (g.comp D.l)).toArithmeticSystem.pull D.k).tr _ _
        ((r s).up (r t) p)).val *ᵥ (ψ ∘ line s) = ψ ∘ line t := by
  let B := fun s => C (D.s.lift s) (sectionRay D.square r s)
  let j := (B S.H.zero).val *ᵥ v
  let w := fun s => (B s)⁻¹.val *ᵥ j
  have nj : j ≠ 0 := by
    intro e
    apply hv
    apply Matrix.mulVec_injective_of_isUnit (B S.H.zero).isUnit
    exact e.trans (mulVec_zero _).symm
  have hw (s) : (B s).val *ᵥ w s = j := by
    rw [show w s = (B s)⁻¹.val *ᵥ j from rfl, mulVec_mulVec, Units.mul_inv, one_mulVec]
  refine ⟨j, w, nj, inertia_kernel F _ _ v (inertia _ _) fix, ?_, hw, ?_⟩
  · intro s e
    exact nj ((hw s).symm.trans (by rw [e, mulVec_zero]))
  let V := (R.pull (g.comp D.l)).toArithmeticSystem
  refine along_rays (H := S.H) r (V.pull D.k) (ψ ∘ v) (fun s => ψ ∘ w s) ?_ loops
  intro s
  erw [section_tr D.square r V S.H.zero s (S.H.rope s)]
  have eq : GeneralLinearGroup.map ψ (B s) *
      V.tr _ _ ((sectionRay D.square r S.H.zero).up (sectionRay D.square r s)
        (D.s.sendLift S.H.zero s (S.H.rope s))) = GeneralLinearGroup.map ψ (B S.H.zero) := by
    unfold Hall.rope
    erw [D.s.sendLift_sail]
    exact paths _ _ _ _ _
  apply Matrix.mulVec_injective_of_isUnit (GeneralLinearGroup.map ψ (B s)).isUnit
  rw [mulVec_mulVec, ← Units.val_mul, eq]
  exact (funext ((ψ).map_mulVec (B S.H.zero).val v)).symm.trans
    ((congrArg (fun x => ψ ∘ x) (hw s).symm).trans (funext ((ψ).map_mulVec (B s).val (w s))))


/-- Read both transports with the very same shift used in the limit. -/
theorem transports {Y : Panel 2 (line E).H Ix} {R : Coeff (line E).H Ix}
    (ha : R.toArithmeticSystem = Y.toArithmeticSystem) (F : CurveAnchor.Legendre.Frame Y)
    (H : CurveAnchor.Legendre.Coordinate (D.M.edge P.chart.smooth_t D.h0) (g.comp D.l))
    (hH : (D.M.edge P.chart.smooth_t D.h0).base H.u = 1)
    (B : ∀ u : (polyChart S τ).H.Mark,
      MarkedRay D.M.star.U.H (D.M.edge P.chart.smooth_t D.h0) ((polyChart S τ).H.eval u) →
      GL Ix ℚ)
    (change : ∀ u x, F.A.Changes x (g.comp D.l) (H.value x) 0 (B u x)) :
    (∀ u x, GeneralLinearGroup.map ψ (B u x) *
      (R.pull (g.comp D.l)).tr _ _ x.inertia =
      GeneralLinearGroup.map ψ F.T⁻¹ * GeneralLinearGroup.map ψ (B u x)) ∧
    (∀ u t x y (p : Path ((polyChart S τ).H.loc u) ((polyChart S τ).H.loc t)),
      GeneralLinearGroup.map ψ (B t y) *
      (R.pull (g.comp D.l)).tr _ _ (x.up y ((polyChart S τ).H.sail ⟦p⟧)) =
      GeneralLinearGroup.map ψ (B u x)) := by
  have eq : R.toArithmeticSystem.pull (g.comp D.l) =
      Y.toArithmeticSystem.pull (g.comp D.l) := by rw [ha]
  have inertia (u : (polyChart S τ).H.Mark)
      (x : MarkedRay D.M.star.U.H (D.M.edge P.chart.smooth_t D.h0) ((polyChart S τ).H.eval u)) :
      GeneralLinearGroup.map ψ (B u x) *
      (R.pull (g.comp D.l)).tr _ _ x.inertia =
      GeneralLinearGroup.map ψ F.T⁻¹ * GeneralLinearGroup.map ψ (B u x) := by
    have hi' := H.inertia (s := (polyChart S τ).H.loc u) x F (c := 0)
      (by rw [hH, map_one, Complex.exp_zero]) (change u x)
    rw [← eq] at hi'
    exact hi'
  have paths (u t : (polyChart S τ).H.Mark)
      (x : MarkedRay D.M.star.U.H (D.M.edge P.chart.smooth_t D.h0) ((polyChart S τ).H.eval u))
      (y : MarkedRay D.M.star.U.H (D.M.edge P.chart.smooth_t D.h0) ((polyChart S τ).H.eval t))
      (p : Path ((polyChart S τ).H.loc u) ((polyChart S τ).H.loc t)) :
      GeneralLinearGroup.map ψ (B t y) *
        (R.pull (g.comp D.l)).tr _ _ (x.up y ((polyChart S τ).H.sail ⟦p⟧)) =
        GeneralLinearGroup.map ψ (B u x) := by
    have hj := H.analytic (s := (polyChart S τ).H.loc u) (t := (polyChart S τ).H.loc t)
      x y F p (fun _ => 0) continuous_const
      (fun i => by rw [hH, map_one, Complex.exp_zero]) (change u x) (change t y)
    rw [← eq] at hj
    exact hj
  exact ⟨inertia, paths⟩

omit [Current] in
theorem residue (F : CurveAnchor.Legendre.Frame X) (u : (polyChart S τ).H.Mark) :
    F.N.map φ * F.A.C.val = tatePeriod •
      (F.A.C.val * LimitFrame.leg ((polyChart S τ).H.eval u
        (algebraMap ℚ (polyChart S τ).H.A (1 / 3)))) := by
  have he : LimitFrame.leg ((polyChart S τ).H.eval u (algebraMap ℚ (polyChart S τ).H.A
      (1 / 3))) = - num 0 := by
    rw [((polyChart S τ).H.eval u).map_rat_algebraMap]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [LimitFrame.leg, num]
  change F.N.map φ * F.A.C.val = tatePeriod • (F.A.C.val * _)
  rw [F.complex_N, he]
  exact LegendreScale.sector_residue F

omit [Current] in
theorem evaluate_scale (W : GL Ix ℂ) (j : Ix → ℚ) (d : E) (hd : d ≠ 0)
    (inv : W.val *ᵥ (algebraMap E ℂ d • ![-(1 : ℂ) / 3, 1]) = fun i => (j i : ℂ))
    (s : S.H.Mark) :
    ∃ b : ℂ, W.val *ᵥ
      (S.H.eval s (Units.map (algebraMap E S.A).toMonoidHom (Units.mk0 d hd)).val •
        ![-b, 1]) = fun i => (j i : ℂ) := by
  refine ⟨(1 : ℂ) / 3, ?_⟩
  change W.val *ᵥ (S.H.eval s (algebraMap E S.A d) • _) = _
  rw [show S.H.eval s (algebraMap E S.A d) = algebraMap E ℂ d from (S.H.loc s).commutes d]
  simpa only [neg_div] using inv

end Cubic
end SectionConjecture.LogBound.PlaneAnchor.PlaneChart
