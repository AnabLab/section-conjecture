import SectionConjecture.LogBound.PlaneAnchor.FaceGrowth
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

/-- Use `P.sectionAt 0` to see that the constant term of the radial
polynomial is a unit. Use `Boundary.radius_bounds` as in `disc_of_bounds`
on this polynomial. Lift `timePoint` jointly over the marking space times
`logs`, adapting `existsUnique_liftCircle` to the contractible half-plane.
The disc avoids all excluded points. Restrict to `c.l` using `c.exp_l`
to get the same lift on the contour. -/
theorem on_disc (c : Contour) : Disc f ∧ Nonempty (Sheet P c) := by
  sorry

variable {P} {c : Contour}

/-- At each fixed base mark, the logarithmic period is holomorphic.
Use the projection to the chart to check the lifted plot on translating
the log parameter by the plot variable. The coordinates are constant
or exponential. Use `chart_analytic` and `good.fits` at the resulting
plot, and transfer by `per`. -/
theorem holomorphic (good : X.Good) (per : X.P = V.P) (L : Sheet P c) (s : S.H.Mark) :
    ∀ i j, DifferentiableOn ℂ (fun u => (V.P (L.mark s u)).val i j) logs := by
  sorry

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

/-- A square-zero matrix exponentiates to `1 + X`. -/
private lemma nilExp_val_of_mul_self {X : Matrix n n ℂ} (h : X * X = 0) :
    (nilExp X).val = 1 + X := by
  have h2 : X ^ 2 = 0 := by rw [sq, h]
  rw [nilExp_val ⟨2, h2⟩, IsNilpotent.exp_eq_sum h2]
  simp [Finset.sum_range_succ]

omit [DecidableEq n] in
private lemma smul_mul_self_of_square {M : Matrix n n ℂ} (square : M * M = 0) (t : ℂ) :
    (t • M) * (t • M) = 0 := by
  simp [smul_mul_assoc, mul_smul_comm, square]

private lemma one_add_mul_one_sub {X : Matrix n n ℂ} (h : X * X = 0) :
    (1 + X) * (1 - X) = 1 := by
  rw [add_mul, one_mul, mul_sub, mul_one, h, sub_zero, sub_add_cancel]

private lemma one_sub_mul_one_add {X : Matrix n n ℂ} (h : X * X = 0) :
    (1 - X) * (1 + X) = 1 := by
  rw [sub_mul, one_mul, mul_add, mul_one, h, add_zero, add_sub_cancel_right]

private lemma angle_add_period (r : ℝ) (u : ℂ) :
    angle r (u + 2 * Real.pi * Complex.I) = angle r u + 1 := by
  unfold angle
  rw [← add_assoc, add_div, div_self Complex.two_pi_I_ne_zero]

private lemma isOpen_logs : IsOpen logs :=
  isOpen_lt Complex.continuous_exp.norm continuous_const

private lemma logs_eq : logs = {u : ℂ | u.re < Real.log 2} := by
  ext u
  change ‖Complex.exp u‖ < 2 ↔ u.re < Real.log 2
  rw [Complex.norm_exp, Real.lt_log_iff_exp_lt two_pos]

private lemma isPreconnected_logs : IsPreconnected logs := by
  rw [logs_eq]
  exact (convex_halfSpace_re_lt _).isPreconnected

omit [Fintype n] in
private lemma differentiable_twist (r : ℝ) (M : Matrix n n ℂ) (i j : n) :
    Differentiable ℂ (fun u => (1 - angle r u • M) i j) := by
  have h : Differentiable ℂ (angle r) := by
    show Differentiable ℂ (fun u : ℂ => ((Real.log r : ℂ) + u) / (2 * Real.pi * Complex.I))
    fun_prop
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  exact (differentiable_const _).sub (h.mul_const _)

omit [DecidableEq n] in
private lemma differentiableOn_mul_apply {s : Set ℂ} {X Y : ℂ → Matrix n n ℂ}
    (hX : ∀ i j, DifferentiableOn ℂ (fun u => X u i j) s)
    (hY : ∀ i j, DifferentiableOn ℂ (fun u => Y u i j) s) (i j : n) :
    DifferentiableOn ℂ (fun u => (X u * Y u) i j) s := by
  simp only [Matrix.mul_apply]
  exact DifferentiableOn.fun_sum fun k _ => (hX i k).mul (hY k j)

/-- A function on `logs` that factors through `exp` far to the left is invariant
under every period of `exp`, by the identity theorem. -/
private lemma descend {g h : ℂ → ℂ} (hg : DifferentiableOn ℂ g logs) {a : ℝ}
    (ha : ∀ u : ℂ, u.re ≤ a → g u = h (Complex.exp u)) {u v : ℂ} (hu : u ∈ logs)
    (huv : Complex.exp v = Complex.exp u) : g v = g u := by
  obtain ⟨k, rfl⟩ := Complex.exp_eq_exp_iff_exists_int.mp huv
  have hc (w : ℂ) : Complex.exp (w + k * (2 * Real.pi * Complex.I)) = Complex.exp w :=
    Complex.exp_periodic.int_mul k w
  have hre (w : ℂ) : (w + k * (2 * Real.pi * Complex.I)).re = w.re := by simp
  generalize (k : ℂ) * (2 * Real.pi * Complex.I) = d at hc hre ⊢
  have hmaps : Set.MapsTo (· + d) logs logs := fun w hw => by
    change ‖Complex.exp _‖ < 2
    rw [hc]
    exact hw
  have hg' : DifferentiableOn ℂ (fun w => g (w + d)) logs :=
    hg.comp (differentiableOn_id.add_const d) hmaps
  obtain ⟨z₀, hz₀, hlt⟩ : ∃ z₀ : ℂ, z₀ ∈ logs ∧ z₀.re < a := by
    refine ⟨((min a 0 - 1 : ℝ) : ℂ), ?_, ?_⟩
    · rw [logs_eq]
      show ((min a 0 - 1 : ℝ) : ℂ).re < Real.log 2
      rw [Complex.ofReal_re]
      linarith [min_le_right a 0, Real.log_pos one_lt_two]
    · rw [Complex.ofReal_re]
      linarith [min_le_left a 0]
  have hev : (fun w => g (w + d)) =ᶠ[𝓝 z₀] g := by
    filter_upwards [(isOpen_lt Complex.continuous_re continuous_const).mem_nhds hlt] with w hw
    have hw' : w.re < a := hw
    show g (w + d) = g w
    rw [ha _ ((hre w).le.trans hw'.le), ha _ hw'.le, hc]
  exact (hg'.analyticOnNhd isOpen_logs).eqOn_of_preconnected_of_eventuallyEq
    (hg.analyticOnNhd isOpen_logs) isPreconnected_logs hz₀ hev hu

/-- If `x + t • y` and `x + (t + 1) • y` both vanish, so does `x`. -/
private lemma eq_zero_of_shift {V : Type*} [AddCommGroup V] [Module ℂ V] {x y : V} {t : ℂ}
    (h₀ : x + t • y = 0) (h₁ : x + (t + 1) • y = 0) : x = 0 := by
  have hy : y = 0 := by
    have h := congrArg₂ (· - ·) h₁ h₀
    simp only [sub_zero] at h
    rw [← h, add_smul, one_smul]
    abel
  rwa [hy, smul_zero, add_zero] at h₀

/-- Two changes matching the same germ agree. -/
private lemma matches_unique {r : ℝ} {M : Matrix n n ℂ} {p : ℂ → GL n ℂ}
    {b A B : GL n ℂ} (hA : Matches r M p b A) (hB : Matches r M p b B) : B = A := by
  obtain ⟨WA, cA, bA, eA⟩ := hA
  obtain ⟨WB, cB, bB, eB⟩ := hB
  have hT : Tendsto (fun u : ℂ => u + 2 * Real.pi * Complex.I) (comap Complex.re atBot)
      (comap Complex.re atBot) := by
    have : (Complex.re ∘ fun u : ℂ => u + 2 * Real.pi * Complex.I) = Complex.re := by
      funext u
      simp
    rw [tendsto_comap_iff, this]
    exact tendsto_comap
  have rel : ∀ (t : ℂ) (q x y : Matrix n n ℂ), A.val * q = (1 + t • M) * x →
      B.val * q = (1 + t • M) * y →
      (B * A⁻¹).val * x - y + t • ((B * A⁻¹).val * (M * x) - M * y) = 0 := by
    intro t q x y h1 h2
    have h3 : (B * A⁻¹).val * ((1 + t • M) * x) - (1 + t • M) * y = 0 := by
      rw [← h1, ← h2, ← mul_assoc, ← Units.val_mul, inv_mul_cancel_right, sub_self]
    rw [← h3]
    simp only [add_mul, one_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_sub]
    abel
  have key : ∀ᶠ u in comap Complex.re atBot,
      (B * A⁻¹).val * WA (Complex.exp u) = WB (Complex.exp u) := by
    filter_upwards [eA, eB, hT.eventually eA, hT.eventually eB] with u h1 h2 h3 h4
    have e := rel _ _ _ _ h3 h4
    rw [angle_add_period, Complex.exp_periodic u] at e
    exact sub_eq_zero.mp (eq_zero_of_shift (rel _ _ _ _ h1 h2) e)
  have hne : (comap Complex.re atBot).NeBot :=
    atBot_neBot.comap_of_surj fun x => ⟨x, Complex.ofReal_re x⟩
  have l1 : Tendsto (fun u => (B * A⁻¹).val * WA (Complex.exp u)) (comap Complex.re atBot)
      (𝓝 ((B * A⁻¹).val * b.val)) := by
    have := cA.tendsto.comp Complex.tendsto_exp_comap_re_atBot
    rw [bA] at this
    exact this.const_mul _
  have l2 : Tendsto (fun u => WB (Complex.exp u)) (comap Complex.re atBot) (𝓝 b.val) := by
    have := cB.tendsto.comp Complex.tendsto_exp_comap_re_atBot
    rwa [bB] at this
  have hb : (B * A⁻¹).val * b.val = b.val := tendsto_nhds_unique (l1.congr' key) l2
  have hb' : B * A⁻¹ * b = b := Units.ext (by rw [Units.val_mul, hb])
  exact mul_inv_eq_one.mp (mul_eq_right.mp hb')

/-- A single-valued holomorphic function of the logarithm on the punctured disc of
radius `2` that is continuous at `0` is holomorphic on the closed unit disc. -/
private lemma diffContOnCl_of_log {g G : ℂ → ℂ} (hG : DifferentiableOn ℂ G logs)
    (per : ∀ u v, u ∈ logs → Complex.exp v = Complex.exp u → G v = G u)
    (hg : ∀ w, w ≠ 0 → g w = G (Complex.log w)) (hc : ContinuousAt g 0) :
    DiffContOnCl ℂ g (Metric.ball (0 : ℂ) 1) := by
  refine DifferentiableOn.diffContOnCl_ball ?_ (Metric.closedBall_subset_ball one_lt_two)
  refine (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
    (Metric.ball_mem_nhds 0 two_pos)).mp ⟨fun w hw => ?_, hc⟩
  have hw0 : w ≠ 0 := hw.2
  -- `w' ↦ log (w' / w) + log w` is a branch of the logarithm near `w`
  have hℓe (w' : ℂ) (hw' : w' ≠ 0) :
      Complex.exp (Complex.log (w' / w) + Complex.log w) = w' := by
    rw [Complex.exp_add, Complex.exp_log (div_ne_zero hw' hw0), Complex.exp_log hw0,
      div_mul_cancel₀ _ hw0]
  have hℓl (w' : ℂ) (hw' : w' ≠ 0) (h2 : w' ∈ Metric.ball (0 : ℂ) 2) :
      Complex.log (w' / w) + Complex.log w ∈ logs := by
    change ‖Complex.exp _‖ < 2
    rw [hℓe w' hw']
    exact mem_ball_zero_iff.mp h2
  have hℓd : DifferentiableAt ℂ (fun w' => Complex.log (w' / w) + Complex.log w) w := by
    have hdiv : DifferentiableAt ℂ (fun w' : ℂ => w' / w) w := by fun_prop
    have hlog : DifferentiableAt ℂ (fun w' : ℂ => Complex.log (w' / w)) w :=
      hdiv.clog (by simp [div_self hw0])
    exact hlog.add_const _
  have hGd := (hG.differentiableAt (isOpen_logs.mem_nhds (hℓl w hw0 hw.1))).comp w hℓd
  refine (hGd.congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [eventually_ne_nhds hw0, Metric.isOpen_ball.mem_nhds hw.1] with w' h1 h2
  show g w' = G (Complex.log (w' / w) + Complex.log w)
  rw [hg w' h1, per _ _ (hℓl w' h1 h2) (by rw [Complex.exp_log h1, hℓe w' h1])]

/-- Existence of the regular factor. -/
private lemma fill_exists {r : ℝ} {M : Matrix n n ℂ} (square : M * M = 0)
    {p : ℂ → GL n ℂ} {b A : GL n ℂ}
    (hol : ∀ i j, DifferentiableOn ℂ (fun u => (p u).val i j) logs)
    (germ : Matches r M p b A) :
    ∃ Y : ℂ → GL n ℂ, Y 0 = b ∧
      (∀ i j, DiffContOnCl ℂ (fun w => (Y w).val i j) (Metric.ball (0 : ℂ) 1)) ∧
      ∀ u ∈ logs, A * p u = nilExp (angle r u • M) * Y (Complex.exp u) := by
  obtain ⟨W, hWc, hW0, hWe⟩ := germ
  have sq (t : ℂ) : (t • M) * (t • M) = 0 := smul_mul_self_of_square square t
  obtain ⟨F, hF_def⟩ : ∃ F : ℂ → Matrix n n ℂ,
      ∀ u, F u = (1 - angle r u • M) * (A.val * (p u).val) := ⟨_, fun _ => rfl⟩
  have hF : ∀ i j, DifferentiableOn ℂ (fun u => F u i j) logs := by
    intro i j
    simp only [hF_def]
    exact differentiableOn_mul_apply (X := fun u => 1 - angle r u • M)
      (Y := fun u => A.val * (p u).val)
      (fun i j => (differentiable_twist r M i j).differentiableOn)
      (differentiableOn_mul_apply (X := fun _ => A.val) (Y := fun u => (p u).val)
        (fun _ _ => differentiableOn_const _) hol) i j
  obtain ⟨a, ha⟩ : ∃ a : ℝ, ∀ u : ℂ, u.re ≤ a → F u = W (Complex.exp u) := by
    have h : ∀ᶠ u in comap Complex.re atBot, F u = W (Complex.exp u) := by
      filter_upwards [hWe] with u hu
      rw [hF_def, hu, ← mul_assoc, one_sub_mul_one_add (sq _), one_mul]
    obtain ⟨a, ha⟩ := Filter.eventually_atBot.mp (Filter.eventually_comap.mp h)
    exact ⟨a, fun u hu => ha u.re hu u rfl⟩
  have per : ∀ u v, u ∈ logs → Complex.exp v = Complex.exp u → F v = F u :=
    fun u v hu huv => Matrix.ext fun i j =>
      descend (hF i j) (h := fun w => W w i j) (fun w hw => congrFun (congrFun (ha w hw) i) j)
        hu huv
  let Y : ℂ → GL n ℂ := fun w => if w = 0 then b else
    nilExp (-(angle r (Complex.log w) • M)) * (A * p (Complex.log w))
  have hY0 : Y 0 = b := by simp [Y]
  have hYval : ∀ w, w ≠ 0 → (Y w).val = F (Complex.log w) := by
    intro w hw
    simp only [Y, hw, ↓reduceIte]
    rw [Units.val_mul, Units.val_mul, nilExp_val_of_mul_self (by rw [neg_mul_neg]; exact sq _),
      ← sub_eq_add_neg, hF_def]
  refine ⟨Y, hY0, fun i j => diffContOnCl_of_log (hF i j)
    (fun u v hu huv => by rw [per u v hu huv]) (fun w hw => by rw [hYval w hw]) ?_,
    fun u hu => ?_⟩
  · have hWij : ContinuousAt (fun w => W w i j) 0 :=
      (continuous_id.matrix_elem i j).continuousAt.comp hWc
    refine hWij.congr ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (Real.exp_pos a)] with w hw
    rcases eq_or_ne w 0 with rfl | hw0
    · rw [hY0, hW0]
    · have hre : (Complex.log w).re ≤ a := by
        rw [Complex.log_re]
        exact (Real.log_le_iff_le_exp (norm_pos_iff.mpr hw0)).mpr (mem_ball_zero_iff.mp hw).le
      rw [hYval w hw0, ha _ hre, Complex.exp_log hw0]
  · apply Units.ext
    rw [Units.val_mul, Units.val_mul, hYval _ (Complex.exp_ne_zero u),
      per u _ hu (Complex.exp_log (Complex.exp_ne_zero u)), nilExp_val_of_mul_self (sq _), hF_def,
      ← mul_assoc, one_add_mul_one_sub (sq _), one_mul]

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
  exact ⟨fill_exists square hol germ, fun _ hB => matches_unique germ hB⟩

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
