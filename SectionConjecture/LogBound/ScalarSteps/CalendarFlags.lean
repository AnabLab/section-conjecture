import SectionConjecture.LogBound.ScalarSteps.FlagLoops
import OAI.NumberTheory.Transcendence.PadicSchanuel.KummerComparison.ReturnTests
import OAI.NumberTheory.Transcendence.Schanuel.Interpolation.Lifting
import OAI.NumberTheory.Transcendence.Schanuel.Swap.Comparison

/-!
# Horizontal scalar disks on the shared calendar

Trcal 449–495 and pojunction 146–201 compare the full flags before
restriction to the test subgroups. The paired Taylor order uses height
`2 * ρ * k ^ 9` (see `Calendar.tuned`). The fixed ten weight levels per grade in
`Shape.weight` still suffice for uniform shrinking, with the exponent
of the cross block fixed independently of the boundary tolerance.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.ScalarSteps

open OAI.NumberTheory.Transcendence Schanuel MovingFlags Growth
open PadicSchanuel Polylogarithm Matrix Filter Metric Topology

/-- At height `2 * ρ * k ^ 9`, the diagonal weights leave a factor of
`√k` for decay of all off-diagonal entries, uniformly in the full
scalar flag disk (trcal 449–495, trwindow 316–335, pojunction 146–201). -/
theorem eventual_weight_bound (s : Shape) (D : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ k : ℝ in atTop, ∀ A : Matrix s.Wire s.Wire ℂ, s.GradedBounds (2 * ρ * k ^ 9) D A →
      ∀ v w : s.Wire, v ≠ w →
        ‖A v w‖ * k ^ s.weight (10 * D) w * Real.sqrt k ≤ k ^ s.weight (10 * D) v := by
  let c : ℝ := max 1 (2 * ρ)
  have hc : 1 ≤ c := le_max_left _ _
  have hρc : 2 * ρ ≤ c := le_max_right _ _
  filter_upwards [eventually_ge_atTop c, eventually_ge_atTop (Real.log (2 * ρ)),
    eventually_ge_atTop (10 * (c ^ s.R) ^ 4)] with k hck hlog hlarge
  have hk : 1 ≤ k := hc.trans hck
  have hkpos : 0 < k := zero_lt_one.trans_le hk
  let H : ℝ := 2 * ρ * k ^ 9
  have hHpos : 0 < H := by dsimp [H]; positivity
  have hH : H ≤ k ^ 10 := by
    calc
      H ≤ k * k ^ 9 := mul_le_mul_of_nonneg_right (hρc.trans hck) (by positivity)
      _ = k ^ 10 := by rw [← pow_succ']
  have hlogH : Real.log H ≤ 10 * k := by
    dsimp [H]
    rw [Real.log_mul (by positivity) (pow_ne_zero _ hkpos.ne'), Real.log_pow]
    norm_num
    linarith [Real.log_le_self hkpos.le]
  have hroot : Real.sqrt (Real.sqrt (Real.log H)) * c ^ s.R ≤ Real.sqrt k := by
    apply (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hlogH))
      (pow_nonneg (zero_le_one.trans hc) _)).trans
    have hfour (x : ℝ) (hx : 0 ≤ x) : (Real.sqrt x) ^ 4 = x ^ 2 := by
      calc
        (Real.sqrt x) ^ 4 = ((Real.sqrt x) ^ 2) ^ 2 := by rw [← pow_mul]
        _ = x ^ 2 := by rw [Real.sq_sqrt hx]
    apply (pow_le_pow_iff_left₀ (by positivity) (Real.sqrt_nonneg k)
      (by decide : (4 : ℕ) ≠ 0)).mp
    rw [mul_pow, hfour _ (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity), hfour k hkpos.le]
    calc
      (10 * k) * (c ^ s.R) ^ 4 = (10 * (c ^ s.R) ^ 4) * k := by ring
      _ ≤ k * k := mul_le_mul_of_nonneg_right hlarge hkpos.le
      _ = k ^ 2 := by rw [pow_two]
  intro A hA v w hne
  change s.GradedBounds H D A at hA
  rcases eq_or_ne (A v w) 0 with hz | hnz
  · rw [hz, norm_zero, zero_mul, zero_mul]
    positivity
  have hgrade := hA.raises hne hnz
  by_cases hs : v.isLeft = w.isLeft
  · let d := s.grade v - s.grade w
    have hd : d ≤ s.R := (Nat.sub_le ..).trans (s.grade_le v)
    have hcoeff : (2 * ρ) ^ d ≤ c ^ s.R :=
      (pow_le_pow_left₀ (by positivity) hρc _).trans (pow_le_pow_right₀ hc hd)
    have hent : ‖A v w‖ ≤ k ^ (9 * d) * Real.sqrt k := by
      calc
        ‖A v w‖ ≤ Real.sqrt (Real.sqrt (Real.log H)) * H ^ d := hA.same v w hs
        _ = k ^ (9 * d) * (Real.sqrt (Real.sqrt (Real.log H)) * (2 * ρ) ^ d) := by
          dsimp [H]
          rw [mul_pow, pow_mul]
          ring
        _ ≤ k ^ (9 * d) * Real.sqrt k :=
          mul_le_mul_of_nonneg_left
            ((mul_le_mul_of_nonneg_left hcoeff (Real.sqrt_nonneg _)).trans hroot) (by positivity)
    have hgap : 9 * d + s.weight (10 * D) w + 1 ≤ s.weight (10 * D) v := by
      dsimp [d]
      rcases v with v | v <;> rcases w with w | w <;> try contradiction
      all_goals simp only [Shape.weight_inl, Shape.weight_inr]; omega
    calc
      _ ≤ (k ^ (9 * d) * Real.sqrt k) * k ^ s.weight (10 * D) w * Real.sqrt k := by gcongr
      _ = (k ^ (9 * d) * k ^ s.weight (10 * D) w) * (Real.sqrt k) ^ 2 := by ring
      _ = k ^ (9 * d + s.weight (10 * D) w + 1) := by
        rw [Real.sq_sqrt hkpos.le, pow_succ, pow_add]
      _ ≤ k ^ s.weight (10 * D) v := pow_le_pow_right₀ hk hgap
  · have hent : ‖A v w‖ ≤ k ^ (10 * D) := by
      rw [pow_mul]
      exact (hA.bound v w).trans (pow_le_pow_left₀ hHpos.le hH D)
    have hgap : 10 * D + s.weight (10 * D) w + 1 ≤ s.weight (10 * D) v := by
      rcases v with v | v <;> rcases w with w | w <;> try contradiction
      · simp only [Shape.weight_inl, Shape.weight_inr]
        omega
      · exact (hnz (hA.bot ..)).elim
    have hsqrt : Real.sqrt k ≤ k := Real.sqrt_le_self_iff.mpr (Or.inr hk)
    calc
      _ ≤ k ^ (10 * D) * k ^ s.weight (10 * D) w * k := by gcongr
      _ = k ^ (10 * D + s.weight (10 * D) w + 1) := by rw [pow_succ, pow_add]
      _ ≤ k ^ s.weight (10 * D) v := pow_le_pow_right₀ hk hgap

variable {ι : Type} {s : Shape} {D : ℕ} {ρ : ℝ}

open scoped Matrix.Norms.Operator

private theorem horizontal_beam {I : Type} [Fintype I] [DecidableEq I]
    {grade : I → ℤ} {g : ℂ → Matrix I I ℂ} (h : Interpolation.Horizontal grade g)
    (w : I → ℕ) (u : ℂˣ) :
    Interpolation.Horizontal grade (fun z => g z * (beam w u).val) := by
  refine ⟨h.hol.mul analyticOnNhd_const, fun z hz => ?_⟩
  erw [deriv_mul_const (h.hol z hz).differentiableAt, Matrix.mul_inv_rev,
    ← Matrix.coe_units_inv (beam w u), ← map_inv, Matrix.mul_assoc,
    ← Matrix.mul_assoc (g z)⁻¹]
  intro a b hab
  have hs : ((g z)⁻¹ * deriv g z) a b = 0 := h.step z hz hab
  rw [beam_val, beam_val, diagonal_mul, mul_diagonal]
  erw [hs, zero_mul, mul_zero]

private def dialUnit (k : ℝ) (hk : 0 < k) : ℂˣ :=
  Units.mk0 k (Complex.ofReal_ne_zero.mpr hk.ne')

private def rescale (D : ℕ) {k : ℝ} (hk : 0 < k) (g : GL s.Wire ℂ) : GL s.Wire ℂ :=
  let B := beam (s.weight (10 * D)) (dialUnit k hk)
  B⁻¹ * g * B

private theorem rescale_horizontal {k : ℝ} (hk : 0 < k) (D : ℕ) {g : ℂ → GL s.Wire ℂ}
    (h : Interpolation.Horizontal (fun j => (s.grade j : ℤ)) (fun z => (g z).val)) :
    Interpolation.Horizontal (fun j => (s.grade j : ℤ))
      (fun z => (rescale D hk (g z)).val) :=
  horizontal_beam (h.left ((beam (s.weight (10 * D)) (dialUnit k hk))⁻¹).isUnit) _ _

private theorem rescale_entry {k : ℝ} (hk : 0 < k) {g : GL s.Wire ℂ}
    (diag : ∀ j, g.val j j = 1)
    (bound : ∀ v w : s.Wire, v ≠ w →
      ‖g.val v w‖ * k ^ s.weight (10 * D) w * Real.sqrt k ≤ k ^ s.weight (10 * D) v)
    (v w : s.Wire) :
    dist ((rescale D hk g).val v w) ((1 : Matrix s.Wire s.Wire ℂ) v w) ≤ (Real.sqrt k)⁻¹ := by
  have formula : (rescale D hk g).val v w =
      (k : ℂ)⁻¹ ^ s.weight (10 * D) v * g.val v w * (k : ℂ) ^ s.weight (10 * D) w := by
    simp only [rescale, Units.val_mul, ← map_inv, beam_val, mul_diagonal, diagonal_mul,
      Units.val_inv_eq_inv_val]
    rfl
  rw [formula]
  rcases eq_or_ne v w with rfl | h
  · rw [diag, one_apply_eq, mul_one, inv_pow,
      inv_mul_cancel₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hk.ne')), dist_self]
    positivity
  rw [one_apply_ne h, dist_zero_right, norm_mul, norm_mul, norm_pow, norm_pow, norm_inv,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk, inv_pow, mul_assoc,
    inv_mul_le_iff₀ (by positivity), ← div_eq_mul_inv, le_div_iff₀ (Real.sqrt_pos.mpr hk)]
  exact bound v w h

variable {u : Ultrafilter ι} {K S : LogScale u} {N : ℕ}

private theorem rescale_shrinks (hρ : 0 < ρ) (hk : ∀ i, 0 < K.height i)
    {g : ι → ℂ → GL s.Wire ℂ}
    (h : ∀ᶠ i in u, Interpolation.Horizontal (fun j => (s.grade j : ℤ))
      (fun z => (g i z).val))
    (fit : ∀ᶠ i in u, ∀ z ∈ closedBall (0 : ℂ) 1,
      s.GradedGLBounds (2 * ρ * K.height i ^ 9) D (g i z)) :
    Interpolation.ShrinkingDisk u (fun j => (s.grade j : ℤ))
      (fun i z => (rescale D (hk i) (g i z)).val) := by
  refine ⟨h.mono fun i hi => rescale_horizontal (hk i) D hi, fun ε he => ?_⟩
  apply MeasurementData.uniform_map
  intro z hz
  have limit : Tendsto (fun i => (rescale D (hk i) (g i (z i))).val) u (𝓝 1) := by
    refine tendsto_pi_nhds.mpr fun v => tendsto_pi_nhds.mpr fun w => ?_
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_
      (Real.tendsto_sqrt_atTop.comp K.grows).inv_tendsto_atTop
    filter_upwards [fit, hz, K.grows.eventually (eventual_weight_bound s D hρ)] with i hi hzi hb
    have hg := (hi _ hzi).val
    exact rescale_entry (hk i) hg.diag (hb _ hg) v w
  exact (tendsto_iff_norm_sub_tendsto_zero.mp limit).eventually (ge_mem_nhds he)

/-- With the physical height from the paired calendar, every bounded horizontal
family has interpolable profiles, simultaneously at all moving points of the
disk. The ten weight levels per grade are those of `Shape.weight`. -/
theorem calendar_interpolable (hρ : 0 < ρ) (hk : ∀ i, 0 < K.height i)
    (hs : IntermediateScale K S) (d : WeightScale K) (room : 10 * D + 10 * s.R ≤ N)
    {g : ι → ℂ → GL s.Wire ℂ}
    (h : ∀ᶠ i in u, Interpolation.Horizontal (fun j => (s.grade j : ℤ))
      (fun z => (g i z).val))
    (fit : ∀ᶠ i in u, ∀ z ∈ closedBall (0 : ℂ) 1,
      s.GradedGLBounds (2 * ρ * K.height i ^ 9) D (g i z)) :
    Interpolable d S N (fun z => s.series (10 * D) u (fun i => g i (z i))) := by
  let b : HorizontalDisc u s.Wire := ⟨s.grade, fun i z => rescale D (hk i) (g i z),
    rescale_shrinks hρ hk h fit⟩
  have hw (v) : s.weight (10 * D) v ≤ N := (s.weight_le _ v).trans room
  have hg (v) : s.grade v ≤ N := (s.grade_le_weight (10 * D) v).trans (hw v)
  refine Interpolable.swing (d := K.dial) ?_ d
  refine coincidentProfile_interpolable hs hw hg _ b rfl 1 .one fun z => ?_
  have hd : unitGerm u (fun i => dialUnit _ (hk i)) = K.dial.base := Units.ext rfl
  rw [one_mul]
  change _ = linearGerm u (fun i => rescale D (hk i) (g i (z i)))
  simp only [rescale, linearGerm_mul, linearGerm_inv, linearGerm_beam, hd]
  rfl

/-- The constant disk gives the weight and growth bounds for each measured
endpoint, without requiring the endpoint to lie on a particular excursion. -/
theorem calendar_tame (hρ : 0 < ρ) (hk : ∀ i, 0 < K.height i)
    (hs : IntermediateScale K S) (d : WeightScale K) (room : 10 * D + 10 * s.R ≤ N)
    {x : ι → GL s.Wire ℂ}
    (hx : ∀ᶠ i in u, s.GradedGLBounds (2 * ρ * K.height i ^ 9) D (x i)) :
    (s.series (10 * D) u x).ScaledTame d S N := by
  refine (calendar_interpolable (g := fun i _ => x i) hρ hk hs d room ?_
    (hx.mono fun _ hi _ _ => hi)).tame (still _)
  refine .of_forall fun i => ⟨analyticOnNhd_const, fun z _ => ?_⟩
  erw [deriv_const z (x i).val, Matrix.mul_zero]
  exact ShiftHomog.zero

section

variable [StateSpace.Facts] {B : ScaledFamily ι} {K S : LogScale B.U} {R : ℕ} {η : ℝ}
    (F : Measurement B K S N R η)

omit [StateSpace.Facts] in
private theorem quasi_dual (M : ι → GL s.Wire ℤ) :
    B.QuasiAdditiveEquiv (fun i => ComplexDigits.iDual (screen K R i) (M i)) := by
  let e (i : ι) : ComplexDigits (screen K R i) s.Wire ≃+ ComplexDigits (screen K R i) s.Wire :=
    { toEquiv := ComplexDigits.iDual _ (M i)
      map_add' := (ComplexDigits.iAct _ (M i)⁻¹.valᵀ).map_add }
  exact .addEquiv e

/-- Use a separate error exponent at a change of frame. Its ratio to
the base height must tend to infinity. In particular the junctions of
pojunction 172–191 need not have the height of the Taylor disks. -/
theorem calendar_relabel_of_rate (hρ : 0 < ρ) (hk : ∀ i, 0 < K.height i)
    (room : 10 * D + 10 * s.R ≤ N)
    {x y : ι → GL s.Wire ℂ}
    (hx : ∀ᶠ i in B.U, s.GradedGLBounds (2 * ρ * K.height i ^ 9) D (x i))
    (hy : ∀ᶠ i in B.U, s.GradedGLBounds (2 * ρ * K.height i ^ 9) D (y i))
    (M : ι → GL s.Wire ℤ) {H : ι → ℝ}
    (grow : Tendsto (fun i => H i / K.height i) B.U atTop)
    (close : ∀ᶠ i in B.U, s.Close (H i)
      (GeneralLinearGroup.map (Int.castRingHom ℂ) (M i) * x i) (y i)) :
    F.x (s.series (10 * D) B.U y) =
      LimitState.relabel (fun i => ComplexDigits.iDual (screen K R i) (M i))
        (F.x (s.series (10 * D) B.U x)) := by
  have tx := calendar_tame hρ hk F.midscale K.dial room hx
  have ty := calendar_tame hρ hk F.midscale K.dial room hy
  let m := fun i => (M i).val
  have err : K.All .tiny ((matrixGerm B.U m).map (glow B.U) * (linearGerm B.U x).val -
      (linearGerm B.U y).val) := by
    have e : (matrixGerm B.U m).map (glow B.U) =
        matrixGerm B.U (fun i => (m i).map (Int.castRingHom ℂ)) := rfl
    rw [e, linearGerm_val, linearGerm_val, ← matrixGerm_mul]
    intro a b
    apply (K.tiny_seqGerm (fun i =>
      ((GeneralLinearGroup.map (Int.castRingHom ℂ) (M i) * x i).val a b - (y i).val a b))).mpr
    intro c _
    filter_upwards [close, grow.eventually (eventually_ge_atTop c)] with i hi hc
    rw [← dist_eq_norm_sub]
    refine (hi a b).trans (Real.exp_le_exp.mpr ?_)
    rw [neg_mul, neg_le_neg_iff]
    exact (le_div_iff₀ (hk i)).mp hc
  have arrow := coincidentProfile_arrow (k := s.grade) (M := matrixGerm B.U m)
    (g := linearGerm B.U x) (h := linearGerm B.U y)
    F.midscale tx.dorm ty.dorm err
  have hp := quasi_dual (B := B) (K := K) (R := R) M
  have len : (F.x (s.series (10 * D) B.U y)).length =
      (F.x (s.series (10 * D) B.U x)).length := by
    rw [F.lengthDial ty, F.lengthDial tx]
    rfl
  have eq := LimitState.relabel_eq_of_length hp.symm
    (F.arrowDial (M := m) tx ty arrow) len.le
  exact (LimitState.relabel_symm_cancel' hp _).symm.trans (congrArg _ eq)

/-- An integral change of the full flag acts on the measured register by
the dual permutation, even with an exponentially small error after the
change. The identity change thus handles the two endpoint tests as well. -/
theorem calendar_relabel (hρ : 0 < ρ) (hk : ∀ i, 0 < K.height i)
    (room : 10 * D + 10 * s.R ≤ N)
    {x y : ι → GL s.Wire ℂ}
    (hx : ∀ᶠ i in B.U, s.GradedGLBounds (2 * ρ * K.height i ^ 9) D (x i))
    (hy : ∀ᶠ i in B.U, s.GradedGLBounds (2 * ρ * K.height i ^ 9) D (y i))
    (M : ι → GL s.Wire ℤ)
    (close : ∀ᶠ i in B.U, s.Close (2 * ρ * K.height i ^ 9)
      (GeneralLinearGroup.map (Int.castRingHom ℂ) (M i) * x i) (y i)) :
    F.x (s.series (10 * D) B.U y) =
      LimitState.relabel (fun i => ComplexDigits.iDual (screen K R i) (M i))
        (F.x (s.series (10 * D) B.U x)) := by
  refine calendar_relabel_of_rate F hρ hk room hx hy M ?_ close
  have grow := ((tendsto_pow_atTop (by decide : (8 : ℕ) ≠ 0)).comp K.grows).const_mul_atTop
    (show 0 < 2 * ρ by positivity)
  refine grow.congr' (.of_forall fun i => ?_)
  rw [eq_div_iff (hk i).ne', pow_succ, ← mul_assoc]
  rfl

open Circuit CAT

/-- A single family of capped holomorphic disks works for all the endpoint
tests. For any measured endpoint and any representative, the distance bound
is eventual **uniformly** over the disk points and the integral changes of
frame there. In particular a boundary label may be chosen after the point.
See trcal 449–475 and pojunction 163–201. -/
theorem calendar_disk (hρ : 0 < ρ) (hk : ∀ i, 0 < K.height i)
    (room : 10 * D + 10 * s.R ≤ N) {g : ι → ℂ → GL s.Wire ℂ}
    (h : ∀ᶠ i in B.U, Interpolation.Horizontal (fun j => (s.grade j : ℤ))
      (fun z => (g i z).val))
    (fit : ∀ᶠ i in B.U, ∀ z ∈ closedBall (0 : ℂ) 1,
      s.GradedGLBounds (2 * ρ * K.height i ^ 9) D (g i z)) :
    ∃ p : ∀ i, ℂ → B.arena i (ComplexDigits (screen K R i) s.Wire),
      (∀ i, WHolo (p i) (closedBall 0 1)) ∧
      (∀ i z, z ∈ closedBall (0 : ℂ) 1 → StateSpace.Caps 0 1 (p i z)) ∧
      (∀ z : DiscPoints ι, StateFamily.Represents (fun i => p i (z i))
        (F.x (s.series (10 * D) B.U (fun i => g i (z i))))) ∧
      ∀ x : ι → GL s.Wire ℂ,
        (∀ᶠ i in B.U, s.GradedGLBounds (2 * ρ * K.height i ^ 9) D (x i)) →
        ∀ v : StateFamily B (fun i => ComplexDigits (screen K R i) s.Wire),
          v.Represents (F.x (s.series (10 * D) B.U x)) → ∀ ε : ℝ, 0 < ε →
          ∀ᶠ i in B.U, ∀ z ∈ closedBall (0 : ℂ) 1, ∀ M : GL s.Wire ℤ,
            s.Close (2 * ρ * K.height i ^ 9)
              (GeneralLinearGroup.map (Int.castRingHom ℂ) M * x i) (g i z) →
            √(B.weight i) * dist (run (ComplexDigits.iDual (screen K R i) M) (v i))
              (p i z) < ε := by
  obtain ⟨p, hol, cap, rep⟩ :=
    F.disc (calendar_interpolable hρ hk F.midscale K.dial room h fit)
  refine ⟨p, hol, cap, rep, ?_⟩
  intro x hx v hv ε he
  have uniform : ∀ᶠ i in B.U, ∀ a : ClosedUnitDisc × GL s.Wire ℤ,
      s.Close (2 * ρ * K.height i ^ 9)
        (GeneralLinearGroup.map (Int.castRingHom ℂ) a.2 * x i) (g i a.1) →
      √(B.weight i) * dist (run (ComplexDigits.iDual (screen K R i) a.2) (v i))
        (p i a.1) < ε := by
    apply MeasurementData.uniform_map
    intro a ha
    let z : DiscPoints ι := fun i => (a i).1
    let M := fun i => (a i).2
    have hg := fit.mono fun i hi => hi (z i) (z i).property
    have eq := calendar_relabel F hρ hk room hx hg M ha
    have hr := rep z
    dsimp only at hr
    rw [eq] at hr
    have ht := hv.tendsto_carry_cost (quasi_dual (B := B) (K := K) (R := R) M) hr 0
    simp only [zero_mul, add_zero] at ht
    exact ht.eventually (gt_mem_nhds he)
  exact uniform.mono fun i hi z hz M => hi (⟨z, hz⟩, M)

end

end SectionConjecture.LogBound.ScalarSteps
