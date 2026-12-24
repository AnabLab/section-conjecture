import SectionConjecture.Phase2.NodeParts
import SectionConjecture.Phase2.RootOfSplit
import Mathlib.Analysis.Normed.Unbundled.SmoothingSeminorm

/-!
# A power-multiplicative ultrametric norm on the collar completion

A norm given by valuation bounds on a set of rank-one points is ultrametric and
power-multiplicative up to a factor `p`. On a completion, the smoothing of the largest
nonarchimedean seminorm below it is an equivalent complete ultrametric power-multiplicative
norm with `‖1‖ = 1`.
-/

namespace SectionConjecture.Phase2

open Filter Topology

section Hull

variable {A : Type} [NormedCommRing A]

/-- The bounds `r` such that `y` is a finite sum of elements of norm at most `r`. -/
def sumBounds (y : A) : Set ℝ :=
  {r | 0 ≤ r ∧ ∃ (n : ℕ) (a : Fin n → A), ∑ i, a i = y ∧ ∀ i, ‖a i‖ ≤ r}

theorem norm_mem_sumBounds (y : A) : ‖y‖ ∈ sumBounds y :=
  ⟨norm_nonneg y, 1, fun _ ↦ y, by simp, fun _ ↦ le_rfl⟩

theorem sumBounds_bddBelow (y : A) : BddBelow (sumBounds y) := ⟨0, fun _ h ↦ h.1⟩

theorem mem_sumBounds_of_le {y : A} {r s : ℝ} (hr : r ∈ sumBounds y) (h : r ≤ s) :
    s ∈ sumBounds y := by
  obtain ⟨hr0, n, a, ha, hb⟩ := hr
  exact ⟨hr0.trans h, n, a, ha, fun i ↦ (hb i).trans h⟩

theorem add_mem_sumBounds {x y : A} {r s : ℝ} (hr : r ∈ sumBounds x) (hs : s ∈ sumBounds y) :
    max r s ∈ sumBounds (x + y) := by
  obtain ⟨hr0, n, a, rfl, ha⟩ := hr
  obtain ⟨hs0, m, b, rfl, hb⟩ := hs
  refine ⟨hr0.trans (le_max_left _ _), n + m, Fin.append a b, by simp [Fin.sum_univ_add], ?_⟩
  intro i
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
  · simpa using (ha j).trans (le_max_left _ _)
  · simpa using (hb j).trans (le_max_right _ _)

theorem mul_mem_sumBounds {x y : A} {r s : ℝ} (hr : r ∈ sumBounds x) (hs : s ∈ sumBounds y) :
    r * s ∈ sumBounds (x * y) := by
  obtain ⟨hr0, n, a, rfl, ha⟩ := hr
  obtain ⟨hs0, m, b, rfl, hb⟩ := hs
  refine ⟨mul_nonneg hr0 hs0, n * m,
    fun k ↦ a (finProdFinEquiv.symm k).1 * b (finProdFinEquiv.symm k).2, ?_, fun k ↦ ?_⟩
  · rw [Fintype.sum_equiv finProdFinEquiv.symm _ (fun ij : Fin n × Fin m ↦ a ij.1 * b ij.2)
      (fun _ ↦ rfl), Fintype.sum_prod_type, Finset.sum_mul_sum]
  · exact (norm_mul_le _ _).trans (mul_le_mul (ha _) (hb _) (norm_nonneg _) hr0)

theorem neg_mem_sumBounds {x : A} {r : ℝ} (hr : r ∈ sumBounds x) : r ∈ sumBounds (-x) := by
  obtain ⟨hr0, n, a, rfl, ha⟩ := hr
  exact ⟨hr0, n, fun i ↦ -a i, by simp, fun i ↦ by simpa using ha i⟩

theorem sInf_add_mem_sumBounds (y : A) {ε : ℝ} (hε : 0 < ε) :
    sInf (sumBounds y) + ε ∈ sumBounds y := by
  obtain ⟨r, hr, hlt⟩ := exists_lt_of_csInf_lt ⟨_, norm_mem_sumBounds y⟩
    (lt_add_of_pos_right (sInf (sumBounds y)) hε)
  exact mem_sumBounds_of_le hr hlt.le

theorem sInf_sumBounds_nonneg (y : A) : 0 ≤ sInf (sumBounds y) :=
  le_csInf ⟨_, norm_mem_sumBounds y⟩ fun _ h ↦ h.1

theorem sInf_sumBounds_add_le (x y : A) :
    sInf (sumBounds (x + y)) ≤ max (sInf (sumBounds x)) (sInf (sumBounds y)) := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  refine (csInf_le (sumBounds_bddBelow _) (add_mem_sumBounds (sInf_add_mem_sumBounds x hε)
    (sInf_add_mem_sumBounds y hε))).trans ?_
  rw [max_add_add_right]

theorem sInf_sumBounds_mul_le (x y : A) :
    sInf (sumBounds (x * y)) ≤ sInf (sumBounds x) * sInf (sumBounds y) := by
  have ht : Tendsto (fun ε : ℝ ↦ (sInf (sumBounds x) + ε) * (sInf (sumBounds y) + ε))
      (𝓝[>] 0) (𝓝 (sInf (sumBounds x) * sInf (sumBounds y))) := by
    have hc : Continuous fun ε : ℝ ↦ (sInf (sumBounds x) + ε) * (sInf (sumBounds y) + ε) := by
      fun_prop
    exact (hc.tendsto' 0 _ (by simp)).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact csInf_le (sumBounds_bddBelow _)
    (mul_mem_sumBounds (sInf_add_mem_sumBounds x hε) (sInf_add_mem_sumBounds y hε))

variable (A) in
/-- The largest nonarchimedean seminorm below the norm: the infimum of the bounds `r` such
that `y` is a finite sum of elements of norm at most `r`. -/
noncomputable def sumHull : RingSeminorm A where
  toFun y := sInf (sumBounds y)
  map_zero' := le_antisymm
    (csInf_le (sumBounds_bddBelow _) ⟨le_rfl, 0, Fin.elim0, by simp, fun i ↦ i.elim0⟩)
    (sInf_sumBounds_nonneg 0)
  add_le' x y := (sInf_sumBounds_add_le x y).trans
    (max_le_add_of_nonneg (sInf_sumBounds_nonneg x) (sInf_sumBounds_nonneg y))
  neg' x := by
    have h (z : A) : sInf (sumBounds (-z)) ≤ sInf (sumBounds z) :=
      le_csInf ⟨_, norm_mem_sumBounds z⟩ fun r hr ↦
        csInf_le (sumBounds_bddBelow _) (neg_mem_sumBounds hr)
    exact le_antisymm (h x) (by simpa using h (-x))
  mul_le' := sInf_sumBounds_mul_le

theorem sumHull_apply (y : A) : sumHull A y = sInf (sumBounds y) := rfl

theorem sumHull_le_norm (y : A) : sumHull A y ≤ ‖y‖ :=
  csInf_le (sumBounds_bddBelow _) (norm_mem_sumBounds y)

theorem isNonarchimedean_sumHull : IsNonarchimedean (sumHull A) := sInf_sumBounds_add_le

/-- If the norm is ultrametric up to the factor `P` on finite sums, it is at most `P` times
its nonarchimedean hull. -/
theorem norm_le_mul_sumHull {P : ℝ} (hP : 0 < P)
    (hsum : ∀ (n : ℕ) (a : Fin n → A) (r : ℝ), 0 ≤ r → (∀ i, ‖a i‖ ≤ r) → ‖∑ i, a i‖ ≤ P * r)
    (y : A) : ‖y‖ ≤ P * sumHull A y := by
  rw [← div_le_iff₀' hP]
  refine le_csInf ⟨_, norm_mem_sumBounds y⟩ fun r ⟨hr0, n, a, ha, hb⟩ ↦ ?_
  rw [div_le_iff₀' hP, ← ha]
  exact hsum n a r hr0 hb

end Hull

section Renorm

/-- A commutative ring with the norm `N`. -/
def WithRingNorm {R : Type} [CommRing R] (_N : RingNorm R) : Type := R

noncomputable instance {R : Type} [CommRing R] (N : RingNorm R) :
    NormedCommRing (WithRingNorm N) :=
  { (N.toNormedRing : NormedRing R) with mul_comm := mul_comm (G := R) }

/-- The identity of `R`, as a ring isomorphism onto `WithRingNorm N`. -/
def WithRingNorm.equiv {R : Type} [CommRing R] (N : RingNorm R) : R ≃+* WithRingNorm N where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

theorem WithRingNorm.norm_equiv {R : Type} [CommRing R] (N : RingNorm R) (x : R) :
    ‖WithRingNorm.equiv N x‖ = N x := rfl

/-- A ring norm equivalent to the norm of a complete normed ring is complete. -/
theorem WithRingNorm.completeSpace {R : Type} [NormedCommRing R] [CompleteSpace R]
    (N : RingNorm R) {C : ℝ} (hC : 0 ≤ C) (hle : ∀ y, N y ≤ ‖y‖) (hge : ∀ y, ‖y‖ ≤ C * N y) :
    CompleteSpace (WithRingNorm N) := by
  let g : WithRingNorm N → R := fun x ↦ x
  let h : R → WithRingNorm N := fun x ↦ x
  have hg : LipschitzWith ⟨C, hC⟩ g := LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm]
    exact hge (x - y)
  have hh : LipschitzWith 1 h := LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
    exact hle (x - y)
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete (hg.uniformContinuous.comp_cauchySeq hu)
  exact ⟨h a, (hh.continuous.tendsto a).comp ha⟩

variable {A : Type} [NormedCommRing A]

/-- A norm that is ultrametric up to the factor `P` on finite sums, and whose powers grow at
least like those of `‖y‖ / P`, is equivalent to a complete power-multiplicative ultrametric
norm with `N 1 = 1`: the smoothing of its nonarchimedean hull. -/
theorem exists_powMul_ringNorm [Nontrivial A] [CompleteSpace A] {P : ℝ} (hP : 1 ≤ P)
    (h1 : ‖(1 : A)‖ ≤ 1)
    (hsum : ∀ (n : ℕ) (a : Fin n → A) (r : ℝ), 0 ≤ r → (∀ i, ‖a i‖ ≤ r) → ‖∑ i, a i‖ ≤ P * r)
    (hpow : ∀ (y : A) (n : ℕ), 0 < n → (‖y‖ / P) ^ n ≤ ‖y ^ n‖) :
    ∃ N : RingNorm A, IsNonarchimedean N ∧ IsPowMul N ∧ N 1 = 1 ∧ (∀ y, N y ≤ ‖y‖) ∧
      CompleteSpace (WithRingNorm N) := by
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  have hμ1 : sumHull A 1 ≤ 1 := (sumHull_le_norm 1).trans h1
  let ρ := smoothingSeminorm (sumHull A) hμ1 isNonarchimedean_sumHull
  have hρ (y : A) : ρ y = smoothingFun (sumHull A) y := rfl
  have hlow (y : A) : ‖y‖ / P ^ 2 ≤ ρ y := by
    rw [hρ]
    refine le_ciInf fun n ↦ ?_
    have hn : (n : ℕ) ≠ 0 := n.ne_zero
    have h0 : 0 ≤ ‖y‖ / P ^ 2 := by positivity
    have key : (‖y‖ / P ^ 2) ^ (n : ℕ) ≤ sumHull A (y ^ (n : ℕ)) := by
      have h2 := norm_le_mul_sumHull hP0 hsum (y ^ (n : ℕ))
      have h3 := hpow y n n.pos
      calc (‖y‖ / P ^ 2) ^ (n : ℕ) = (‖y‖ / P) ^ (n : ℕ) / P ^ (n : ℕ) := by
            rw [sq, ← div_div, div_pow]
        _ ≤ (‖y‖ / P) ^ (n : ℕ) / P :=
            div_le_div_of_nonneg_left (by positivity) hP0 (le_self_pow₀ hP hn)
        _ ≤ ‖y ^ (n : ℕ)‖ / P := by gcongr
        _ ≤ sumHull A (y ^ (n : ℕ)) := by
            rw [div_le_iff₀ hP0]
            linarith
    calc ‖y‖ / P ^ 2 = ((‖y‖ / P ^ 2) ^ (n : ℕ)) ^ ((n : ℕ) : ℝ)⁻¹ :=
          (Real.pow_rpow_inv_natCast h0 hn).symm
      _ ≤ sumHull A (y ^ (n : ℕ)) ^ (1 / ((n : ℕ) : ℝ)) := by
          rw [one_div]
          exact Real.rpow_le_rpow (by positivity) key (by positivity)
  let N : RingNorm A :=
    { ρ with
      eq_zero_of_map_eq_zero' := fun y hy ↦ by
        have := hlow y
        rw [show ρ y = 0 from hy] at this
        exact norm_le_zero_iff.mp (by
          have : ‖y‖ / P ^ 2 ≤ 0 := this
          rwa [div_le_iff₀ (by positivity), zero_mul] at this) }
  have hN (y : A) : N y = smoothingFun (sumHull A) y := rfl
  have hpm : IsPowMul N := by
    intro y n hn
    rw [hN, hN]
    exact isPowMul_smoothingFun (sumHull A) hμ1 y hn
  have hle (y : A) : N y ≤ ‖y‖ :=
    (smoothingFun_le_self (sumHull A) y).trans (sumHull_le_norm y)
  have hone : N 1 = 1 := by
    have hpos : 0 < N 1 := lt_of_le_of_ne (apply_nonneg N 1)
      fun h ↦ one_ne_zero ((map_eq_zero_iff_eq_zero N).mp h.symm)
    have h2 := hpm 1 (n := 2) (by norm_num)
    rw [one_pow, sq] at h2
    nlinarith
  refine ⟨N, fun x y ↦ isNonarchimedean_smoothingFun (sumHull A) hμ1 isNonarchimedean_sumHull
    x y, hpm, hone, hle, WithRingNorm.completeSpace N (C := P ^ 2) (by positivity) hle
    fun y ↦ ?_⟩
  have := hlow y
  rw [div_le_iff₀ (by positivity)] at this
  calc ‖y‖ ≤ ρ y * P ^ 2 := this
    _ = P ^ 2 * N y := mul_comm _ _

/-- An element at distance less than one from `1` in a complete ultrametric normed ring with
`‖1‖ = 1` has an inverse of norm at most one. -/
theorem norm_oneSub_inv_le_one {B : Type} [NormedCommRing B] [NormOneClass B]
    [IsUltrametricDist B] [CompleteSpace B] (z : B) (hz : ‖z‖ < 1) :
    ‖((Units.oneSub z hz)⁻¹ : Bˣ).val‖ ≤ 1 := by
  set V : B := ((Units.oneSub z hz)⁻¹ : Bˣ).val
  have hV : V = 1 + z * V := by
    have : (1 - z) * V = 1 := by
      rw [← Units.val_oneSub z hz]
      exact Units.mul_inv _
    linear_combination this
  by_contra hlt
  push Not at hlt
  have h := IsUltrametricDist.norm_add_le_max (1 : B) (z * V)
  rw [← hV, norm_one] at h
  rcases le_max_iff.mp h with h | h
  · exact absurd h (not_le.mpr hlt)
  · have : ‖z * V‖ < ‖V‖ := (norm_mul_le z V).trans_lt
      (by nlinarith [norm_nonneg z])
    linarith

/-- In a complete ultrametric normed ring with `‖1‖ = 1`, if `T * T'` is within distance one
of `1` and `x * T' ^ ℓ - (T * T') ^ ℓ` has norm less than one, then `x` is an `ℓ`-th power of
the unit `T` times an element within distance one of `1`. -/
theorem exists_pow_mul_principal {B : Type} [NormedCommRing B] [NormOneClass B]
    [IsUltrametricDist B] [CompleteSpace B] (ℓ : ℕ) {x T T' : B} (hz : ‖1 - T * T'‖ < 1)
    (hw : ‖x * T' ^ ℓ - (T * T') ^ ℓ‖ < 1) :
    ∃ (U : Bˣ) (u : B), (U : B) = T ∧ ‖u - 1‖ < 1 ∧ x = ((U ^ ℓ : Bˣ) : B) * u := by
  set z := 1 - T * T'
  set W : Bˣ := Units.oneSub z hz
  have hW : (W : B) = T * T' := by simp [W, z]
  have hT : T * (T' * ((W⁻¹ : Bˣ) : B)) = 1 := by
    rw [← mul_assoc, ← hW, Units.mul_inv]
  let U : Bˣ := Units.mkOfMulEqOne T (T' * ((W⁻¹ : Bˣ) : B)) hT
  have hUinv : ((U⁻¹ : Bˣ) : B) = T' * ((W⁻¹ : Bˣ) : B) := rfl
  refine ⟨U, x * ((U⁻¹ ^ ℓ : Bˣ) : B), rfl, ?_, ?_⟩
  · have hid : x * ((U⁻¹ ^ ℓ : Bˣ) : B) - 1 =
        (x * T' ^ ℓ - (T * T') ^ ℓ) * ((W⁻¹ : Bˣ) : B) ^ ℓ := by
      have hWW : (W : B) * ((W⁻¹ : Bˣ) : B) = 1 := Units.mul_inv W
      rw [Units.val_pow_eq_pow_val, hUinv, mul_pow, sub_mul, ← hW, ← mul_pow (W : B), hWW,
        one_pow, mul_assoc]
    rw [hid]
    calc ‖(x * T' ^ ℓ - (T * T') ^ ℓ) * ((W⁻¹ : Bˣ) : B) ^ ℓ‖
        ≤ ‖x * T' ^ ℓ - (T * T') ^ ℓ‖ * ‖((W⁻¹ : Bˣ) : B)‖ ^ ℓ :=
          (norm_mul_le _ _).trans (by gcongr; exact norm_pow_le _ _)
      _ ≤ ‖x * T' ^ ℓ - (T * T') ^ ℓ‖ * 1 := by
          gcongr
          exact pow_le_one₀ (norm_nonneg _) (norm_oneSub_inv_le_one z hz)
      _ < 1 := by rwa [mul_one]
  · rw [mul_left_comm, ← Units.val_mul, ← mul_pow, mul_inv_cancel, one_pow, Units.val_one,
      mul_one]

end Renorm

section DenseTransfer

variable {R A : Type} [CommRing R] [NormedCommRing A]

/-- The bounds on finite sums and on powers pass from a dense subring to the completion. -/
theorem sum_pow_bounds_of_denseRange (L : RingNorm R) (f : R →+* A) (hd : DenseRange f)
    (hn : ∀ x, ‖f x‖ = L x) {P : ℝ} (hP : 0 < P)
    (hsum : ∀ (n : ℕ) (x : Fin n → R) (r : ℝ), 0 ≤ r → (∀ i, L (x i) ≤ r) →
      L (∑ i, x i) ≤ P * r)
    (hpow : ∀ (x : R) (n : ℕ), 0 < n → (L x / P) ^ n ≤ L (x ^ n)) :
    (∀ (n : ℕ) (a : Fin n → A) (r : ℝ), 0 ≤ r → (∀ i, ‖a i‖ ≤ r) → ‖∑ i, a i‖ ≤ P * r) ∧
      ∀ (y : A) (n : ℕ), 0 < n → (‖y‖ / P) ^ n ≤ ‖y ^ n‖ := by
  refine ⟨fun n a r hr ha ↦ ?_, fun y n hn0 ↦ ?_⟩
  · have key : ‖∑ i, a i‖ ≤ P * ‖a‖ := by
      refine (DenseRange.piMap fun _ : Fin n ↦ hd).induction_on (p := fun a ↦
        ‖∑ i, a i‖ ≤ P * ‖a‖) a (isClosed_le (by fun_prop) (by fun_prop)) fun x ↦ ?_
      change ‖∑ i, f (x i)‖ ≤ P * ‖fun i ↦ f (x i)‖
      rw [← map_sum, hn]
      exact hsum n x _ (norm_nonneg _) fun i ↦ (hn (x i)).symm ▸ norm_le_pi_norm
        (fun i ↦ f (x i)) i
    exact key.trans (by gcongr; exact (pi_norm_le_iff_of_nonneg hr).mpr ha)
  · refine hd.induction_on (p := fun y ↦ (‖y‖ / P) ^ n ≤ ‖y ^ n‖) y
      (isClosed_le (by fun_prop) (by fun_prop)) fun x ↦ ?_
    rw [← map_pow, hn, hn]
    exact hpow x n hn0

end DenseTransfer

section ValuationBounds

variable {R K : Type} [CommRing R] [Field K] (L : RingNorm R) (φ : R →+* K)
  (S : Set (ValuationSubring K)) {p : ℕ}

/-- A norm given by valuation bounds on a set of points is ultrametric up to the factor `p` on
finite sums. -/
theorem ringNorm_sum_le_of_valuation_bounds (hp : 1 < p)
    (hL : ∀ (x : R) (n : ℤ), L x ≤ (p : ℝ) ^ n ↔
      ∀ V ∈ S, V.valuation (φ x) ≤ V.valuation (p : K) ^ (-n))
    (n : ℕ) (x : Fin n → R) (r : ℝ) (hr : 0 ≤ r) (hx : ∀ i, L (x i) ≤ r) :
    L (∑ i, x i) ≤ p * r := by
  rcases hr.eq_or_lt with rfl | hr
  · have h0 (i : Fin n) : x i = 0 :=
      (map_eq_zero_iff_eq_zero L).mp (le_antisymm (hx i) (apply_nonneg L _))
    simp [h0]
  obtain ⟨m, hm1, hm2⟩ := exists_mem_Ioc_zpow hr (by exact_mod_cast hp : (1 : ℝ) < p)
  have hs : L (∑ i, x i) ≤ (p : ℝ) ^ (m + 1) := by
    rw [hL]
    intro V hV
    rw [map_sum]
    exact V.valuation.map_sum_le fun i _ ↦ (hL (x i) (m + 1)).mp ((hx i).trans hm2) V hV
  calc L (∑ i, x i) ≤ (p : ℝ) ^ (m + 1) := hs
    _ = p * (p : ℝ) ^ m := by
        rw [zpow_add_one₀ (by positivity)]
        ring
    _ ≤ p * r := by gcongr

/-- A norm given by valuation bounds on a set of points is power-multiplicative up to the
factor `p`. -/
theorem ringNorm_pow_ge_of_valuation_bounds (hp : 1 < p)
    (hL : ∀ (x : R) (n : ℤ), L x ≤ (p : ℝ) ^ n ↔
      ∀ V ∈ S, V.valuation (φ x) ≤ V.valuation (p : K) ^ (-n))
    (x : R) (n : ℕ) (hn : 0 < n) : (L x / p) ^ n ≤ L (x ^ n) := by
  rcases (apply_nonneg L x).eq_or_lt with h0 | hpos
  · rw [← h0, zero_div, zero_pow hn.ne']
    exact apply_nonneg L _
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp
  obtain ⟨m, hm1, hm2⟩ := exists_mem_Ioc_zpow hpos hp'
  have hnot : ¬ L x ≤ (p : ℝ) ^ m := not_le.mpr hm1
  rw [hL] at hnot
  push Not at hnot
  obtain ⟨V, hV, hlt⟩ := hnot
  have hlt' : ¬ L (x ^ n) ≤ (p : ℝ) ^ (m * n) := by
    rw [hL]
    push Not
    refine ⟨V, hV, ?_⟩
    rw [map_pow, map_pow]
    calc V.valuation (p : K) ^ (-(m * n)) = (V.valuation (p : K) ^ (-m)) ^ n := by
          rw [← zpow_natCast, ← zpow_mul, neg_mul]
      _ < V.valuation (φ x) ^ n := pow_lt_pow_left₀ hlt zero_le hn.ne'
  have h2 : (p : ℝ) ^ (m * n) = ((p : ℝ) ^ m) ^ n := by
    rw [← zpow_natCast, ← zpow_mul]
  have h3 : L x / p ≤ (p : ℝ) ^ m := by
    rw [div_le_iff₀ (by positivity), ← zpow_add_one₀ (by positivity)]
    exact hm2
  calc (L x / p) ^ n ≤ ((p : ℝ) ^ m) ^ n := by gcongr
    _ ≤ L (x ^ n) := by rw [← h2]; exact (not_le.mp hlt').le

end ValuationBounds

section Principal

variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)
  {π : Γ} {q : ℕ}

theorem val_eq_one_of_val_sub_one_lt {x : K} (h : v (x - 1) < 1) : v x = 1 := by
  have := v.map_add_eq_of_lt_right (x := x - 1) (y := 1) (by rwa [v.map_one])
  rwa [sub_add_cancel, v.map_one] at this

theorem val_sub_one_lt_one (hπ : π < 1) {x : K} (h : v (x - 1) ^ q ≤ π) :
    v (x - 1) < 1 := by
  by_contra h'
  exact absurd ((one_le_pow₀ (not_lt.mp h')).trans h) (not_le.mpr hπ)

theorem principal_mul (hπ : π < 1) {x y : K} (hx : v (x - 1) ^ q ≤ π)
    (hy : v (y - 1) ^ q ≤ π) : v (x * y - 1) ^ q ≤ π := by
  have h1 := val_eq_one_of_val_sub_one_lt v (val_sub_one_lt_one v hπ hx)
  have : x * y - 1 = x * (y - 1) + (x - 1) := by ring
  rw [this]
  calc v (x * (y - 1) + (x - 1)) ^ q ≤ (max (v (x * (y - 1))) (v (x - 1))) ^ q :=
        pow_le_pow_left₀ zero_le (v.map_add _ _) q
    _ = max (v (y - 1) ^ q) (v (x - 1) ^ q) := by
        rw [v.map_mul, h1, one_mul]
        exact Monotone.map_max fun a b h ↦ pow_le_pow_left₀ zero_le h q
    _ ≤ π := max_le hy hx

theorem principal_inv (hπ : π < 1) {x : K} (hx : v (x - 1) ^ q ≤ π) :
    v (x⁻¹ - 1) ^ q ≤ π := by
  have h1 := val_eq_one_of_val_sub_one_lt v (val_sub_one_lt_one v hπ hx)
  have hx0 : x ≠ 0 := fun h ↦ by simp [h] at h1
  have : x⁻¹ - 1 = -(x - 1) * x⁻¹ := by field_simp; ring
  rwa [this, v.map_mul, v.map_neg, map_inv₀, h1, inv_one, mul_one]

theorem principal_pow (hπ : π < 1) (hq : q ≠ 0) {x : K} (hx : v (x - 1) ^ q ≤ π) (n : ℕ) :
    v (x ^ n - 1) ^ q ≤ π := by
  induction n with
  | zero => simp [zero_pow hq]
  | succ n ih => rw [pow_succ]; exact principal_mul v hπ ih hx

theorem principal_of_le (hπ : π < 1) (hq : q ≠ 0) {x : K} (hx : v (x - 1) ≤ π) :
    v (x - 1) ^ q ≤ π :=
  (pow_le_pow_left₀ zero_le hx q).trans (pow_le_of_le_one zero_le hπ.le hq)

theorem principal_sub {x y : K} (hx : v (x - 1) ^ q ≤ π)
    (hy : v (y - 1) ^ q ≤ π) : v (x - y) ^ q ≤ π := by
  have : x - y = (x - 1) - (y - 1) := by ring
  rw [this]
  calc v ((x - 1) - (y - 1)) ^ q ≤ (max (v (x - 1)) (v (y - 1))) ^ q :=
        pow_le_pow_left₀ zero_le (v.map_sub _ _) q
    _ = max (v (x - 1) ^ q) (v (y - 1) ^ q) :=
        Monotone.map_max fun a b h ↦ pow_le_pow_left₀ zero_le h q
    _ ≤ π := max_le hx hy

/-- A weighted sum of approximate idempotents: on a point where `e i` is near `1` and every
other `e j` is near `0`, the sum `∑ e j ^ (M + 1) * τ j` is near `τ i`, provided the products
`τ j * σ` are bounded by `π⁻¹ ^ M` and `τ i * σ` is near `1`. -/
theorem val_sum_mul_sub_one_le {ι : Type} [Fintype ι] [DecidableEq ι] (hπ : π < 1)
    (e τ : ι → K) (σ : K) (i : ι) (M : ℕ) (he : v (e i - 1) ≤ π)
    (he' : ∀ j, j ≠ i → v (e j) ≤ π) (hii : v (τ i * σ - 1) ≤ π)
    (hbd : ∀ j, π ^ M * v (τ j * σ) ≤ 1) :
    v ((∑ j, e j ^ (M + 1) * τ j) * σ - 1) ≤ π := by
  have hsplit : (∑ j, e j ^ (M + 1) * τ j) * σ - 1 =
      (e i ^ (M + 1) * (τ i * σ) - 1) +
        ∑ j ∈ Finset.univ.erase i, e j ^ (M + 1) * (τ j * σ) := by
    rw [Finset.sum_mul, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [mul_assoc]
    ring
  rw [hsplit]
  refine (v.map_add _ _).trans (max_le ?_ ?_)
  · have hp1 : v (e i ^ (M + 1) - 1) ^ 1 ≤ π :=
      principal_pow v hπ one_ne_zero (by rwa [pow_one]) (M + 1)
    have := principal_mul v hπ hp1 (by rwa [pow_one] : v (τ i * σ - 1) ^ 1 ≤ π)
    rwa [pow_one] at this
  · refine v.map_sum_le fun j hj ↦ ?_
    rw [v.map_mul, v.map_pow]
    calc v (e j) ^ (M + 1) * v (τ j * σ) ≤ π ^ (M + 1) * v (τ j * σ) :=
          mul_le_mul_left (pow_le_pow_left₀ zero_le (he' j (Finset.ne_of_mem_erase hj)) _) _
      _ = π * (π ^ M * v (τ j * σ)) := by rw [pow_succ', mul_assoc]
      _ ≤ π * 1 := by gcongr; exact hbd j
      _ = π := mul_one π

theorem ne_zero_of_val_sub_one_lt {x : K} (h : v (x - 1) < 1) : x ≠ 0 := fun h0 ↦ by
  simp [h0] at h

/-- The constant of an annular factorization is nonzero. -/
theorem ne_zero_of_principal_div (hπ : π < 1) {t c T : K} {k : ℤ}
    (ht : v (t * (c * T ^ k)⁻¹ - 1) ^ q ≤ π) : c ≠ 0 := by
  rintro rfl
  have := val_sub_one_lt_one v hπ ht
  simp at this

/-- The product of `γ * T ^ a * T' ^ b` and `γ⁻¹ * T' ^ a * T ^ b` is near `1` when `T * T'`
is. -/
theorem val_tau_mul_sub_one_le (hπ : π < 1) {γ T T' : K} (hγ : γ ≠ 0)
    (hTT : v (T * T' - 1) ≤ π) (a b : ℕ) :
    v ((γ * T ^ a * T' ^ b) * (γ⁻¹ * T' ^ a * T ^ b) - 1) ≤ π := by
  have : (γ * T ^ a * T' ^ b) * (γ⁻¹ * T' ^ a * T ^ b) = (T * T') ^ (a + b) := by
    field_simp
    ring
  rw [this]
  simpa using principal_pow v hπ one_ne_zero (q := 1) (by simpa using hTT) (a + b)

/-- On a point of the `i`-th annulus, let `τ = γ * T ^ m⁺ * T' ^ m⁻` approximate a root of
`t / c`, with `γ ^ ℓ = c` and `T * T'` near `1`. If `𝒯 * τ'` and `𝒯' * τ` are near `1`, then
so is `𝒯 * 𝒯'`, and `t * 𝒯' ^ ℓ - (𝒯 * 𝒯') ^ ℓ` is as small as the error of the
factorization `t = c * T ^ (ℓ * m) * u`. -/
theorem principal_collar (hπ : π < 1) (hq : q ≠ 0) {t T T' γ c 𝒯 𝒯' : K} {m : ℤ} {ℓ : ℕ}
    (hγ0 : γ ≠ 0) (hγ : γ ^ ℓ = c) (hTT : v (T * T' - 1) ≤ π)
    (ht : v (t * (c * T ^ ((ℓ : ℤ) * m))⁻¹ - 1) ^ q ≤ π)
    (h1 : v (𝒯 * (γ⁻¹ * T' ^ m.toNat * T ^ (-m).toNat) - 1) ≤ π)
    (h2 : v (𝒯' * (γ * T ^ m.toNat * T' ^ (-m).toNat) - 1) ≤ π) :
    v (1 - 𝒯 * 𝒯') ≤ π ∧ v (t * 𝒯' ^ ℓ - (𝒯 * 𝒯') ^ ℓ) ^ q ≤ π := by
  set a := m.toNat
  set b := (-m).toNat
  set τ := γ * T ^ a * T' ^ b
  set τ' := γ⁻¹ * T' ^ a * T ^ b
  have hp1 {x : K} (h : v (x - 1) ≤ π) : v (x - 1) ^ 1 ≤ π := by rwa [pow_one]
  have hTT0 : T * T' ≠ 0 := ne_zero_of_val_sub_one_lt v (hTT.trans_lt hπ)
  have hT0 : T ≠ 0 := left_ne_zero_of_mul hTT0
  have hT'0 : T' ≠ 0 := right_ne_zero_of_mul hTT0
  have hττ : v (τ * τ' - 1) ≤ π := val_tau_mul_sub_one_le v hπ hγ0 hTT a b
  have hττ0 : τ * τ' ≠ 0 := ne_zero_of_val_sub_one_lt v (hττ.trans_lt hπ)
  have hTT' : v (𝒯 * 𝒯' - 1) ≤ π := by
    have hid : 𝒯 * 𝒯' = (𝒯 * τ') * (𝒯' * τ) * (τ * τ')⁻¹ := by
      have := left_ne_zero_of_mul hττ0
      have := right_ne_zero_of_mul hττ0
      field_simp
    rw [hid]
    simpa using principal_mul v hπ (principal_mul v hπ (hp1 h1) (hp1 h2))
      (principal_inv v hπ (hp1 hττ))
  refine ⟨by rwa [Valuation.map_sub_swap], ?_⟩
  have hz : T ^ ((ℓ : ℤ) * m) = (T ^ a) ^ ℓ * ((T ^ b) ^ ℓ)⁻¹ := by
    have hm : (ℓ : ℤ) * m = ((a * ℓ : ℕ) : ℤ) - ((b * ℓ : ℕ) : ℤ) := by
      rw [← Int.toNat_sub_toNat_neg m]
      push_cast
      ring
    rw [hm, zpow_sub₀ hT0, zpow_natCast, zpow_natCast, pow_mul, pow_mul, div_eq_mul_inv]
  have hid : t * 𝒯' ^ ℓ =
      (t * (c * T ^ ((ℓ : ℤ) * m))⁻¹) * ((𝒯' * τ) * ((T * T') ^ b)⁻¹) ^ ℓ := by
    have hc : c * T ^ ((ℓ : ℤ) * m) = (γ * (T ^ a * (T ^ b)⁻¹)) ^ ℓ := by
      rw [hz, ← hγ, mul_pow, mul_pow, inv_pow]
    have hYZ : (γ * (T ^ a * (T ^ b)⁻¹))⁻¹ * ((𝒯' * τ) * ((T * T') ^ b)⁻¹) = 𝒯' := by
      simp only [τ]
      field_simp
      ring
    rw [hc, mul_assoc, ← inv_pow, ← mul_pow, hYZ]
  have hX : v (t * 𝒯' ^ ℓ - 1) ^ q ≤ π := by
    rw [hid]
    refine principal_mul v hπ ht (principal_of_le v hπ hq ?_)
    have := principal_pow v hπ one_ne_zero (principal_mul v hπ (hp1 h2)
      (principal_inv v hπ (principal_pow v hπ one_ne_zero (hp1 hTT) b))) ℓ
    rwa [pow_one] at this
  have hY : v ((𝒯 * 𝒯') ^ ℓ - 1) ^ q ≤ π := by
    refine principal_of_le v hπ hq ?_
    have := principal_pow v hπ one_ne_zero (hp1 hTT') ℓ
    rwa [pow_one] at this
  exact principal_sub v hX hY

end Principal

end SectionConjecture.Phase2
