import TauCeti.RingTheory.PowerSeries.Weierstrass.Preparation
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# The Gauss point of a closed disk, on restricted power series

Let `K` be a complete nonarchimedean field, `c, ρ ∈ K` with `ρ ≠ 0`, and `r > 0` with
`|c|, |ρ| ≤ r`. This file constructs the Gauss norm of the closed disk `|T − c| ≤ |ρ|` on the ring
of power series restricted at radius `r` (`DiskValuation.diskValuation`), as a valuation with
values in `ℝ≥0` and trivial support. It is the analytic input of the Gauss points of
`ResidueDisk.exists_gaussPoint` (D3.5, part of #869).

**Construction.** On polynomials, the Gauss norm of the disk is `Q ↦ ‖Q(c + ρS)‖`, the Gauss norm
at radius `1` of the polynomial `Q(c + ρS)` in `S` (`polyVal`). It is a valuation because the
Gauss norm is multiplicative (TauCeti's `PowerSeries.gaussValuation`), and it is bounded by the
Gauss norm at radius `r`. For a restricted series `f`, the values of `polyVal` on the truncations
`Σ_{m<M} f_m T^m` converge, since consecutive truncations differ by at most the tail of `f` at
radius `r`, which tends to `0`. The limit (`dv`, written as the infimum of the antitone sequence
`max(polyVal(trunc_M f), tail_M f)`) is the Gauss norm of the disk. No series is recentred at
`c`: only polynomials are composed with `c + ρS`.

**Trivial support.** A nonzero restricted series factors as `e ω` with `e` a unit of the ring of
restricted series and `ω` a monic polynomial, by TauCeti's Weierstrass preparation. A unit has
nonzero value, and a nonzero polynomial `ω` has value `‖ω(c + ρS)‖ ≠ 0`.

## Main definitions and results

* `DiskValuation.polyVal c ρ`: the valuation `Q ↦ ‖Q(c + ρS)‖` on `K[X]`.
* `DiskValuation.diskValuation c ρ hr hcr hρr`: the Gauss norm of the disk on restricted series.
* `DiskValuation.diskValuation_polynomial`: on polynomials it is `polyVal`.
* `DiskValuation.diskValuation_le_gaussValuation`: it is at most the Gauss norm at radius `r`.
* `DiskValuation.diskValuation_eq_zero_iff`: its support is trivial.
-/

noncomputable section

open Filter Topology
open scoped NNReal

namespace SectionConjecture.DiskValuation

open TauCeti.PowerSeries (gaussValuation polynomialToRestricted coe_polynomialToRestricted
  coe_gaussValuation hasGaussNorm_of_isRestricted)

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

/-! ### The Gauss norm of the disk on polynomials -/

/-- The polynomial `c + ρ S`. -/
def lin (c ρ : K) : Polynomial K := Polynomial.C c + Polynomial.C ρ * Polynomial.X

/-- **The Gauss norm of the closed disk `|T − c| ≤ |ρ|` on polynomials**: `Q ↦ ‖Q(c + ρS)‖`, the
Gauss norm at radius `1` of the polynomial `Q(c + ρS)`. -/
def polyVal (c ρ : K) : Valuation (Polynomial K) ℝ≥0 :=
  (gaussValuation (R := K) (c := 1) one_pos).comap
    ((polynomialToRestricted (R := K) 1).toRingHom.comp (Polynomial.compRingHom (lin c ρ)))

theorem polyVal_apply (c ρ : K) (Q : Polynomial K) :
    polyVal c ρ Q = gaussValuation (R := K) (c := 1) one_pos
      (polynomialToRestricted 1 (Q.comp (lin c ρ))) := rfl

theorem coe_polyVal (c ρ : K) (Q : Polynomial K) :
    (polyVal c ρ Q : ℝ) = ((Q.comp (lin c ρ) : Polynomial K) : PowerSeries K).gaussNorm norm 1 :=
  rfl

theorem polyVal_C (c ρ a : K) : polyVal c ρ (Polynomial.C a) = ‖a‖₊ := by
  rw [polyVal_apply, Polynomial.C_comp]
  convert TauCeti.PowerSeries.gaussValuation_C (R := K) one_pos a using 2
  exact Subtype.ext (by rw [coe_polynomialToRestricted, Polynomial.coe_C])

theorem coe_polyVal_X (c ρ : K) : (polyVal c ρ Polynomial.X : ℝ) = max ‖c‖ ‖ρ‖ := by
  rw [coe_polyVal, Polynomial.X_comp]
  have hcoeff : ∀ i, ‖PowerSeries.coeff i ((lin c ρ : Polynomial K) : PowerSeries K)‖ =
      if i = 0 then ‖c‖ else if i = 1 then ‖ρ‖ else 0 := by
    intro i
    rw [Polynomial.coeff_coe]
    rcases i with _ | _ | i <;> simp [lin, Polynomial.coeff_X, Polynomial.coeff_C]
  have hb := hasGaussNorm_of_isRestricted
    (TauCeti.PowerSeries.isRestricted_polynomial (c := 1) (lin c ρ))
  refine le_antisymm ?_ (max_le ?_ ?_)
  · rw [PowerSeries.gaussNorm_eq]
    refine ciSup_le fun i ↦ ?_
    rw [one_pow, mul_one, hcoeff]
    split_ifs
    · exact le_max_left _ _
    · exact le_max_right _ _
    · exact (norm_nonneg c).trans (le_max_left _ _)
  · have h := PowerSeries.le_gaussNorm norm 1 _ hb 0
    rw [hcoeff] at h
    simpa using h
  · have h := PowerSeries.le_gaussNorm norm 1 _ hb 1
    rw [hcoeff] at h
    simpa using h

/-- `‖Q(c + ρS)‖` is at most the Gauss norm of `Q` at a radius `r ≥ |c|, |ρ|`. -/
theorem polyVal_le (c ρ : K) {r : ℝ} (hr : 0 < r) (hcr : ‖c‖ ≤ r) (hρr : ‖ρ‖ ≤ r)
    (Q : Polynomial K) : polyVal c ρ Q ≤ gaussValuation hr (polynomialToRestricted r Q) := by
  have hb := hasGaussNorm_of_isRestricted (TauCeti.PowerSeries.isRestricted_polynomial (c := r) Q)
  conv_lhs => rw [Q.as_sum_range_C_mul_X_pow]
  refine (polyVal c ρ).map_sum_le fun i _ ↦ ?_
  rw [map_mul, map_pow, polyVal_C, ← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_pow,
    coe_polyVal_X, coe_nnnorm, coe_gaussValuation, coe_polynomialToRestricted]
  calc ‖Q.coeff i‖ * max ‖c‖ ‖ρ‖ ^ i ≤ ‖Q.coeff i‖ * r ^ i := by
        gcongr
        exact max_le hcr hρr
    _ = ‖PowerSeries.coeff i (Q : PowerSeries K)‖ * r ^ i := by rw [Polynomial.coeff_coe]
    _ ≤ _ := PowerSeries.le_gaussNorm norm r _ hb i

theorem polyVal_eq_zero_iff {c ρ : K} (hρ : ρ ≠ 0) {Q : Polynomial K} :
    polyVal c ρ Q = 0 ↔ Q = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, map_zero]⟩
  rw [polyVal_apply, TauCeti.PowerSeries.gaussValuation_eq_zero_iff] at h
  have h2 : Q.comp (lin c ρ) = 0 := by
    have h' := congrArg (fun x : PowerSeries.IsRestricted.subring (R := K) 1 ↦
      (x : PowerSeries K)) h
    simpa using h'
  rcases Polynomial.comp_eq_zero_iff.mp h2 with h3 | ⟨-, h3⟩
  · exact h3
  · have h4 := congrArg (Polynomial.coeff · 1) h3
    simp [lin, hρ] at h4

/-- A valuation with values in `ℝ≥0` is `1`-Lipschitz for the distance of `ℝ≥0`. -/
theorem dist_le_map_sub {A : Type*} [Ring A] (w : Valuation A ℝ≥0) (a b : A) :
    dist (w a) (w b) ≤ w (a - b) := by
  have key : ∀ x y : A, (w x : ℝ) ≤ w (x - y) + w y := fun x y ↦ by
    have h := w.map_add (x - y) y
    rw [sub_add_cancel] at h
    exact_mod_cast h.trans (max_le_add_of_nonneg zero_le zero_le)
  have hswap := congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) (w.map_sub_swap a b)
  rw [NNReal.dist_eq, abs_sub_le_iff]
  constructor
  · linarith [key a b]
  · linarith [key b a]

/-! ### Restricted series -/

variable (K) in
/-- The ring of power series restricted at radius `r`. -/
abbrev Rst (r : ℝ) : Type _ := PowerSeries.IsRestricted.subring (R := K) r

variable {r : ℝ}

/-- The tail `f − Σ_{m<M} f_m T^m`, measured by the Gauss norm at radius `r`. -/
def tail (hr : 0 < r) (M : ℕ) (f : Rst K r) : ℝ≥0 :=
  gaussValuation hr (f - polynomialToRestricted r (PowerSeries.trunc M (f : PowerSeries K)))

/-- `max(‖trunc_M(f)(c + ρS)‖, tail_M(f))`, antitone in `M`. -/
def bnd (c ρ : K) (hr : 0 < r) (f : Rst K r) (M : ℕ) : ℝ≥0 :=
  max (polyVal c ρ (PowerSeries.trunc M (f : PowerSeries K))) (tail hr M f)

/-- The Gauss norm of the disk on restricted series, as an infimum. -/
def dv (c ρ : K) (hr : 0 < r) (f : Rst K r) : ℝ≥0 :=
  ⨅ M, bnd c ρ hr f M

theorem gaussValuation_le_of_norm_coeff_le (hr : 0 < r) {f g : Rst K r}
    (h : ∀ m, ‖PowerSeries.coeff m (g : PowerSeries K)‖ ≤
      ‖PowerSeries.coeff m (f : PowerSeries K)‖) :
    gaussValuation hr g ≤ gaussValuation hr f := by
  rw [← NNReal.coe_le_coe, coe_gaussValuation, coe_gaussValuation, PowerSeries.gaussNorm_eq]
  refine ciSup_le fun m ↦ (mul_le_mul_of_nonneg_right (h m) (pow_nonneg hr.le m)).trans ?_
  exact PowerSeries.le_gaussNorm norm r _ (hasGaussNorm_of_isRestricted f.2) m

omit [IsUltrametricDist K] in
theorem coeff_sub_trunc (f : PowerSeries K) (M m : ℕ) :
    PowerSeries.coeff m (f - (PowerSeries.trunc M f : PowerSeries K)) =
      if m < M then 0 else PowerSeries.coeff m f := by
  rw [map_sub, Polynomial.coeff_coe, PowerSeries.coeff_trunc]
  split_ifs <;> simp

theorem coe_tail_sub (f : Rst K r) (M : ℕ) :
    ((f - polynomialToRestricted r (PowerSeries.trunc M (f : PowerSeries K)) : Rst K r) :
      PowerSeries K) = (f : PowerSeries K) - (PowerSeries.trunc M (f : PowerSeries K)) := by
  rw [AddSubgroupClass.coe_sub, coe_polynomialToRestricted]

theorem tail_anti (hr : 0 < r) (f : Rst K r) {M N : ℕ} (h : M ≤ N) :
    tail hr N f ≤ tail hr M f := by
  refine gaussValuation_le_of_norm_coeff_le hr fun m ↦ ?_
  rw [coe_tail_sub, coe_tail_sub, coeff_sub_trunc, coeff_sub_trunc]
  split_ifs with h1 h2 h2
  · exact le_rfl
  · simp
  · exact absurd (h2.trans_le h) h1
  · exact le_rfl

theorem tendsto_tail (hr : 0 < r) (f : Rst K r) :
    Tendsto (fun M ↦ tail hr M f) atTop (𝓝 0) := by
  have hf := (PowerSeries.isRestricted_iff' r (f : PowerSeries K)).mp f.2
  rw [tendsto_order]
  refine ⟨fun a ha ↦ (not_lt_zero ha).elim, fun ε hε ↦ ?_⟩
  have hε' : (0 : ℝ) < (ε : ℝ) / 2 := by positivity
  obtain ⟨N, hN⟩ := (hf.eventually (gt_mem_nhds hε')).exists_forall_of_atTop
  refine eventually_atTop.2 ⟨N, fun M hM ↦ ?_⟩
  have hle : (tail hr M f : ℝ) ≤ (ε : ℝ) / 2 := by
    rw [tail, coe_gaussValuation, PowerSeries.gaussNorm_eq]
    refine ciSup_le fun m ↦ ?_
    rw [coe_tail_sub, coeff_sub_trunc]
    split_ifs with hm
    · simpa using hε'.le
    · exact (hN m (by omega)).le
  exact NNReal.coe_lt_coe.mp (hle.trans_lt (half_lt_self (by exact_mod_cast hε)))

variable {c ρ : K}

theorem polyVal_trunc_sub_le (hr : 0 < r) (hcr : ‖c‖ ≤ r) (hρr : ‖ρ‖ ≤ r) (f : Rst K r)
    {M N : ℕ} (h : M ≤ N) :
    polyVal c ρ (PowerSeries.trunc N (f : PowerSeries K) - PowerSeries.trunc M (f : PowerSeries K))
      ≤ tail hr M f := by
  refine (polyVal_le c ρ hr hcr hρr _).trans (gaussValuation_le_of_norm_coeff_le hr fun m ↦ ?_)
  rw [coe_tail_sub, coeff_sub_trunc, coe_polynomialToRestricted, Polynomial.coeff_coe,
    Polynomial.coeff_sub, PowerSeries.coeff_trunc, PowerSeries.coeff_trunc]
  by_cases h1 : m < M <;> by_cases h2 : m < N <;> simp [h1, h2]
  omega

theorem bnd_anti (hr : 0 < r) (hcr : ‖c‖ ≤ r) (hρr : ‖ρ‖ ≤ r) (f : Rst K r) :
    Antitone (bnd c ρ hr f) := by
  intro M N h
  refine max_le ?_ ((tail_anti hr f h).trans (le_max_right _ _))
  calc polyVal c ρ (PowerSeries.trunc N (f : PowerSeries K))
      = polyVal c ρ (PowerSeries.trunc M (f : PowerSeries K) +
          (PowerSeries.trunc N (f : PowerSeries K) - PowerSeries.trunc M (f : PowerSeries K))) := by
        rw [add_sub_cancel]
    _ ≤ max (polyVal c ρ (PowerSeries.trunc M (f : PowerSeries K)))
          (polyVal c ρ (PowerSeries.trunc N (f : PowerSeries K) -
            PowerSeries.trunc M (f : PowerSeries K))) := Valuation.map_add _ _ _
    _ ≤ bnd c ρ hr f M := max_le_max le_rfl (polyVal_trunc_sub_le hr hcr hρr f h)

theorem dv_le_bnd (hr : 0 < r) (f : Rst K r) (M : ℕ) : dv c ρ hr f ≤ bnd c ρ hr f M :=
  ciInf_le (OrderBot.bddBelow _) M

theorem tendsto_bnd (hr : 0 < r) (hcr : ‖c‖ ≤ r) (hρr : ‖ρ‖ ≤ r) (f : Rst K r) :
    Tendsto (bnd c ρ hr f) atTop (𝓝 (dv c ρ hr f)) :=
  tendsto_atTop_ciInf (bnd_anti hr hcr hρr f) (OrderBot.bddBelow _)

/-- The values `‖trunc_M(f)(c + ρS)‖` converge to the Gauss norm of the disk. -/
theorem tendsto_polyVal_trunc (hr : 0 < r) (hcr : ‖c‖ ≤ r) (hρr : ‖ρ‖ ≤ r) (f : Rst K r) :
    Tendsto (fun M ↦ polyVal c ρ (PowerSeries.trunc M (f : PowerSeries K))) atTop
      (𝓝 (dv c ρ hr f)) := by
  have hb := tendsto_bnd hr hcr hρr f
  rcases eq_or_ne (dv c ρ hr f) 0 with h0 | h0
  · rw [h0] at hb ⊢
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb (fun _ ↦ zero_le)
      (fun _ ↦ le_max_left _ _)
  · refine hb.congr' ?_
    filter_upwards [(tendsto_tail hr f).eventually (gt_mem_nhds (pos_iff_ne_zero.mpr h0))]
      with M hM
    have h2 : tail hr M f < bnd c ρ hr f M := hM.trans_le (dv_le_bnd hr f M)
    exact max_eq_left ((lt_max_iff.mp h2).resolve_right (lt_irrefl _)).le

theorem dv_polynomial (hr : 0 < r) (hcr : ‖c‖ ≤ r) (hρr : ‖ρ‖ ≤ r) (Q : Polynomial K) :
    dv c ρ hr (polynomialToRestricted r Q) = polyVal c ρ Q := by
  refine tendsto_nhds_unique (tendsto_polyVal_trunc hr hcr hρr _) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop Q.natDegree] with M hM
  rw [coe_polynomialToRestricted, PowerSeries.trunc_coe_eq_self hM]

theorem gaussValuation_trunc_le (hr : 0 < r) (f : Rst K r) (M : ℕ) :
    gaussValuation hr (polynomialToRestricted r (PowerSeries.trunc M (f : PowerSeries K))) ≤
      gaussValuation hr f := by
  refine gaussValuation_le_of_norm_coeff_le hr fun m ↦ ?_
  rw [coe_polynomialToRestricted, Polynomial.coeff_coe, PowerSeries.coeff_trunc]
  split_ifs <;> simp

/-- The truncation of a product differs from the product of the truncations by a quantity that
tends to `0`. -/
theorem tendsto_trunc_mul_sub (hr : 0 < r) (f g : Rst K r) :
    Tendsto (fun M ↦ gaussValuation hr
      (polynomialToRestricted r (PowerSeries.trunc M ((f * g : Rst K r) : PowerSeries K)) -
        polynomialToRestricted r (PowerSeries.trunc M (f : PowerSeries K)) *
          polynomialToRestricted r (PowerSeries.trunc M (g : PowerSeries K)))) atTop (𝓝 0) := by
  set G := gaussValuation (R := K) hr
  have hle : ∀ M, G (polynomialToRestricted r (PowerSeries.trunc M ((f * g : Rst K r) :
      PowerSeries K)) - polynomialToRestricted r (PowerSeries.trunc M (f : PowerSeries K)) *
        polynomialToRestricted r (PowerSeries.trunc M (g : PowerSeries K))) ≤
      max (tail hr M (f * g)) (max (tail hr M f * G g) (G f * tail hr M g)) := by
    intro M
    set Tf := polynomialToRestricted r (PowerSeries.trunc M (f : PowerSeries K))
    set Tg := polynomialToRestricted r (PowerSeries.trunc M (g : PowerSeries K))
    set Tfg := polynomialToRestricted r (PowerSeries.trunc M ((f * g : Rst K r) : PowerSeries K))
    have hid : Tfg - Tf * Tg = -(f * g - Tfg) + ((f - Tf) * g + Tf * (g - Tg)) := by ring
    rw [hid]
    refine (G.map_add _ _).trans (max_le_max (G.map_neg _).le ((G.map_add _ _).trans ?_))
    rw [G.map_mul, G.map_mul]
    exact max_le_max le_rfl (mul_le_mul_left (gaussValuation_trunc_le hr f M) _)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ ↦ zero_le) hle
  have h1 := tendsto_tail hr (f * g)
  have h2 := (tendsto_tail hr f).mul_const (G g)
  have h3 := (tendsto_tail hr g).const_mul (G f)
  simp only [zero_mul, mul_zero] at h2 h3
  simpa using h1.max (h2.max h3)

theorem dv_mul (hr : 0 < r) (hcr : ‖c‖ ≤ r) (hρr : ‖ρ‖ ≤ r) (f g : Rst K r) :
    dv c ρ hr (f * g) = dv c ρ hr f * dv c ρ hr g := by
  refine tendsto_nhds_unique (tendsto_polyVal_trunc hr hcr hρr (f * g)) ?_
  have h1 : Tendsto (fun M ↦ polyVal c ρ (PowerSeries.trunc M (f : PowerSeries K) *
      PowerSeries.trunc M (g : PowerSeries K))) atTop (𝓝 (dv c ρ hr f * dv c ρ hr g)) := by
    simp_rw [map_mul]
    exact (tendsto_polyVal_trunc hr hcr hρr f).mul (tendsto_polyVal_trunc hr hcr hρr g)
  have hT := NNReal.tendsto_coe.mpr (tendsto_trunc_mul_sub hr f g)
  rw [NNReal.coe_zero] at hT
  refine h1.congr_dist (squeeze_zero (fun _ ↦ dist_nonneg) (fun M ↦ ?_) hT)
  rw [dist_comm]
  refine (dist_le_map_sub _ _ _).trans ?_
  have := polyVal_le c ρ hr hcr hρr (PowerSeries.trunc M ((f * g : Rst K r) : PowerSeries K) -
    PowerSeries.trunc M (f : PowerSeries K) * PowerSeries.trunc M (g : PowerSeries K))
  rw [map_sub (polynomialToRestricted r), map_mul (polynomialToRestricted r)] at this
  exact_mod_cast this

theorem dv_add_le (hr : 0 < r) (hcr : ‖c‖ ≤ r) (hρr : ‖ρ‖ ≤ r) (f g : Rst K r) :
    dv c ρ hr (f + g) ≤ max (dv c ρ hr f) (dv c ρ hr g) := by
  refine le_of_tendsto_of_tendsto' (tendsto_polyVal_trunc hr hcr hρr (f + g))
    ((tendsto_polyVal_trunc hr hcr hρr f).max (tendsto_polyVal_trunc hr hcr hρr g)) fun M ↦ ?_
  rw [AddMemClass.coe_add, map_add]
  exact Valuation.map_add _ _ _

/-! ### The valuation -/

/-- **The Gauss norm of the closed disk `|T − c| ≤ |ρ|`** on the ring of power series restricted
at a radius `r ≥ |c|, |ρ|`: the limit of `‖trunc_M(f)(c + ρS)‖`. -/
def diskValuation (c ρ : K) (hr : 0 < r) (hcr : ‖c‖ ≤ r) (hρr : ‖ρ‖ ≤ r) :
    Valuation (Rst K r) ℝ≥0 where
  toFun := dv c ρ hr
  map_zero' := by
    rw [← map_zero (polynomialToRestricted (R := K) r), dv_polynomial hr hcr hρr, map_zero]
  map_one' := by
    rw [← map_one (polynomialToRestricted (R := K) r), dv_polynomial hr hcr hρr, map_one]
  map_mul' := dv_mul hr hcr hρr
  map_add_le_max' := dv_add_le hr hcr hρr

variable (hr : 0 < r) (hcr : ‖c‖ ≤ r) (hρr : ‖ρ‖ ≤ r)

theorem diskValuation_apply (f : Rst K r) :
    diskValuation c ρ hr hcr hρr f = dv c ρ hr f := rfl

/-- On polynomials, the Gauss norm of the disk is `Q ↦ ‖Q(c + ρS)‖`. -/
theorem diskValuation_polynomial (Q : Polynomial K) :
    diskValuation c ρ hr hcr hρr (polynomialToRestricted r Q) = polyVal c ρ Q :=
  dv_polynomial hr hcr hρr Q

/-- The Gauss norm of the disk is at most the Gauss norm at radius `r`. -/
theorem diskValuation_le_gaussValuation (f : Rst K r) :
    diskValuation c ρ hr hcr hρr f ≤ gaussValuation hr f := by
  refine (dv_le_bnd hr f 0).trans (max_le ?_ ?_)
  · rw [PowerSeries.trunc_zero', map_zero]
    exact zero_le
  · rw [tail, PowerSeries.trunc_zero', map_zero, sub_zero]

/-- The values `‖trunc_M(f)(c + ρS)‖` converge to the Gauss norm of the disk. -/
theorem tendsto_diskValuation (f : Rst K r) :
    Tendsto (fun M ↦ polyVal c ρ (PowerSeries.trunc M (f : PowerSeries K))) atTop
      (𝓝 (diskValuation c ρ hr hcr hρr f)) :=
  tendsto_polyVal_trunc hr hcr hρr f

/-- **The support of the Gauss norm of the disk is trivial**, by Weierstrass preparation. -/
theorem diskValuation_eq_zero_iff [CompleteSpace K] (hρ : ρ ≠ 0) {f : Rst K r} :
    diskValuation c ρ hr hcr hρr f = 0 ↔ f = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, map_zero]⟩
  by_contra hf0
  have hf0' : (f : PowerSeries K) ≠ 0 := fun h' ↦ hf0 (Subtype.ext h')
  obtain ⟨s, hs⟩ := TauCeti.PowerSeries.exists_isDistinguished hr f.2 hf0'
  obtain ⟨e, ω, he, hω, hfe⟩ := hs.exists_isUnit_isMonicOfDegree_mul_eq
    (isUnit_iff_ne_zero.mpr hs.coeff_ne_zero) hr f.2
  have hf : f = e * polynomialToRestricted r ω :=
    Subtype.ext (by rw [MulMemClass.coe_mul, coe_polynomialToRestricted, hfe])
  rw [hf, map_mul, mul_eq_zero] at h
  rcases h with h | h
  · obtain ⟨u, rfl⟩ := he
    have h1 := congrArg (diskValuation c ρ hr hcr hρr) u.mul_inv
    rw [map_mul, map_one] at h1
    exact left_ne_zero_of_mul_eq_one h1 h
  · rw [diskValuation_polynomial, polyVal_eq_zero_iff hρ] at h
    exact hω.ne_zero h

end SectionConjecture.DiskValuation
