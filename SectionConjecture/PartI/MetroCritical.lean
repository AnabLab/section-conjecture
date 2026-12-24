import Mathlib.NumberTheory.Padics.Complex
import Mathlib.RingTheory.PowerSeries.WeierstrassPreparation
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Algebra.Polynomial.Taylor
import TauCeti.RingTheory.PowerSeries.Weierstrass.Preparation

/-!
# One residue disk: critical points and radii (§3, step D3.1)

Step D3.1 of the split of #869 (`metrodisks.tex` l.85–140): pure `p`-adic analysis of one power
series `a = Σ a_m t^m` over `𝒪 = 𝒪_{ℂ_p}` with `a_1, …, a_{b−1} ∈ 𝔪`, `a_b` a unit and
`2 ≤ b < p` (`MetroSeries.Cond`). In the draft, `a` is the expansion of a Kummer function in a
parameter of the residue disk of a zero of order `b − 1` of `dā/ā`.

* (a) `exists_isWeierstrassFactorization`: `a' = P · u` with `P` a distinguished polynomial of
  degree `b − 1` and `u` a unit of `𝒪⟦X⟧`. The roots of `P` in `ℂ_p` are the *critical points*
  (`criticalPoints`), with multiplicity; they don't depend on the factorization
  (`roots_map_eq_criticalPoints`) and lie in the open unit disk.
* (b) The Taylor coefficients `a_i(c) = Σ_m C(m,i) a_m c^{m−i}` at `c ∈ 𝔪` (`taylorCoeff`), and
  `q_c(r) = max_{1≤i≤b} ‖a_i(c)‖ r^i` (`oscillation`). It is `r · ∏_z max(r, ‖z − c‖)` over the
  critical points (`oscillation_eq_mul_prod`), a continuous strictly increasing bijection of
  `(0,1)` onto itself (`bijOn_oscillation`) that depends only on the closed disk `D(c,r)`
  (`oscillation_congr`).
* (c) If `d` is the largest index attaining the maximum (`topIndex`), then `a'` has exactly
  `d − 1` zeros in `D(c,r)` (`card_filter_criticalPoints`).
* (d) (eq:ctmetro) At a level `q ∈ (0,1)` the disks `D(c, r_c(q))` around the critical points,
  with `q_c(r_c(q)) = q` (`radius`), are equal or disjoint (`closedBall_eq_or_disjoint`), and
  `Σ_{distinct disks} (d − 1) = b − 1` (`exists_disks`). If `q ∈ ‖ℂ_p^×‖` then so is the radius
  (`exists_norm_eq_radius`).

Mathlib's Weierstrass preparation needs `𝒪` to be `𝔪`-adically complete, which `𝒪_{ℂ_p}` is not
(`𝔪 = 𝔪²`). We use instead Tau Ceti's Weierstrass preparation for series restricted at a radius
`r < 1` over `ℂ_p` (`TauCeti.PowerSeries.IsDistinguished.exists_isUnit_isMonicOfDegree_mul_eq`).
Recentring `g ↦ g(c + T)` (`recenter`) is additive, and `(c + X) · g` recentres to
`(c + X) · g(c + T)`. So `P · u` recentres to `taylor c P · u(c + T)`. Comparing distinguished
degrees and Gauss norms at radius `r` of the two sides gives (c) and the product formula of (b),
from which the rest follows.
-/

noncomputable section

open IsLocalRing Metric Filter Topology PowerSeries

namespace SectionConjecture.MetroSeries

variable {p : ℕ} [Fact p.Prime]

local notation "𝒪" => PadicComplexInt p

/-! ### The integers of `ℂ_p` -/

/-- `𝒪` is the closed unit disk of `ℂ_p`. -/
theorem mem_iff_norm_le_one (x : ℂ_[p]) : x ∈ 𝒪 ↔ ‖x‖ ≤ 1 := by
  rw [PadicComplex.norm_eq_norm]
  exact (Valued.toNormedField.norm_le_one_iff (L := ℂ_[p]) (Γ₀ := NNReal)).symm

/-- Elements of `𝒪` have norm at most `1`. -/
theorem norm_coe_le_one (x : 𝒪) : ‖(x : ℂ_[p])‖ ≤ 1 := (mem_iff_norm_le_one _).1 x.2

/-- The maximal ideal of `𝒪` is the open unit disk. -/
theorem mem_maximalIdeal_iff (x : 𝒪) : x ∈ maximalIdeal 𝒪 ↔ ‖(x : ℂ_[p])‖ < 1 := by
  rw [mem_maximalIdeal, mem_nonunits_iff]
  constructor
  · intro h
    by_contra h1
    have h1' : ‖(x : ℂ_[p])‖ = 1 := le_antisymm (norm_coe_le_one x) (not_lt.mp h1)
    apply h
    have hx0 : (x : ℂ_[p]) ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at h1'
      exact zero_ne_one h1'
    have hinv : (x : ℂ_[p])⁻¹ ∈ 𝒪 :=
      (mem_iff_norm_le_one _).2 (by rw [norm_inv, h1', inv_one])
    exact isUnit_iff_exists_inv.mpr ⟨⟨_, hinv⟩, Subtype.ext (by simp [hx0])⟩
  · intro h hu
    obtain ⟨y, hy⟩ := hu.exists_right_inv
    have h2 : ‖(x : ℂ_[p])‖ * ‖(y : ℂ_[p])‖ = 1 := by
      rw [← norm_mul]
      have : (x : ℂ_[p]) * y = 1 := by exact_mod_cast congrArg Subtype.val hy
      rw [this, norm_one]
    nlinarith [norm_coe_le_one y, norm_nonneg (y : ℂ_[p]), norm_nonneg (x : ℂ_[p])]

/-- The units of `𝒪` are the elements of norm `1`. -/
theorem isUnit_iff_norm_eq_one (x : 𝒪) : IsUnit x ↔ ‖(x : ℂ_[p])‖ = 1 := by
  rw [← notMem_maximalIdeal, mem_maximalIdeal_iff, not_lt]
  exact ⟨fun h ↦ le_antisymm (norm_coe_le_one x) h, fun h ↦ h.ge⟩

/-- A natural number prime to `p` has norm `1` in `ℂ_p`. -/
theorem norm_natCast_eq_one {n : ℕ} (h : ¬ p ∣ n) : ‖(n : ℂ_[p])‖ = 1 := by
  have : ‖(n : ℂ_[p])‖ = ‖(n : ℚ_[p])‖ := by
    rw [← PadicComplex.norm_extends']
    congr 1
    exact (map_natCast (algebraMap ℚ_[p] ℂ_[p]) n).symm
  rw [this]
  simpa [(Fact.out : p.Prime).coprime_iff_not_dvd] using h

/-- A natural number has norm at most `1` in `ℂ_p`. -/
theorem norm_natCast_le_one (n : ℕ) : ‖(n : ℂ_[p])‖ ≤ 1 :=
  IsUltrametricDist.norm_natCast_le_one ℂ_[p] n

/-! ### Recentring a power series -/

/-- A power series over `ℂ_p` has bounded coefficients. -/
def BddCoeff (g : PowerSeries ℂ_[p]) : Prop := ∃ K, ∀ m, ‖coeff m g‖ ≤ K

/-- **Recentring** `g ↦ g(c + T)`: the `i`-th coefficient is `Σ_m C(m + i, i) g_{m+i} c^m`. -/
def recenter (c : ℂ_[p]) (g : PowerSeries ℂ_[p]) : PowerSeries ℂ_[p] :=
  PowerSeries.mk fun i ↦ ∑' m : ℕ, ((m + i).choose i : ℂ_[p]) * coeff (m + i) g * c ^ m

/-- The coefficients of `recenter c g`. -/
theorem coeff_recenter (c : ℂ_[p]) (g : PowerSeries ℂ_[p]) (i : ℕ) :
    coeff i (recenter c g) = ∑' m : ℕ, ((m + i).choose i : ℂ_[p]) * coeff (m + i) g * c ^ m :=
  coeff_mk _ _

variable {c : ℂ_[p]} {g h : PowerSeries ℂ_[p]}

/-- The series defining the coefficients of `recenter c g` converge for `‖c‖ < 1`. -/
theorem summable_recenter (hg : BddCoeff g) (hc : ‖c‖ < 1) (i : ℕ) :
    Summable fun m : ℕ ↦ ((m + i).choose i : ℂ_[p]) * coeff (m + i) g * c ^ m := by
  obtain ⟨K, hK⟩ := hg
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (norm_nonneg c) hc).mul_left K) fun m ↦ ?_
  rw [norm_mul, norm_mul, norm_pow]
  have h1 := norm_natCast_le_one (p := p) ((m + i).choose i)
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  calc ‖(((m + i).choose i : ℕ) : ℂ_[p])‖ * ‖coeff (m + i) g‖ * ‖c‖ ^ m
      ≤ 1 * K * ‖c‖ ^ m := by gcongr; exact hK _
    _ = K * ‖c‖ ^ m := by ring

/-- Bounded coefficients are preserved by sums. -/
theorem BddCoeff.add (hg : BddCoeff g) (hh : BddCoeff h) : BddCoeff (g + h) := by
  obtain ⟨K, hK⟩ := hg
  obtain ⟨L, hL⟩ := hh
  exact ⟨K + L, fun m ↦ by rw [map_add]; exact (norm_add_le _ _).trans (add_le_add (hK m) (hL m))⟩

/-- Bounded coefficients are preserved by scalar multiples. -/
theorem BddCoeff.C_mul (a : ℂ_[p]) (hg : BddCoeff g) : BddCoeff (C a * g) := by
  obtain ⟨K, hK⟩ := hg
  exact ⟨‖a‖ * K, fun m ↦ by
    rw [coeff_C_mul, norm_mul]; exact mul_le_mul_of_nonneg_left (hK m) (norm_nonneg _)⟩

/-- Bounded coefficients are preserved by multiplication by `X`. -/
theorem BddCoeff.X_mul (hg : BddCoeff g) : BddCoeff (X * g) := by
  obtain ⟨K, hK⟩ := hg
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  refine ⟨K, fun m ↦ ?_⟩
  rcases m with _ | m
  · simpa using hK0
  · rw [coeff_succ_X_mul]; exact hK m

/-- `1` has bounded coefficients. -/
theorem bddCoeff_one : BddCoeff (1 : PowerSeries ℂ_[p]) :=
  ⟨1, fun m ↦ by rw [coeff_one]; split_ifs <;> simp⟩

/-- Bounded coefficients are preserved by multiplication by a polynomial. -/
theorem BddCoeff.coe_mul (P : Polynomial ℂ_[p]) (hg : BddCoeff g) :
    BddCoeff ((P : PowerSeries ℂ_[p]) * g) := by
  induction P using Polynomial.induction_on with
  | C a => rw [Polynomial.coe_C]; exact hg.C_mul a
  | add P Q hP hQ => rw [Polynomial.coe_add, add_mul]; exact hP.add hQ
  | monomial n a ih =>
    have : ((Polynomial.C a * Polynomial.X ^ (n + 1) : Polynomial ℂ_[p]) :
          PowerSeries ℂ_[p]) * g =
        X * (((Polynomial.C a * Polynomial.X ^ n : Polynomial ℂ_[p]) : PowerSeries ℂ_[p]) * g) := by
      simp only [Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X]
      ring
    rw [this]
    exact ih.X_mul

/-- Recentring is additive. -/
theorem recenter_add (hg : BddCoeff g) (hh : BddCoeff h) (hc : ‖c‖ < 1) :
    recenter c (g + h) = recenter c g + recenter c h := by
  ext i
  rw [map_add, coeff_recenter, coeff_recenter, coeff_recenter,
    ← (summable_recenter hg hc i).tsum_add (summable_recenter hh hc i)]
  congr 1
  ext m
  rw [map_add]
  ring

/-- Recentring commutes with scalar multiplication. -/
theorem recenter_C_mul (a : ℂ_[p]) : recenter c (C a * g) = C a * recenter c g := by
  ext i
  rw [coeff_C_mul, coeff_recenter, coeff_recenter, ← tsum_mul_left]
  congr 1
  ext m
  rw [coeff_C_mul]
  ring

/-- Recentring fixes `1`. -/
theorem recenter_one : recenter c (1 : PowerSeries ℂ_[p]) = 1 := by
  ext i
  rw [coeff_recenter, tsum_eq_single 0]
  · simp
  · intro m hm
    rw [coeff_one, ite_eq_right_iff.mpr (fun h ↦ by omega), mul_zero, zero_mul]

/-- Recentring `X · g` gives `(c + X) · g(c + T)` (Pascal's rule). -/
theorem recenter_X_mul (hg : BddCoeff g) (hc : ‖c‖ < 1) :
    recenter c (X * g) = (C c + X) * recenter c g := by
  have hXg := hg.X_mul
  ext i
  rw [add_mul, map_add, coeff_C_mul]
  rcases i with _ | j
  · rw [coeff_zero_X_mul, add_zero, coeff_recenter, coeff_recenter,
      (summable_recenter hXg hc 0).tsum_eq_zero_add, ← tsum_mul_left]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, add_zero, coeff_zero_X_mul,
      zero_add, coeff_succ_X_mul, pow_zero, mul_one]
    congr 1
    ext m
    ring
  · rw [coeff_succ_X_mul, coeff_recenter, coeff_recenter, coeff_recenter,
      (summable_recenter hXg hc (j + 1)).tsum_eq_zero_add,
      (summable_recenter hg hc j).tsum_eq_zero_add, ← tsum_mul_left]
    have hs1 := (summable_recenter hg hc (j + 1)).mul_left c
    have hs2 := (summable_nat_add_iff 1).mpr (summable_recenter hg hc j)
    rw [add_left_comm (∑' x : ℕ, c * _), ← hs1.tsum_add hs2]
    have e0 : ((0 + (j + 1)).choose (j + 1) : ℂ_[p]) * coeff (0 + (j + 1)) (X * g) * c ^ 0
        = ((0 + j).choose j : ℂ_[p]) * coeff (0 + j) g * c ^ 0 := by
      rw [zero_add, zero_add, Nat.choose_self, Nat.choose_self, coeff_succ_X_mul]
    rw [e0]
    congr 1
    congr 1
    ext n
    have i1 : n + 1 + (j + 1) = (n + j + 1) + 1 := by ring
    have i2 : n + 1 + j = n + j + 1 := by ring
    have i3 : n + (j + 1) = n + j + 1 := by ring
    rw [i1, i2, i3, coeff_succ_X_mul, Nat.choose_succ_succ, Nat.cast_add, pow_succ]
    ring

/-- Recentring `P · g`, for a polynomial `P`, gives `P(c + X) · g(c + T)`. -/
theorem recenter_coe_mul (P : Polynomial ℂ_[p]) (hg : BddCoeff g) (hc : ‖c‖ < 1) :
    recenter c ((P : PowerSeries ℂ_[p]) * g) =
      ((Polynomial.taylor c P : Polynomial ℂ_[p]) : PowerSeries ℂ_[p]) * recenter c g := by
  induction P using Polynomial.induction_on with
  | C a => rw [Polynomial.coe_C, recenter_C_mul, Polynomial.taylor_C, Polynomial.coe_C]
  | add P Q hP hQ =>
    rw [Polynomial.coe_add, add_mul, recenter_add (hg.coe_mul P) (hg.coe_mul Q) hc, hP, hQ,
      map_add, Polynomial.coe_add, add_mul]
  | monomial n a ih =>
    have e1 : ((Polynomial.C a * Polynomial.X ^ (n + 1) : Polynomial ℂ_[p]) :
          PowerSeries ℂ_[p]) * g =
        X * (((Polynomial.C a * Polynomial.X ^ n : Polynomial ℂ_[p]) : PowerSeries ℂ_[p]) * g) := by
      simp only [Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X]
      ring
    rw [e1, recenter_X_mul (hg.coe_mul _) hc, ih,
      show (Polynomial.C a * Polynomial.X ^ (n + 1) : Polynomial ℂ_[p]) =
        Polynomial.C a * Polynomial.X ^ n * Polynomial.X by ring,
      Polynomial.taylor_mul _ _ Polynomial.X, Polynomial.taylor_X, Polynomial.coe_mul,
      Polynomial.coe_add, Polynomial.coe_X, Polynomial.coe_C]
    ring

/-- Recentring commutes with the derivative. -/
theorem recenter_derivative (c : ℂ_[p]) (g : PowerSeries ℂ_[p]) :
    recenter c (d⁄dX g) = d⁄dX (recenter c g) := by
  ext i
  rw [coeff_derivative, coeff_recenter, coeff_recenter, ← tsum_mul_right]
  congr 1
  ext m
  rw [coeff_derivative]
  have key : ((m + i).choose i : ℂ_[p]) * ((m + i : ℕ) + 1 : ℂ_[p]) =
      ((m + (i + 1)).choose (i + 1) : ℂ_[p]) * ((i : ℂ_[p]) + 1) := by
    have := Nat.add_one_mul_choose_eq (m + i) i
    rw [mul_comm] at this
    exact_mod_cast this
  push_cast at key ⊢
  rw [show m + (i + 1) = m + i + 1 by ring] at key ⊢
  linear_combination coeff (m + i + 1) g * c ^ m * key

/-- Recentring an integral series at `‖c‖ < 1` gives an integral series. -/
theorem norm_coeff_recenter_le_one (hg : ∀ m, ‖coeff m g‖ ≤ 1) (hc : ‖c‖ < 1) (i : ℕ) :
    ‖coeff i (recenter c g)‖ ≤ 1 := by
  rw [coeff_recenter]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg zero_le_one fun m ↦ ?_
  rw [norm_mul, norm_mul, norm_pow]
  calc ‖(((m + i).choose i : ℕ) : ℂ_[p])‖ * ‖coeff (m + i) g‖ * ‖c‖ ^ m ≤ 1 * 1 * 1 := by
        gcongr
        · exact norm_natCast_le_one _
        · exact hg _
        · exact pow_le_one₀ (norm_nonneg c) hc.le
    _ = 1 := by ring

/-- Recentring an integral series at `c` moves each coefficient by at most `‖c‖`. -/
theorem norm_coeff_recenter_sub_le (hg : ∀ m, ‖coeff m g‖ ≤ 1) (hc : ‖c‖ < 1) (i : ℕ) :
    ‖coeff i (recenter c g) - coeff i g‖ ≤ ‖c‖ := by
  rw [coeff_recenter, (summable_recenter ⟨1, hg⟩ hc i).tsum_eq_zero_add]
  simp only [zero_add, Nat.choose_self, Nat.cast_one, one_mul, pow_zero, mul_one,
    add_sub_cancel_left]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (norm_nonneg c) fun m ↦ ?_
  rw [norm_mul, norm_mul, norm_pow]
  have h3 : ‖c‖ ^ (m + 1) ≤ ‖c‖ := by
    simpa using pow_le_pow_of_le_one (norm_nonneg c) hc.le (by omega : 1 ≤ m + 1)
  calc ‖(((m + 1 + i).choose i : ℕ) : ℂ_[p])‖ * ‖coeff (m + 1 + i) g‖ * ‖c‖ ^ (m + 1)
      ≤ 1 * 1 * ‖c‖ :=
        mul_le_mul (mul_le_mul (norm_natCast_le_one _) (hg _) (norm_nonneg _) zero_le_one) h3
          (by positivity) (by norm_num)
    _ = ‖c‖ := by ring

/-! ### Series over `𝒪` and the hypotheses of D3.1 -/

/-- A power series over `𝒪 = 𝒪_{ℂ_p}`, viewed over `ℂ_p`. -/
abbrev toC (f : PowerSeries 𝒪) : PowerSeries ℂ_[p] := PowerSeries.map (PadicComplexInt p).subtype f

/-- The coefficients of `toC f`. -/
theorem coeff_toC (f : PowerSeries 𝒪) (n : ℕ) :
    coeff n (toC f) = ((coeff n f : 𝒪) : ℂ_[p]) := by
  simp [toC]

/-- The coefficients of `toC f` are integral. -/
theorem norm_coeff_toC_le_one (f : PowerSeries 𝒪) (n : ℕ) : ‖coeff n (toC f)‖ ≤ 1 := by
  rw [coeff_toC]; exact norm_coe_le_one _

/-- `toC f` has bounded coefficients. -/
theorem bddCoeff_toC (f : PowerSeries 𝒪) : BddCoeff (toC f) := ⟨1, norm_coeff_toC_le_one f⟩

/-- **The hypotheses of D3.1** (draft §3 l.95–102) on a power series `a = Σ a_m t^m` over
`𝒪 = 𝒪_{ℂ_p}`: `2 ≤ b < p`, `a_1, …, a_{b−1} ∈ 𝔪` and `a_b` a unit. In the draft, `a` is the
expansion of a Kummer function at a zero of order `b − 1` of `dā/ā`. -/
structure Cond (b : ℕ) (a : PowerSeries 𝒪) : Prop where
  /-- `2 ≤ b`. -/
  two_le : 2 ≤ b
  /-- `b < p`. -/
  lt : b < p
  /-- `a_1, …, a_{b−1} ∈ 𝔪`. -/
  coeff_mem : ∀ m, 1 ≤ m → m < b → coeff m a ∈ maximalIdeal 𝒪
  /-- `a_b` is a unit. -/
  coeff_notMem : coeff b a ∉ maximalIdeal 𝒪

/-- **The Taylor coefficients** of `a` at `c` (draft §3 l.104):
`a(c + t) = Σ_i a_i(c) t^i` with `a_i(c) = Σ_m C(m, i) a_m c^{m−i}`, written here as
`Σ_m C(m + i, i) a_{m+i} c^m`. -/
def taylorCoeff (a : PowerSeries 𝒪) (c : ℂ_[p]) (i : ℕ) : ℂ_[p] :=
  ∑' m : ℕ, ((m + i).choose i : ℂ_[p]) * ((coeff (m + i) a : 𝒪) : ℂ_[p]) * c ^ m

/-- The Taylor coefficients are the coefficients of the recentred series. -/
theorem taylorCoeff_eq (a : PowerSeries 𝒪) (c : ℂ_[p]) (i : ℕ) :
    taylorCoeff a c i = coeff i (recenter c (toC a)) := by
  simp only [taylorCoeff, coeff_recenter, coeff_toC]

/-- **The oscillation** `q_c(r) = max_{1≤i≤b} ‖a_i(c)‖ r^i` (draft §3 l.106–111). -/
def oscillation (b : ℕ) (a : PowerSeries 𝒪) (c : ℂ_[p]) (r : ℝ) : ℝ :=
  ((Finset.Icc 1 b).sup fun i ↦ ‖taylorCoeff a c i‖₊ * r.toNNReal ^ i : NNReal)

open scoped Classical in
/-- **The top index** `d`: the largest `1 ≤ i ≤ b` with `‖a_i(c)‖ r^i = q_c(r)` (draft §3
l.113). -/
def topIndex (b : ℕ) (a : PowerSeries 𝒪) (c : ℂ_[p]) (r : ℝ) : ℕ :=
  Nat.findGreatest (fun i ↦ 1 ≤ i ∧ ‖taylorCoeff a c i‖ * r ^ i = oscillation b a c r) b

variable {b : ℕ} {a : PowerSeries (PadicComplexInt p)} {r : ℝ}

/-- `q_c(r) ≥ 0`. -/
theorem oscillation_nonneg : 0 ≤ oscillation b a c r := NNReal.coe_nonneg _

/-- Each term `‖a_i(c)‖ r^i`, `1 ≤ i ≤ b`, is at most `q_c(r)`. -/
theorem le_oscillation (hr : 0 ≤ r) {i : ℕ} (hi : 1 ≤ i) (hib : i ≤ b) :
    ‖taylorCoeff a c i‖ * r ^ i ≤ oscillation b a c r := by
  have := Finset.le_sup (f := fun i ↦ ‖taylorCoeff a c i‖₊ * r.toNNReal ^ i)
    (Finset.mem_Icc.mpr ⟨hi, hib⟩)
  have h2 := NNReal.coe_le_coe.mpr this
  simpa [oscillation, Real.coe_toNNReal _ hr] using h2

/-- The maximum `q_c(r)` is attained. -/
theorem exists_eq_oscillation (hb : 1 ≤ b) (hr : 0 ≤ r) :
    ∃ i, 1 ≤ i ∧ i ≤ b ∧ ‖taylorCoeff a c i‖ * r ^ i = oscillation b a c r := by
  obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_sup (Finset.Icc 1 b)
    ⟨b, Finset.mem_Icc.mpr ⟨hb, le_rfl⟩⟩ (fun i ↦ ‖taylorCoeff a c i‖₊ * r.toNNReal ^ i)
  refine ⟨i, (Finset.mem_Icc.mp hi).1, (Finset.mem_Icc.mp hi).2, ?_⟩
  have h2 := congrArg (fun x : NNReal ↦ (x : ℝ)) heq
  simp only [oscillation] at h2 ⊢
  rw [h2]
  simp [Real.coe_toNNReal _ hr]

/-- The top index attains the maximum. -/
theorem topIndex_spec (hb : 1 ≤ b) (hr : 0 ≤ r) :
    1 ≤ topIndex b a c r ∧
      ‖taylorCoeff a c (topIndex b a c r)‖ * r ^ topIndex b a c r = oscillation b a c r := by
  classical
  obtain ⟨i, hi1, hib, hi⟩ := exists_eq_oscillation (a := a) (c := c) hb hr
  exact Nat.findGreatest_spec (P := fun i ↦ 1 ≤ i ∧
    ‖taylorCoeff a c i‖ * r ^ i = oscillation b a c r) hib ⟨hi1, hi⟩

/-- The top index is at most `b`. -/
theorem topIndex_le : topIndex b a c r ≤ b := Nat.findGreatest_le _

/-- Indices between the top index and `b` don't attain the maximum. -/
theorem lt_oscillation_of_topIndex_lt (hr : 0 ≤ r) {i : ℕ} (hi : topIndex b a c r < i)
    (hib : i ≤ b) : ‖taylorCoeff a c i‖ * r ^ i < oscillation b a c r := by
  classical
  have h1 : 1 ≤ i := by
    have := (Nat.zero_le (topIndex b a c r)).trans_lt hi
    omega
  have hn := Nat.findGreatest_is_greatest (P := fun i ↦ 1 ≤ i ∧
    ‖taylorCoeff a c i‖ * r ^ i = oscillation b a c r) hi hib
  exact lt_of_le_of_ne (le_oscillation hr h1 hib) fun h ↦ hn ⟨h1, h⟩

/-! ### Bounds on the Taylor coefficients -/

/-- The Taylor coefficients at `‖c‖ < 1` are integral. -/
theorem norm_taylorCoeff_le_one (hc : ‖c‖ < 1) (i : ℕ) : ‖taylorCoeff a c i‖ ≤ 1 := by
  rw [taylorCoeff_eq]; exact norm_coeff_recenter_le_one (norm_coeff_toC_le_one a) hc i

/-- The Taylor coefficient in degree `b` is a unit at every `c ∈ 𝔪` (draft §3 l.105). -/
theorem norm_taylorCoeff_b (h : Cond b a) (hc : ‖c‖ < 1) : ‖taylorCoeff a c b‖ = 1 := by
  have hb1 : ‖((coeff b a : 𝒪) : ℂ_[p])‖ = 1 :=
    le_antisymm (norm_coe_le_one _) (not_lt.mp ((mem_maximalIdeal_iff _).not.mp h.coeff_notMem))
  have hsub := norm_coeff_recenter_sub_le (norm_coeff_toC_le_one a) hc b
  rw [← taylorCoeff_eq, coeff_toC] at hsub
  have hlt : ‖taylorCoeff a c b - ((coeff b a : 𝒪) : ℂ_[p])‖ < ‖((coeff b a : 𝒪) : ℂ_[p])‖ := by
    rw [hb1]; exact hsub.trans_lt hc
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne
  rw [sub_add_cancel, hb1, max_eq_right (hlt.le.trans hb1.le)] at this
  exact this

/-- `r^b ≤ q_c(r)`. -/
theorem pow_le_oscillation (h : Cond b a) (hc : ‖c‖ < 1) (hr : 0 ≤ r) :
    r ^ b ≤ oscillation b a c r := by
  have := le_oscillation (a := a) (c := c) (i := b) hr (by have := h.two_le; omega) le_rfl
  rwa [norm_taylorCoeff_b h hc, one_mul] at this

/-- `q_c(r) ≤ r`. -/
theorem oscillation_le (hc : ‖c‖ < 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    oscillation b a c r ≤ r := by
  have : ((Finset.Icc 1 b).sup fun i ↦ ‖taylorCoeff a c i‖₊ * r.toNNReal ^ i : NNReal)
      ≤ r.toNNReal := by
    refine Finset.sup_le fun i hi ↦ ?_
    have hi1 := (Finset.mem_Icc.mp hi).1
    have h1 : ‖taylorCoeff a c i‖₊ ≤ 1 := by
      rw [← NNReal.coe_le_coe]; exact norm_taylorCoeff_le_one hc i
    have h2 : r.toNNReal ^ i ≤ r.toNNReal ^ 1 :=
      pow_le_pow_of_le_one (by positivity) (Real.toNNReal_le_one.mpr hr1) hi1
    calc ‖taylorCoeff a c i‖₊ * r.toNNReal ^ i ≤ 1 * r.toNNReal ^ 1 := by gcongr
      _ = r.toNNReal := by ring
  have h2 := NNReal.coe_le_coe.mpr this
  rwa [Real.coe_toNNReal _ hr0] at h2

/-- The terms of degree above `b` are strictly below `q_c(r)`. -/
theorem norm_taylorCoeff_mul_pow_lt_of_lt (h : Cond b a) (hc : ‖c‖ < 1) (hr0 : 0 < r)
    (hr1 : r < 1) {i : ℕ} (hi : b < i) : ‖taylorCoeff a c i‖ * r ^ i < oscillation b a c r :=
  calc ‖taylorCoeff a c i‖ * r ^ i ≤ 1 * r ^ i := by
        gcongr; exact norm_taylorCoeff_le_one hc i
    _ = r ^ i := one_mul _
    _ < r ^ b := pow_lt_pow_right_of_lt_one₀ hr0 hr1 hi
    _ ≤ oscillation b a c r := pow_le_oscillation h hc hr0.le

/-- Every `‖a_i(c)‖ r^i` with `i ≥ 1` is at most `q_c(r)` (draft §3 l.108: "the maximum uses
only the first `b` terms"). -/
theorem norm_taylorCoeff_mul_pow_le (h : Cond b a) (hc : ‖c‖ < 1) (hr0 : 0 < r) (hr1 : r < 1)
    {i : ℕ} (hi : 1 ≤ i) : ‖taylorCoeff a c i‖ * r ^ i ≤ oscillation b a c r := by
  rcases le_or_gt i b with hib | hib
  · exact le_oscillation hr0.le hi hib
  · exact (norm_taylorCoeff_mul_pow_lt_of_lt h hc hr0 hr1 hib).le

/-- Past the top index `d`, every `‖a_i(c)‖ r^i` is strictly smaller than `q_c(r)`: after scaling
the reduction of `a(c + t) − a(c)` on `D(c, r)` is a polynomial of degree `d` (draft §3
l.113–115). -/
theorem norm_taylorCoeff_mul_pow_lt (h : Cond b a) (hc : ‖c‖ < 1) (hr0 : 0 < r) (hr1 : r < 1)
    {i : ℕ} (hi : topIndex b a c r < i) : ‖taylorCoeff a c i‖ * r ^ i < oscillation b a c r := by
  rcases le_or_gt i b with hib | hib
  · exact lt_oscillation_of_topIndex_lt hr0.le hi hib
  · exact norm_taylorCoeff_mul_pow_lt_of_lt h hc hr0 hr1 hib

/-! ### The recentred derivative is distinguished of degree `d − 1` -/

/-- The coefficients of `a'(c + T)`: `(i + 1) a_{i+1}(c)`. -/
theorem coeff_recenter_derivative (a : PowerSeries 𝒪) (c : ℂ_[p]) (i : ℕ) :
    coeff i (recenter c (d⁄dX (toC a))) = taylorCoeff a c (i + 1) * ((i : ℂ_[p]) + 1) := by
  rw [recenter_derivative, coeff_derivative, taylorCoeff_eq]

/-- The weighted coefficients of `a'(c + T)` are at most `q_c(r)/r`. -/
theorem norm_coeff_recenter_derivative_le (h : Cond b a) (hc : ‖c‖ < 1) (hr0 : 0 < r)
    (hr1 : r < 1) (m : ℕ) :
    ‖coeff m (recenter c (d⁄dX (toC a)))‖ * r ^ m ≤ oscillation b a c r / r := by
  rw [le_div_iff₀ hr0, coeff_recenter_derivative, norm_mul, mul_assoc, ← pow_succ]
  have h1 : ‖(m : ℂ_[p]) + 1‖ ≤ 1 := by exact_mod_cast norm_natCast_le_one (p := p) (m + 1)
  calc ‖taylorCoeff a c (m + 1)‖ * ‖(m : ℂ_[p]) + 1‖ * r ^ (m + 1)
      ≤ ‖taylorCoeff a c (m + 1)‖ * 1 * r ^ (m + 1) := by gcongr
    _ = ‖taylorCoeff a c (m + 1)‖ * r ^ (m + 1) := by ring
    _ ≤ oscillation b a c r := norm_taylorCoeff_mul_pow_le h hc hr0 hr1 (by omega)

/-- `a'(c + T)` is distinguished of degree `d − 1` at radius `r`, with Gauss norm `q_c(r)/r`. -/
theorem isDistinguished_recenter_derivative (h : Cond b a) (hc : ‖c‖ < 1) (hr0 : 0 < r)
    (hr1 : r < 1) :
    TauCeti.PowerSeries.IsDistinguished r (topIndex b a c r - 1)
      (recenter c (d⁄dX (toC a))) ∧
    (recenter c (d⁄dX (toC a))).gaussNorm norm r = oscillation b a c r / r := by
  have hb1 : 1 ≤ b := by have := h.two_le; omega
  obtain ⟨hd1, hd⟩ := topIndex_spec (a := a) (c := c) hb1 hr0.le
  set d := topIndex b a c r with hdef
  have hdp : ‖((d - 1 : ℕ) : ℂ_[p]) + 1‖ = 1 := by
    have : ((d - 1 : ℕ) : ℂ_[p]) + 1 = ((d : ℕ) : ℂ_[p]) := by
      rw [Nat.cast_sub hd1, Nat.cast_one, sub_add_cancel]
    rw [this]
    exact norm_natCast_eq_one (Nat.not_dvd_of_pos_of_lt hd1 (topIndex_le.trans_lt h.lt))
  have hs : ‖coeff (d - 1) (recenter c (d⁄dX (toC a)))‖ * r ^ (d - 1) =
      oscillation b a c r / r := by
    rw [eq_div_iff hr0.ne', coeff_recenter_derivative, norm_mul, hdp, mul_one, mul_assoc,
      ← pow_succ, Nat.sub_add_cancel hd1, hd]
  have hgn : (recenter c (d⁄dX (toC a))).gaussNorm norm r = oscillation b a c r / r := by
    rw [TauCeti.PowerSeries.gaussNorm_eq_of_forall_le (s := d - 1) fun m ↦ ?_, hs]
    rw [hs]; exact norm_coeff_recenter_derivative_le h hc hr0 hr1 m
  refine ⟨⟨by rw [hs, hgn], fun m hm ↦ ?_⟩, hgn⟩
  rw [hgn, lt_div_iff₀ hr0, coeff_recenter_derivative, norm_mul, mul_assoc, ← pow_succ]
  have h1 : ‖(m : ℂ_[p]) + 1‖ ≤ 1 := by exact_mod_cast norm_natCast_le_one (p := p) (m + 1)
  calc ‖taylorCoeff a c (m + 1)‖ * ‖(m : ℂ_[p]) + 1‖ * r ^ (m + 1)
      ≤ ‖taylorCoeff a c (m + 1)‖ * 1 * r ^ (m + 1) := by gcongr
    _ = ‖taylorCoeff a c (m + 1)‖ * r ^ (m + 1) := by ring
    _ < oscillation b a c r := norm_taylorCoeff_mul_pow_lt h hc hr0 hr1 (by omega)

/-! ### Gauss norms of linear factors, of their products and of units -/

/-- In an ultrametric field, `‖x‖ = ‖y‖` if `‖x − y‖ < ‖y‖`. -/
theorem norm_eq_of_norm_sub_lt {x y : ℂ_[p]} (h : ‖x - y‖ < ‖y‖) : ‖x‖ = ‖y‖ := by
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne
  rwa [sub_add_cancel, max_eq_right h.le] at this

/-- An integral series with unit constant term is distinguished of degree `0` and Gauss norm `1` at
radius `r < 1`. -/
theorem isDistinguished_zero_of_norm (hg : ∀ m, ‖coeff m g‖ ≤ 1) (h0 : ‖coeff 0 g‖ = 1)
    (hr0 : 0 < r) (hr1 : r < 1) :
    TauCeti.PowerSeries.IsDistinguished r 0 g ∧ g.gaussNorm norm r = 1 := by
  have hgn : g.gaussNorm norm r = 1 := by
    rw [TauCeti.PowerSeries.gaussNorm_eq_of_forall_le (s := 0) fun m ↦ ?_, h0, pow_zero, mul_one]
    rw [h0, pow_zero, mul_one]
    calc ‖coeff m g‖ * r ^ m ≤ 1 * 1 := by
          gcongr
          · exact hg m
          · exact pow_le_one₀ hr0.le hr1.le
      _ = 1 := by ring
  refine ⟨⟨by rw [hgn, h0, pow_zero, mul_one], fun m hm ↦ ?_⟩, hgn⟩
  rw [hgn]
  calc ‖coeff m g‖ * r ^ m ≤ 1 * r ^ m := by gcongr; exact hg m
    _ = r ^ m := one_mul _
    _ < 1 := pow_lt_one₀ hr0.le hr1 (by omega)

/-- `X − w` is distinguished of degree `1` if `‖w‖ ≤ r` and `0` otherwise, with Gauss norm `max(r,
‖w‖)`. -/
theorem isDistinguished_X_sub_C (w : ℂ_[p]) (hr : 0 < r) :
    TauCeti.PowerSeries.IsDistinguished r (if ‖w‖ ≤ r then 1 else 0)
      (X - C w : PowerSeries ℂ_[p]) ∧
    (X - C w : PowerSeries ℂ_[p]).gaussNorm norm r = max r ‖w‖ := by
  have hco : ∀ m, ‖coeff m (X - C w : PowerSeries ℂ_[p])‖ =
      if m = 1 then 1 else if m = 0 then ‖w‖ else 0 := by
    intro m
    rcases m with _ | _ | m <;> simp [coeff_X]
  split_ifs with hw
  · have hgn : (X - C w : PowerSeries ℂ_[p]).gaussNorm norm r = r := by
      rw [TauCeti.PowerSeries.gaussNorm_eq_of_forall_le (s := 1) fun m ↦ ?_, hco]
      · simp
      · rw [hco, hco]
        rcases m with _ | _ | m
        · simpa using hw
        · simp
        · simpa using hr.le
    rw [hgn, max_eq_left hw]
    refine ⟨⟨by rw [hco, hgn]; simp, fun m hm ↦ ?_⟩, rfl⟩
    rw [hco, hgn]
    simp only [show m ≠ 1 by omega, show m ≠ 0 by omega, ↓reduceIte, zero_mul]
    exact hr
  · have hw' : r < ‖w‖ := not_le.mp hw
    have hgn : (X - C w : PowerSeries ℂ_[p]).gaussNorm norm r = ‖w‖ := by
      rw [TauCeti.PowerSeries.gaussNorm_eq_of_forall_le (s := 0) fun m ↦ ?_, hco]
      · simp
      · rw [hco, hco]
        rcases m with _ | _ | m
        · simp
        · simpa using hw'.le
        · simp
    rw [hgn, max_eq_right hw'.le]
    refine ⟨⟨by rw [hco, hgn]; simp, fun m hm ↦ ?_⟩, rfl⟩
    rw [hco, hgn]
    rcases m with _ | _ | m
    · omega
    · simpa using hw'
    · simpa using hr.trans hw'

/-- `∏ (X − w)` is distinguished of degree `#{w : ‖w‖ ≤ r}`, with Gauss norm `∏ max(r, ‖w‖)`. -/
theorem isDistinguished_prod (W : Multiset ℂ_[p]) (hr0 : 0 < r) (hr1 : r < 1) :
    TauCeti.PowerSeries.IsDistinguished r (W.filter fun w ↦ ‖w‖ ≤ r).card
      (W.map fun w ↦ (X - C w : PowerSeries ℂ_[p])).prod ∧
    (W.map fun w ↦ (X - C w : PowerSeries ℂ_[p])).prod.gaussNorm norm r =
      (W.map fun w ↦ max r ‖w‖).prod := by
  classical
  induction W using Multiset.induction_on with
  | empty =>
    simp only [Multiset.filter_zero, Multiset.card_zero, Multiset.map_zero, Multiset.prod_zero]
    exact isDistinguished_zero_of_norm (fun m ↦ by rw [coeff_one]; split_ifs <;> simp)
      (by simp) hr0 hr1
  | cons w W ih =>
    obtain ⟨h1, h2⟩ := isDistinguished_X_sub_C w hr0
    obtain ⟨ih1, ih2⟩ := ih
    have hm := h1.mul ih1 hr0
    have hn := h1.norm_coeff_mul_mul_pow_eq_gaussNorm_mul ih1 hr0
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.filter_cons, Multiset.card_add]
    have hcard : Multiset.card (if ‖w‖ ≤ r then ({w} : Multiset ℂ_[p]) else 0) =
        if ‖w‖ ≤ r then 1 else 0 := by split_ifs <;> simp
    rw [hcard]
    refine ⟨hm, ?_⟩
    rw [← hm.norm_coeff_mul_pow_eq, hn, h2, ih2]

/-- Taylor shift of a product of linear factors. -/
theorem coe_taylor_prod (Z : Multiset ℂ_[p]) (c : ℂ_[p]) :
    ((Polynomial.taylor c ((Z.map fun z ↦ Polynomial.X - Polynomial.C z).prod) :
        Polynomial ℂ_[p]) : PowerSeries ℂ_[p]) =
      ((Z.map fun z ↦ z - c).map fun w ↦ (X - C w : PowerSeries ℂ_[p])).prod := by
  induction Z using Multiset.induction_on with
  | empty => simp
  | cons z Z ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Polynomial.taylor_mul, Polynomial.coe_mul,
      ih]
    congr 1
    simp [Polynomial.taylor_X, Polynomial.taylor_C]
    ring

/-! ### The key computation -/

/-- The coefficient map `𝒪 → ℂ_p`. -/
abbrev ι : 𝒪 →+* ℂ_[p] := (PadicComplexInt p).subtype

/-- `toC` commutes with the derivative. -/
theorem toC_derivative (f : PowerSeries 𝒪) : toC (d⁄dX f) = d⁄dX (toC f) := by
  ext n
  simp [toC, coeff_derivative]

/-- **The key computation.** Let `a' = P · u` with `P` monic over `𝒪` and `u` a unit of `𝒪⟦X⟧`,
and let `Z` be the roots of `P` in `ℂ_p`. For `‖c‖ < 1` and `0 < r < 1`, the number of roots in
`D(c, r)` is `d − 1`, and `q_c(r) = r · ∏_{z ∈ Z} max(r, ‖z − c‖)`. -/
theorem key (h : Cond b a) {P : Polynomial 𝒪} {u : PowerSeries 𝒪} (hP : P.Monic)
    (hu : IsUnit u) (heq : d⁄dX a = (P : PowerSeries 𝒪) * u) (hc : ‖c‖ < 1) (hr0 : 0 < r)
    (hr1 : r < 1) :
    topIndex b a c r - 1 = ((P.map ι).roots.filter fun z ↦ ‖z - c‖ ≤ r).card ∧
      oscillation b a c r = r * ((P.map ι).roots.map fun z ↦ max r ‖z - c‖).prod := by
  set Z := (P.map ι).roots with hZ
  have hPm : (P.map ι).Monic := hP.map ι
  have hsplit : (Z.map fun z ↦ Polynomial.X - Polynomial.C z).prod = P.map ι :=
    Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hPm
      (IsAlgClosed.card_roots_eq_natDegree)
  have hmap : d⁄dX (toC a) = ((P.map ι : Polynomial ℂ_[p]) : PowerSeries ℂ_[p]) * toC u := by
    rw [← toC_derivative, heq, toC, map_mul, Polynomial.polynomial_map_coe]
  have hrec : recenter c (d⁄dX (toC a)) =
      ((Z.map fun z ↦ z - c).map fun w ↦ (X - C w : PowerSeries ℂ_[p])).prod *
        recenter c (toC u) := by
    rw [hmap, recenter_coe_mul _ (bddCoeff_toC u) hc, ← hsplit, coe_taylor_prod]
  -- the recentred unit
  have hu0 : ‖coeff 0 (toC u)‖ = 1 := by
    rw [coeff_toC, ← isUnit_iff_norm_eq_one, coeff_zero_eq_constantCoeff_apply]
    exact (PowerSeries.isUnit_iff_constantCoeff.mp hu)
  have hR0 : ‖coeff 0 (recenter c (toC u))‖ = 1 := by
    rw [← hu0]
    refine norm_eq_of_norm_sub_lt ?_
    rw [hu0]
    exact (norm_coeff_recenter_sub_le (norm_coeff_toC_le_one u) hc 0).trans_lt hc
  obtain ⟨hU1, hU2⟩ := isDistinguished_zero_of_norm
    (norm_coeff_recenter_le_one (norm_coeff_toC_le_one u) hc) hR0 hr0 hr1
  obtain ⟨hW1, hW2⟩ := isDistinguished_prod (Z.map fun z ↦ z - c) hr0 hr1
  have hprod := hW1.mul hU1 hr0
  have hn := hW1.norm_coeff_mul_mul_pow_eq_gaussNorm_mul hU1 hr0
  rw [← hrec] at hprod hn
  obtain ⟨hD1, hD2⟩ := isDistinguished_recenter_derivative (c := c) h hc hr0 hr1
  refine ⟨?_, ?_⟩
  · rw [hD1.unique hprod, add_zero, Multiset.filter_map, Multiset.card_map]
    rfl
  · rw [← hprod.norm_coeff_mul_pow_eq, hn, hW2, hU2, mul_one, Multiset.map_map] at hD2
    rw [eq_div_iff hr0.ne'] at hD2
    rw [← hD2, mul_comm]
    rfl

/-! ### (a) The Weierstrass factorization of `a'` -/

/-- An integral series is restricted at every radius `r < 1`. -/
theorem isRestricted_of_norm_le_one (hg : ∀ m, ‖coeff m g‖ ≤ 1) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    g.IsRestricted r := by
  rw [PowerSeries.isRestricted_iff']
  refine squeeze_zero (fun m ↦ by positivity) (fun m ↦ ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1)
  calc ‖coeff m g‖ * r ^ m ≤ 1 * r ^ m := by gcongr; exact hg m
    _ = r ^ m := one_mul _

/-- A series restricted at a radius is restricted at every smaller radius. -/
theorem isRestricted_of_le {r' : ℝ} (hg : g.IsRestricted r') (h0 : 0 ≤ r) (h : r ≤ r') :
    g.IsRestricted r := by
  rw [PowerSeries.isRestricted_iff'] at hg ⊢
  exact squeeze_zero (fun m ↦ by positivity) (fun m ↦ by gcongr) hg

/-- `toC` is injective. -/
theorem toC_injective : Function.Injective (toC (p := p)) := by
  intro f g hfg
  ext n
  have := congrArg (coeff n) hfg
  rw [coeff_toC, coeff_toC] at this
  exact this

/-- `‖a_b‖ = 1`. -/
theorem norm_coeff_b_eq_one (h : Cond b a) : ‖((coeff b a : 𝒪) : ℂ_[p])‖ = 1 :=
  le_antisymm (norm_coe_le_one _) (not_lt.mp ((mem_maximalIdeal_iff _).not.mp h.coeff_notMem))

/-- Near the boundary, `a'` is distinguished of degree `b − 1`, with Gauss norm `r^{b−1}`. -/
theorem isDistinguished_derivative (h : Cond b a) (hr0 : 0 < r) (hr1 : r < 1)
    (hM : ∀ m, 1 ≤ m → m < b → ‖((coeff m a : 𝒪) : ℂ_[p])‖ < r ^ b) :
    TauCeti.PowerSeries.IsDistinguished r (b - 1) (d⁄dX (toC a)) ∧
      (d⁄dX (toC a)).gaussNorm norm r = r ^ (b - 1) := by
  have hb2 := h.two_le
  have hcoeff : ∀ m, ‖coeff m (d⁄dX (toC a))‖ =
      ‖((coeff (m + 1) a : 𝒪) : ℂ_[p])‖ * ‖(m : ℂ_[p]) + 1‖ := by
    intro m
    rw [coeff_derivative, coeff_toC, norm_mul]
  have hnat : ∀ m : ℕ, ‖(m : ℂ_[p]) + 1‖ ≤ 1 := fun m ↦ by
    exact_mod_cast norm_natCast_le_one (p := p) (m + 1)
  have hs : ‖coeff (b - 1) (d⁄dX (toC a))‖ * r ^ (b - 1) = r ^ (b - 1) := by
    rw [hcoeff, Nat.sub_add_cancel (by omega : 1 ≤ b), norm_coeff_b_eq_one h, one_mul]
    have : ((b - 1 : ℕ) : ℂ_[p]) + 1 = (b : ℂ_[p]) := by
      rw [Nat.cast_sub (by omega), Nat.cast_one, sub_add_cancel]
    rw [this, norm_natCast_eq_one (Nat.not_dvd_of_pos_of_lt (by omega) h.lt), one_mul]
  have hr1' : r ^ (b - 1) ≤ 1 := pow_le_one₀ hr0.le hr1.le
  have hle : ∀ m, ‖coeff m (d⁄dX (toC a))‖ * r ^ m ≤ r ^ (b - 1) := by
    intro m
    rcases lt_trichotomy m (b - 1) with hm | hm | hm
    · rw [hcoeff]
      calc ‖((coeff (m + 1) a : 𝒪) : ℂ_[p])‖ * ‖(m : ℂ_[p]) + 1‖ * r ^ m
          ≤ ‖((coeff (m + 1) a : 𝒪) : ℂ_[p])‖ * 1 * 1 := by
            gcongr
            · exact hnat m
            · exact pow_le_one₀ hr0.le hr1.le
        _ ≤ r ^ (b - 1) := by
            rw [mul_one, mul_one]
            exact (hM (m + 1) (by omega) (by omega)).le.trans
              (pow_le_pow_of_le_one hr0.le hr1.le (by omega))
    · rw [hm]; exact hs.le
    · rw [hcoeff]
      calc ‖((coeff (m + 1) a : 𝒪) : ℂ_[p])‖ * ‖(m : ℂ_[p]) + 1‖ * r ^ m ≤ 1 * 1 * r ^ m := by
            gcongr
            · exact norm_coe_le_one _
            · exact hnat m
        _ ≤ r ^ (b - 1) := by
            rw [one_mul, one_mul]; exact pow_le_pow_of_le_one hr0.le hr1.le hm.le
  have hgn : (d⁄dX (toC a)).gaussNorm norm r = r ^ (b - 1) := by
    rw [TauCeti.PowerSeries.gaussNorm_eq_of_forall_le (s := b - 1)
      fun m ↦ (hle m).trans hs.ge, hs]
  refine ⟨⟨by rw [hs, hgn], fun m hm ↦ ?_⟩, hgn⟩
  rw [hgn, hcoeff]
  calc ‖((coeff (m + 1) a : 𝒪) : ℂ_[p])‖ * ‖(m : ℂ_[p]) + 1‖ * r ^ m ≤ 1 * 1 * r ^ m := by
        gcongr
        · exact norm_coe_le_one _
        · exact hnat m
    _ < r ^ (b - 1) := by
        rw [one_mul, one_mul]; exact pow_lt_pow_right_of_lt_one₀ hr0 hr1 hm

/-- A radius `r₀ < 1` with `‖a_m‖ < r₀^b` for `1 ≤ m < b`. -/
theorem exists_radius (h : Cond b a) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ < 1 ∧
      ∀ m, 1 ≤ m → m < b → ‖((coeff m a : 𝒪) : ℂ_[p])‖ < r₀ ^ b := by
  have hT : Tendsto (fun r : ℝ ↦ r ^ b) (𝓝[<] 1) (𝓝 1) := by
    simpa using ((continuous_pow b).tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
  have hall : ∀ᶠ r in 𝓝[<] (1 : ℝ), ∀ m ∈ Finset.Ico 1 b,
      ‖((coeff m a : 𝒪) : ℂ_[p])‖ < r ^ b := by
    refine (Finset.eventually_all _).2 fun m hm ↦ hT.eventually (lt_mem_nhds ?_)
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hm
    exact (mem_maximalIdeal_iff _).1 (h.coeff_mem m h1 h2)
  obtain ⟨r, hr, hIoo⟩ := (hall.and (Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1))).exists
  exact ⟨r, hIoo.1, hIoo.2, fun m h1 h2 ↦ hr m (Finset.mem_Ico.mpr ⟨h1, h2⟩)⟩

/-- **D3.1 (a): the critical points by Weierstrass preparation** (draft §3 l.98–102). The
derivative `a'` is a distinguished polynomial `P` of degree `b − 1` times a unit of `𝒪⟦X⟧`. -/
theorem exists_isWeierstrassFactorization (h : Cond b a) :
    ∃ (P : Polynomial 𝒪) (u : PowerSeries 𝒪),
      (d⁄dX a).IsWeierstrassFactorization P u ∧ P.natDegree = b - 1 := by
  obtain ⟨r₀, h0, h1, hM⟩ := exists_radius h
  set f := d⁄dX (toC a) with hfdef
  have hf : ∀ m, ‖coeff m f‖ ≤ 1 := fun m ↦ by
    rw [hfdef, coeff_derivative, norm_mul]
    calc ‖coeff (m + 1) (toC a)‖ * ‖(m : ℂ_[p]) + 1‖ ≤ 1 * 1 := by
          gcongr
          · exact norm_coeff_toC_le_one a _
          · exact_mod_cast norm_natCast_le_one (p := p) (m + 1)
      _ = 1 := one_mul 1
  have hA : ∀ r, r₀ ≤ r → r < 1 → TauCeti.PowerSeries.IsDistinguished r (b - 1) f ∧
      f.gaussNorm norm r = r ^ (b - 1) := fun r hr hr1 ↦
    isDistinguished_derivative h (h0.trans_le hr) hr1
      fun m h1 h2 ↦ (hM m h1 h2).trans_le (pow_le_pow_left₀ h0.le hr b)
  obtain ⟨hA1, hA2⟩ := hA r₀ le_rfl h1
  obtain ⟨e, ω, he, hω, heq⟩ := hA1.exists_isUnit_isMonicOfDegree_mul_eq
    (Ne.isUnit hA1.coeff_ne_zero) h0 (isRestricted_of_norm_le_one hf h0.le h1)
  have hωb : ω.coeff (b - 1) = 1 := by
    rw [← hω.natDegree_eq]; exact hω.monic.coeff_natDegree
  -- the cofactor `e` has Gauss norm `1` at every radius in `[r₀, 1)`
  have hgn : ∀ r, r₀ ≤ r → r < 1 →
      (∀ i, ‖coeff i (e : PowerSeries ℂ_[p])‖ * r ^ i ≤ 1) ∧
        ‖coeff 0 (e : PowerSeries ℂ_[p])‖ = 1 := by
    intro r hr hr1
    have hr0 : 0 < r := h0.trans_le hr
    obtain ⟨hB1, hB2⟩ := hA r hr hr1
    obtain ⟨e', ω', he', hω', heq'⟩ := hB1.exists_isUnit_isMonicOfDegree_mul_eq
      (Ne.isUnit hB1.coeff_ne_zero) hr0 (isRestricted_of_norm_le_one hf hr0.le hr1)
    have he'd := TauCeti.PowerSeries.isDistinguished_zero_of_isUnit hr0 he'
    have hres : (e' : PowerSeries ℂ_[p]).IsRestricted r₀ := isRestricted_of_le e'.2 h0.le hr
    have he0 := he'd.norm_coeff_mul_pow_eq
    rw [pow_zero, mul_one] at he0
    have hle0 : ∀ m, ‖coeff m (e' : PowerSeries ℂ_[p])‖ * r₀ ^ m ≤
        ‖coeff m (e' : PowerSeries ℂ_[p])‖ * r ^ m := fun m ↦ by gcongr
    have he''d : TauCeti.PowerSeries.IsDistinguished r₀ 0 (e' : PowerSeries ℂ_[p]) := by
      have hb : ∀ m, ‖coeff m (e' : PowerSeries ℂ_[p])‖ * r₀ ^ m ≤
          ‖coeff 0 (e' : PowerSeries ℂ_[p])‖ * r₀ ^ 0 := fun m ↦ by
        rw [pow_zero, mul_one, he0]
        exact (hle0 m).trans (PowerSeries.le_gaussNorm norm r _ he'd.hasGaussNorm m)
      have hg0 := TauCeti.PowerSeries.gaussNorm_eq_of_forall_le hb
      refine ⟨hg0.symm, fun m hm ↦ ?_⟩
      rw [hg0, pow_zero, mul_one, he0]
      exact (hle0 m).trans_lt (he'd.norm_coeff_mul_pow_lt m hm)
    have he''u : IsUnit (⟨e', hres⟩ : PowerSeries.IsRestricted.subring (R := ℂ_[p]) r₀) :=
      (TauCeti.PowerSeries.isUnit_iff_isDistinguished_zero_and_isUnit_coeff_zero h0 _).2
        ⟨he''d, Ne.isUnit he''d.coeff_ne_zero⟩
    obtain ⟨hee, -⟩ := hA1.eq_and_eq_of_mul_eq_mul h0 he he''u hω hω' heq heq'
    have hcoe : (e : PowerSeries ℂ_[p]) = e' := congrArg Subtype.val hee
    have hω'd : TauCeti.PowerSeries.IsDistinguished r (b - 1) (ω' : PowerSeries ℂ_[p]) :=
      TauCeti.PowerSeries.IsDistinguished.of_isUnit_mul (by rw [heq']; exact hB1) hr0 he'
    have hω'b : (ω' : PowerSeries ℂ_[p]).coeff (b - 1) = 1 := by
      rw [Polynomial.coeff_coe, ← hω'.natDegree_eq]; exact hω'.monic.coeff_natDegree
    have hω'n : (ω' : PowerSeries ℂ_[p]).gaussNorm norm r = r ^ (b - 1) := by
      rw [← hω'd.norm_coeff_mul_pow_eq, hω'b, norm_one, one_mul]
    have hn := he'd.norm_coeff_mul_mul_pow_eq_gaussNorm_mul hω'd hr0
    rw [zero_add, heq', hB1.norm_coeff_mul_pow_eq, hB2, hω'n] at hn
    have hgE : (e' : PowerSeries ℂ_[p]).gaussNorm norm r = 1 := by
      have hpos : 0 < r ^ (b - 1) := pow_pos hr0 _
      field_simp at hn
      linarith
    rw [hcoe]
    exact ⟨fun i ↦ hgE ▸ PowerSeries.le_gaussNorm norm r _ he'd.hasGaussNorm i, he0.trans hgE⟩
  have hint : ∀ i, ‖coeff i (e : PowerSeries ℂ_[p])‖ ≤ 1 := by
    intro i
    have hT : Tendsto (fun r : ℝ ↦ ‖coeff i (e : PowerSeries ℂ_[p])‖ * r ^ i) (𝓝[<] 1)
        (𝓝 ‖coeff i (e : PowerSeries ℂ_[p])‖) := by
      have hp : Tendsto (fun r : ℝ ↦ r ^ i) (𝓝[<] 1) (𝓝 1) := by
        simpa using ((continuous_pow i).tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
      simpa using hp.const_mul ‖coeff i (e : PowerSeries ℂ_[p])‖
    refine le_of_tendsto hT ?_
    filter_upwards [Ioo_mem_nhdsLT h1] with r hr
    exact (hgn r hr.1.le hr.2).1 i
  have he0 : ‖coeff 0 (e : PowerSeries ℂ_[p])‖ = 1 := (hgn r₀ le_rfl h1).2
  -- the polynomial `ω` has integral coefficients, small below the top degree
  have hωd : TauCeti.PowerSeries.IsDistinguished r₀ (b - 1) (ω : PowerSeries ℂ_[p]) :=
    TauCeti.PowerSeries.IsDistinguished.of_isUnit_mul (by rw [heq]; exact hA1) h0 he
  have hωn : (ω : PowerSeries ℂ_[p]).gaussNorm norm r₀ = r₀ ^ (b - 1) := by
    rw [← hωd.norm_coeff_mul_pow_eq, Polynomial.coeff_coe, hωb, norm_one, one_mul]
  have hωlt : ∀ n, n < b - 1 → ‖ω.coeff n‖ < 1 := by
    intro n hn
    by_contra hge
    have h2 := PowerSeries.le_gaussNorm norm r₀ _ hωd.hasGaussNorm n
    rw [hωn, Polynomial.coeff_coe] at h2
    have h3 : r₀ ^ n ≤ ‖ω.coeff n‖ * r₀ ^ n :=
      le_mul_of_one_le_left (pow_nonneg h0.le _) (not_lt.mp hge)
    exact absurd (h3.trans h2) (not_le.mpr (pow_lt_pow_right_of_lt_one₀ h0 h1 hn))
  have hωle : ∀ n, ‖ω.coeff n‖ ≤ 1 := by
    intro n
    rcases lt_trichotomy n (b - 1) with hn | hn | hn
    · exact (hωlt n hn).le
    · rw [hn, hωb, norm_one]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hω.natDegree_eq]; exact hn),
        norm_zero]
      exact zero_le_one
  have hlifts : ω ∈ Polynomial.lifts (ι (p := p)) :=
    (Polynomial.lifts_iff_coeff_lifts _).2 fun n ↦ ⟨⟨_, (mem_iff_norm_le_one _).2 (hωle n)⟩, rfl⟩
  obtain ⟨P, hPmap, hPdeg, hPmon⟩ := Polynomial.lifts_and_degree_eq_and_monic hlifts hω.monic
  have hPnat : P.natDegree = b - 1 := by
    rw [← hω.natDegree_eq, ← hPmap, Polynomial.natDegree_map_eq_of_injective
      (fun x y hxy ↦ Subtype.ext hxy)]
  have hPcoeff : ∀ n, ((P.coeff n : 𝒪) : ℂ_[p]) = ω.coeff n := fun n ↦ by
    rw [← hPmap, Polynomial.coeff_map]; rfl
  let u : PowerSeries 𝒪 := PowerSeries.mk fun i ↦ ⟨_, (mem_iff_norm_le_one _).2 (hint i)⟩
  have hu : toC u = (e : PowerSeries ℂ_[p]) := by
    ext i
    rw [coeff_toC]
    simp [u]
  refine ⟨P, u, ⟨⟨⟨fun {n} hn ↦ ?_⟩, hPmon⟩, ?_, ?_⟩, hPnat⟩
  · rw [mem_maximalIdeal_iff, hPcoeff]
    exact hωlt n (hPnat ▸ hn)
  · rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_norm_eq_one]
    simpa [u] using he0
  · apply toC_injective
    rw [toC_derivative]
    change f = PowerSeries.map ι ((P : PowerSeries 𝒪) * u)
    rw [map_mul, ← Polynomial.polynomial_map_coe, hPmap]
    change f = (ω : PowerSeries ℂ_[p]) * toC u
    rw [hu, ← heq, mul_comm]

/-! ### The critical points -/

open scoped Classical in
/-- **The critical points** of `a` (draft §3 l.101): the zeros of `a'` in the open unit disk,
with multiplicity, that is, the roots in `ℂ_p` of the polynomial of a Weierstrass factorization
of `a'`. They don't depend on the factorization (`roots_map_eq_criticalPoints`). -/
def criticalPoints (a : PowerSeries 𝒪) : Multiset ℂ_[p] :=
  if h : ∃ (P : Polynomial 𝒪) (u : PowerSeries 𝒪), (d⁄dX a).IsWeierstrassFactorization P u then
    (h.choose.map ι).roots
  else 0

/-- The roots of a distinguished polynomial lie in the open unit disk. -/
theorem norm_lt_one_of_mem_roots {P : Polynomial 𝒪} (hP : P.IsDistinguishedAt (maximalIdeal 𝒪))
    {z : ℂ_[p]} (hz : z ∈ (P.map ι).roots) : ‖z‖ < 1 := by
  by_contra hge
  have hz1 : 1 ≤ ‖z‖ := not_lt.mp hge
  have hroot := (Polynomial.mem_roots (hP.monic.map ι).ne_zero).mp hz
  rw [Polynomial.IsRoot, Polynomial.eval_eq_sum_range, Polynomial.natDegree_map_eq_of_injective
    (fun x y hxy ↦ Subtype.ext hxy), Finset.sum_range_succ, Polynomial.coeff_map,
    hP.monic.coeff_natDegree, map_one, one_mul] at hroot
  set n := P.natDegree
  set S := ∑ i ∈ Finset.range n, (P.map ι).coeff i * z ^ i
  have hS : ‖S‖ < ‖z‖ ^ n := by
    rcases (Finset.range n).eq_empty_or_nonempty with he | hne
    · rw [show S = 0 by simp [S, he], norm_zero]
      exact pow_pos (zero_lt_one.trans_le hz1) n
    obtain ⟨i, hi, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hne
      (fun i ↦ (P.map ι).coeff i * z ^ i)
    have hin := Finset.mem_range.mp hi
    refine hle.trans_lt ?_
    rw [norm_mul, norm_pow, Polynomial.coeff_map]
    have hc : ‖((P.coeff i : 𝒪) : ℂ_[p])‖ < 1 :=
      (mem_maximalIdeal_iff _).1 (hP.toIsWeaklyEisensteinAt.mem hin)
    calc ‖((P.coeff i : 𝒪) : ℂ_[p])‖ * ‖z‖ ^ i < 1 * ‖z‖ ^ i :=
          mul_lt_mul_of_pos_right hc (pow_pos (zero_lt_one.trans_le hz1) i)
      _ = ‖z‖ ^ i := one_mul _
      _ ≤ ‖z‖ ^ n := pow_le_pow_right₀ hz1 hin.le
  have : ‖z ^ n‖ = ‖S‖ := by
    rw [show z ^ n = -S from eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact hroot),
      norm_neg]
  rw [norm_pow] at this
  exact absurd this hS.ne'

/-- `key`, for a Weierstrass factorization of `a'`. -/
theorem key_of_isWeierstrassFactorization (h : Cond b a) {P : Polynomial 𝒪} {u : PowerSeries 𝒪}
    (H : (d⁄dX a).IsWeierstrassFactorization P u) (hc : ‖c‖ < 1) (hr0 : 0 < r) (hr1 : r < 1) :
    topIndex b a c r - 1 = ((P.map ι).roots.filter fun z ↦ ‖z - c‖ ≤ r).card ∧
      oscillation b a c r = r * ((P.map ι).roots.map fun z ↦ max r ‖z - c‖).prod :=
  key h H.isDistinguishedAt.monic H.isUnit H.eq_mul hc hr0 hr1

/-- Two multisets in the open unit disk with the same number of points in every closed disk
`D(c, r)`, `‖c‖ < 1`, `0 < r < 1`, are equal. -/
theorem multiset_eq_of_card_filter {Z Z' : Multiset ℂ_[p]} (hZ : ∀ z ∈ Z, ‖z‖ < 1)
    (hZ' : ∀ z ∈ Z', ‖z‖ < 1)
    (h : ∀ c : ℂ_[p], ‖c‖ < 1 → ∀ r : ℝ, 0 < r → r < 1 →
      (Z.filter fun z ↦ ‖z - c‖ ≤ r).card = (Z'.filter fun z ↦ ‖z - c‖ ≤ r).card) :
    Z = Z' := by
  classical
  ext z
  by_cases hz : z ∈ Z + Z'
  · have hz1 : ‖z‖ < 1 := by
      rcases Multiset.mem_add.mp hz with h1 | h1
      · exact hZ z h1
      · exact hZ' z h1
    set T := (Z + Z').toFinset.erase z
    have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), (∀ w ∈ T, r < ‖w - z‖) ∧ r ∈ Set.Ioo 0 1 := by
      refine ((Finset.eventually_all T).2 fun w hw ↦ ?_).and (Ioo_mem_nhdsGT (by norm_num))
      have hwz : w ≠ z := (Finset.mem_erase.mp hw).1
      exact nhdsWithin_le_nhds (Iio_mem_nhds (norm_pos_iff.mpr (sub_ne_zero.mpr hwz)))
    obtain ⟨r, hrT, hr0, hr1⟩ := hev.exists
    have hfilt : ∀ W : Multiset ℂ_[p], W ≤ Z + Z' →
        (W.filter fun w ↦ ‖w - z‖ ≤ r) = W.filter fun w ↦ z = w := by
      intro W hW
      refine Multiset.filter_congr fun w hw ↦ ?_
      constructor
      · intro hle
        by_contra hne
        have hwT : w ∈ T := Finset.mem_erase.mpr
          ⟨Ne.symm hne, Multiset.mem_toFinset.mpr (Multiset.mem_of_le hW hw)⟩
        exact absurd hle (not_le.mpr (hrT w hwT))
      · rintro rfl
        simpa using hr0.le
    have := h z hz1 r hr0 hr1
    rw [hfilt Z (Multiset.le_add_right _ _), hfilt Z' (Multiset.le_add_left _ _)] at this
    rwa [Multiset.count_eq_card_filter_eq, Multiset.count_eq_card_filter_eq]
  · have h1 : z ∉ Z := fun h1 ↦ hz (Multiset.mem_add.mpr (Or.inl h1))
    have h2 : z ∉ Z' := fun h2 ↦ hz (Multiset.mem_add.mpr (Or.inr h2))
    rw [Multiset.count_eq_zero.mpr h1, Multiset.count_eq_zero.mpr h2]

/-- **The critical points don't depend on the factorization** (draft §3 l.101). -/
theorem roots_map_eq_criticalPoints (h : Cond b a) {P : Polynomial 𝒪} {u : PowerSeries 𝒪}
    (H : (d⁄dX a).IsWeierstrassFactorization P u) : (P.map ι).roots = criticalPoints a := by
  have hex : ∃ (P : Polynomial 𝒪) (u : PowerSeries 𝒪),
      (d⁄dX a).IsWeierstrassFactorization P u := ⟨P, u, H⟩
  rw [criticalPoints, dite_eq_left_of_eq_true (eq_true hex)]
  obtain ⟨u', H'⟩ := hex.choose_spec
  refine multiset_eq_of_card_filter (fun z hz ↦ norm_lt_one_of_mem_roots H.isDistinguishedAt hz)
    (fun z hz ↦ norm_lt_one_of_mem_roots H'.isDistinguishedAt hz) fun c hc r hr0 hr1 ↦ ?_
  rw [← (key_of_isWeierstrassFactorization h H hc hr0 hr1).1,
    ← (key_of_isWeierstrassFactorization h H' hc hr0 hr1).1]

/-- **D3.1 (a): there are `b − 1` critical points.** -/
theorem card_criticalPoints (h : Cond b a) : Multiset.card (criticalPoints a) = b - 1 := by
  obtain ⟨P, u, H, hdeg⟩ := exists_isWeierstrassFactorization h
  rw [← roots_map_eq_criticalPoints h H, IsAlgClosed.card_roots_eq_natDegree,
    Polynomial.natDegree_map_eq_of_injective (fun x y hxy ↦ Subtype.ext hxy), hdeg]

/-- **D3.1 (a): the critical points lie in the open unit disk.** -/
theorem norm_lt_one_of_mem_criticalPoints (h : Cond b a) {z : ℂ_[p]}
    (hz : z ∈ criticalPoints a) : ‖z‖ < 1 := by
  obtain ⟨P, u, H, -⟩ := exists_isWeierstrassFactorization h
  rw [← roots_map_eq_criticalPoints h H] at hz
  exact norm_lt_one_of_mem_roots H.isDistinguishedAt hz

/-! ### (b) and (c): the oscillation and the number of critical points in a disk -/

/-- **D3.1 (c): the number of critical points in a disk** (draft §3 l.113–117). If `d` is the
largest index attaining `q_c(r)`, then `a'` has exactly `d − 1` zeros in `D(c, r)`, counted with
multiplicity. -/
theorem card_filter_criticalPoints (h : Cond b a) (hc : ‖c‖ < 1) (hr0 : 0 < r) (hr1 : r < 1) :
    ((criticalPoints a).filter fun z ↦ ‖z - c‖ ≤ r).card = topIndex b a c r - 1 := by
  obtain ⟨P, u, H, -⟩ := exists_isWeierstrassFactorization h
  rw [← roots_map_eq_criticalPoints h H, (key_of_isWeierstrassFactorization h H hc hr0 hr1).1]

/-- **The product formula** `q_c(r) = r · ∏_z max(r, ‖z − c‖)` over the critical points. -/
theorem oscillation_eq_mul_prod (h : Cond b a) (hc : ‖c‖ < 1) (hr0 : 0 < r) (hr1 : r < 1) :
    oscillation b a c r = r * ((criticalPoints a).map fun z ↦ max r ‖z - c‖).prod := by
  obtain ⟨P, u, H, -⟩ := exists_isWeierstrassFactorization h
  rw [← roots_map_eq_criticalPoints h H, (key_of_isWeierstrassFactorization h H hc hr0 hr1).2]

/-- `∏ max(r, ‖z − c‖)` is monotone in `r`. -/
theorem prod_max_le (Z : Multiset ℂ_[p]) {r r' : ℝ} (hr : 0 ≤ r) (hrr' : r ≤ r') :
    (Z.map fun z ↦ max r ‖z - c‖).prod ≤ (Z.map fun z ↦ max r' ‖z - c‖).prod := by
  induction Z using Multiset.induction_on with
  | empty => simp
  | cons z Z ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    exact mul_le_mul (max_le_max hrr' le_rfl) ih
      (Multiset.prod_nonneg fun x hx ↦ by
        obtain ⟨w, -, rfl⟩ := Multiset.mem_map.mp hx
        exact hr.trans (le_max_left _ _))
      ((hr.trans hrr').trans (le_max_left _ _))

/-- `∏ max(r, ‖z − c‖)` is positive for `r > 0`. -/
theorem prod_max_pos (Z : Multiset ℂ_[p]) (hr : 0 < r) :
    0 < (Z.map fun z ↦ max r ‖z - c‖).prod :=
  Multiset.prod_pos fun x hx ↦ by
    obtain ⟨w, -, rfl⟩ := Multiset.mem_map.mp hx
    exact hr.trans_le (le_max_left _ _)

/-- **D3.1 (b): `q_c` is strictly increasing on `(0, 1)`.** -/
theorem strictMonoOn_oscillation (h : Cond b a) (hc : ‖c‖ < 1) :
    StrictMonoOn (oscillation b a c) (Set.Ioo 0 1) := by
  intro r hr r' hr' hrr'
  rw [oscillation_eq_mul_prod h hc hr.1 hr.2, oscillation_eq_mul_prod h hc hr'.1 hr'.2]
  calc r * ((criticalPoints a).map fun z ↦ max r ‖z - c‖).prod
      ≤ r * ((criticalPoints a).map fun z ↦ max r' ‖z - c‖).prod :=
        mul_le_mul_of_nonneg_left (prod_max_le _ hr.1.le hrr'.le) hr.1.le
    _ < r' * ((criticalPoints a).map fun z ↦ max r' ‖z - c‖).prod :=
        mul_lt_mul_of_pos_right hrr' (prod_max_pos _ hr'.1)

/-- **D3.1 (b): `q_c` is continuous on `(0, 1)`.** -/
theorem continuousOn_oscillation (h : Cond b a) (hc : ‖c‖ < 1) :
    ContinuousOn (oscillation b a c) (Set.Ioo 0 1) := by
  have hcont : Continuous fun r : ℝ ↦ r * ((criticalPoints a).map fun z ↦ max r ‖z - c‖).prod :=
    continuous_id.mul (continuous_multiset_prod _ fun z _ ↦ continuous_id.max continuous_const)
  exact hcont.continuousOn.congr fun r hr ↦ oscillation_eq_mul_prod h hc hr.1 hr.2

/-- **D3.1 (b): `q_c` is a bijection of `(0, 1)` onto itself** (draft §3 l.108–109). -/
theorem bijOn_oscillation (h : Cond b a) (hc : ‖c‖ < 1) :
    Set.BijOn (oscillation b a c) (Set.Ioo 0 1) (Set.Ioo 0 1) := by
  refine ⟨fun r hr ↦ ⟨(pow_pos hr.1 b).trans_le (pow_le_oscillation h hc hr.1.le),
      (oscillation_le hc hr.1.le hr.2.le).trans_lt hr.2⟩,
    (strictMonoOn_oscillation h hc).injOn, fun q hq ↦ ?_⟩
  have hT : Tendsto (fun r : ℝ ↦ r ^ b) (𝓝[<] 1) (𝓝 1) := by
    simpa using ((continuous_pow b).tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
  obtain ⟨r₁, hr₁, hr₁'⟩ :=
    ((hT.eventually (lt_mem_nhds hq.2)).and (Ioo_mem_nhdsLT hq.2)).exists
  have hsub : Set.Icc q r₁ ⊆ Set.Ioo 0 1 := fun x hx ↦ ⟨hq.1.trans_le hx.1, hx.2.trans_lt hr₁'.2⟩
  obtain ⟨r, hr, hrq⟩ := intermediate_value_Icc hr₁'.1.le
    ((continuousOn_oscillation h hc).mono hsub)
    ⟨oscillation_le hc hq.1.le hq.2.le,
      hr₁.le.trans (pow_le_oscillation h hc (hq.1.le.trans hr₁'.1.le))⟩
  exact ⟨r, hsub hr, hrq⟩

/-- `max(r, ‖z − c‖)` depends only on the closed disk `D(c, r)`. -/
theorem max_norm_sub_congr {c' z : ℂ_[p]} (hcc' : ‖c' - c‖ ≤ r) :
    max r ‖z - c'‖ = max r ‖z - c‖ := by
  by_cases hz : ‖z - c‖ ≤ r
  · have : ‖z - c'‖ ≤ r := by
      have := IsUltrametricDist.norm_add_le_max (z - c) (c - c')
      rw [sub_add_sub_cancel, norm_sub_rev c c'] at this
      exact this.trans (max_le hz hcc')
    rw [max_eq_left this, max_eq_left hz]
  · have hlt : r < ‖z - c‖ := not_le.mp hz
    have : ‖z - c'‖ = ‖z - c‖ := by
      refine norm_eq_of_norm_sub_lt ?_
      rw [sub_sub_sub_cancel_left, norm_sub_rev]
      exact hcc'.trans_lt hlt
    rw [this]

/-- **D3.1 (b): `q_c(r)` depends only on the closed disk `D(c, r)`** (draft §3 l.109–111). -/
theorem oscillation_congr (h : Cond b a) {c' : ℂ_[p]} (hc : ‖c‖ < 1) (hc' : ‖c'‖ < 1)
    (hr0 : 0 < r) (hr1 : r < 1) (hcc' : ‖c' - c‖ ≤ r) :
    oscillation b a c' r = oscillation b a c r := by
  rw [oscillation_eq_mul_prod h hc' hr0 hr1, oscillation_eq_mul_prod h hc hr0 hr1]
  congr 2
  exact Multiset.map_congr rfl fun z _ ↦ max_norm_sub_congr hcc'

/-! ### (d) The disks at a level `q` -/

/-- **The radius** `r_c(q)` with `q_c(r_c(q)) = q` (draft §3 l.133). -/
def radius (b : ℕ) (a : PowerSeries 𝒪) (c : ℂ_[p]) (q : ℝ) : ℝ :=
  Function.invFunOn (oscillation b a c) (Set.Ioo 0 1) q

variable {q : ℝ}

/-- `r_c(q) ∈ (0, 1)` and `q_c(r_c(q)) = q`. -/
theorem radius_spec (h : Cond b a) (hc : ‖c‖ < 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    radius b a c q ∈ Set.Ioo (0 : ℝ) 1 ∧ oscillation b a c (radius b a c q) = q :=
  Function.invFunOn_pos ((bijOn_oscillation h hc).surjOn hq)

/-- `r_c(q) ∈ (0, 1)`. -/
theorem radius_mem_Ioo (h : Cond b a) (hc : ‖c‖ < 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    radius b a c q ∈ Set.Ioo (0 : ℝ) 1 := (radius_spec h hc hq).1

/-- `q_c(r_c(q)) = q`. -/
theorem oscillation_radius (h : Cond b a) (hc : ‖c‖ < 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    oscillation b a c (radius b a c q) = q := (radius_spec h hc hq).2

/-- **D3.1 (d): at a fixed level the disks are equal or disjoint** (draft §3 l.134–136). -/
theorem closedBall_eq_or_disjoint (h : Cond b a) {c' : ℂ_[p]} (hc : ‖c‖ < 1) (hc' : ‖c'‖ < 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    closedBall c (radius b a c q) = closedBall c' (radius b a c' q) ∨
      Disjoint (closedBall c (radius b a c q)) (closedBall c' (radius b a c' q)) := by
  -- the case of radii `ρ ≤ ρ'`
  have main : ∀ {c c' : ℂ_[p]}, ‖c‖ < 1 → ‖c'‖ < 1 → radius b a c q ≤ radius b a c' q →
      ¬ Disjoint (closedBall c (radius b a c q)) (closedBall c' (radius b a c' q)) →
      closedBall c (radius b a c q) = closedBall c' (radius b a c' q) := by
    intro c c' hc hc' hle hnd
    obtain ⟨x, hx, hx'⟩ := Set.not_disjoint_iff.mp hnd
    obtain ⟨hρ, hoρ⟩ := radius_spec h hc hq
    obtain ⟨hρ', hoρ'⟩ := radius_spec h hc' hq
    have hdist : ‖c - c'‖ ≤ radius b a c' q := by
      rw [← dist_eq_norm]
      exact (dist_triangle_max c x c').trans
        (max_le ((dist_comm c x ▸ mem_closedBall.mp hx).trans hle) (mem_closedBall.mp hx'))
    have hosc : oscillation b a c (radius b a c' q) = q := by
      rw [oscillation_congr h hc' hc hρ'.1 hρ'.2 hdist, hoρ']
    have heq : radius b a c q = radius b a c' q :=
      (strictMonoOn_oscillation h hc).injOn hρ hρ' (hoρ.trans hosc.symm)
    rw [heq]
    exact IsUltrametricDist.closedBall_eq_of_mem
      (mem_closedBall.mpr (by rw [dist_eq_norm, norm_sub_rev]; exact hdist))
  by_cases hd : Disjoint (closedBall c (radius b a c q)) (closedBall c' (radius b a c' q))
  · exact Or.inr hd
  · left
    rcases le_total (radius b a c q) (radius b a c' q) with hle | hle
    · exact main hc hc' hle hd
    · exact (main hc' hc hle (fun h' ↦ hd h'.symm)).symm

/-- A multiset covered by pairwise disjoint sets indexed by a finset is the sum of its parts. -/
theorem card_eq_sum_card_filter (C : Finset ℂ_[p]) (B : ℂ_[p] → Set ℂ_[p])
    (hB : (C : Set ℂ_[p]).PairwiseDisjoint B) (W : Multiset ℂ_[p])
    (hW : ∀ w ∈ W, ∃ c ∈ C, w ∈ B c) [∀ c, DecidablePred (· ∈ B c)] :
    Multiset.card W = ∑ c ∈ C, (W.filter (· ∈ B c)).card := by
  classical
  induction W using Multiset.induction_on with
  | empty => simp
  | cons w W ih =>
    rw [Multiset.card_cons, ih fun w' hw' ↦ hW w' (Multiset.mem_cons_of_mem hw')]
    simp only [Multiset.filter_cons, Multiset.card_add, Finset.sum_add_distrib]
    rw [add_comm]
    congr 1
    obtain ⟨c₀, hc₀, hw⟩ := hW w (Multiset.mem_cons_self _ _)
    rw [Finset.sum_eq_single c₀]
    · simp [hw]
    · intro c hc hne
      have : w ∉ B c := fun hwc ↦
        Set.disjoint_left.mp (hB hc hc₀ hne) hwc hw
      simp [this]
    · intro h0; exact absurd hc₀ h0

/-- **D3.1 (d), (eq:ctmetro): the disks at a level** (draft §3 l.129–139). For `q ∈ (0, 1)`,
there is a finite set `C` of critical points such that the disks `D(c, r_c(q))`, `c ∈ C`, are
pairwise disjoint, every disk `D(z, r_z(q))` around a critical point `z` is one of them, and the
numbers `d − 1` of critical points in them add up to `b − 1`. -/
theorem exists_disks (h : Cond b a) (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ C : Finset ℂ_[p], (∀ c ∈ C, c ∈ criticalPoints a) ∧
      (∀ z ∈ criticalPoints a, ∃ c ∈ C,
        closedBall z (radius b a z q) = closedBall c (radius b a c q)) ∧
      (C : Set ℂ_[p]).PairwiseDisjoint (fun c ↦ closedBall c (radius b a c q)) ∧
      ∑ c ∈ C, (topIndex b a c (radius b a c q) - 1) = b - 1 := by
  classical
  set Z := criticalPoints a
  set Bc : ℂ_[p] → Set ℂ_[p] := fun c ↦ closedBall c (radius b a c q)
  let g : Set ℂ_[p] → ℂ_[p] := fun B ↦ if hB : ∃ w ∈ Z, Bc w = B then hB.choose else 0
  have hg : ∀ z ∈ Z, g (Bc z) ∈ Z ∧ Bc (g (Bc z)) = Bc z := by
    intro z hz
    have hex : ∃ w ∈ Z, Bc w = Bc z := ⟨z, hz, rfl⟩
    simp only [g, dite_eq_left_of_eq_true (eq_true hex)]
    exact hex.choose_spec
  set C := Z.toFinset.image fun z ↦ g (Bc z)
  have hCZ : ∀ c ∈ C, c ∈ Z ∧ ∃ z ∈ Z, c = g (Bc z) := by
    intro c hc
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hc
    exact ⟨(hg z (Multiset.mem_toFinset.mp hz)).1, z, Multiset.mem_toFinset.mp hz, rfl⟩
  have hnorm : ∀ z ∈ Z, ‖z‖ < 1 := fun z hz ↦ norm_lt_one_of_mem_criticalPoints h hz
  have hdisj : (C : Set ℂ_[p]).PairwiseDisjoint Bc := by
    intro c hc c' hc' hne
    obtain ⟨hcZ, z, hz, rfl⟩ := hCZ c hc
    obtain ⟨hcZ', z', hz', rfl⟩ := hCZ c' hc'
    rcases closedBall_eq_or_disjoint h (hnorm _ hcZ) (hnorm _ hcZ') hq with heq | hd
    · exfalso
      apply hne
      change Bc (g (Bc z)) = Bc (g (Bc z')) at heq
      rw [(hg z hz).2, (hg z' hz').2] at heq
      rw [heq]
    · exact hd
  have hcover : ∀ z ∈ Z, z ∈ Bc (g (Bc z)) := by
    intro z hz
    rw [(hg z hz).2]
    exact mem_closedBall_self (radius_mem_Ioo h (hnorm z hz) hq).1.le
  refine ⟨C, fun c hc ↦ (hCZ c hc).1, fun z hz ↦ ⟨g (Bc z),
    Finset.mem_image.mpr ⟨z, Multiset.mem_toFinset.mpr hz, rfl⟩, ((hg z hz).2).symm⟩,
    hdisj, ?_⟩
  rw [← card_criticalPoints h, card_eq_sum_card_filter C Bc hdisj Z fun z hz ↦
    ⟨g (Bc z), Finset.mem_image.mpr ⟨z, Multiset.mem_toFinset.mpr hz, rfl⟩, hcover z hz⟩]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  have hcZ := (hCZ c hc).1
  obtain ⟨hρ0, hρ1⟩ := radius_mem_Ioo h (hnorm c hcZ) hq
  rw [← card_filter_criticalPoints h (hnorm c hcZ) hρ0 hρ1]
  congr 1
  refine Multiset.filter_congr fun z _ ↦ ?_
  simp [Bc, mem_closedBall, dist_eq_norm]

/-- **The radius is in the value group** when the level is (draft §3 l.133: "by the maximum
formula"). -/
theorem exists_norm_eq_radius (h : Cond b a) (hc : ‖c‖ < 1) {x : ℂ_[p]} (hx0 : x ≠ 0)
    (hx1 : ‖x‖ < 1) : ∃ ρ : ℂ_[p], ‖ρ‖ = radius b a c ‖x‖ := by
  have hq : ‖x‖ ∈ Set.Ioo (0 : ℝ) 1 := ⟨norm_pos_iff.mpr hx0, hx1⟩
  obtain ⟨⟨hρ0, -⟩, hosc⟩ := radius_spec h hc hq
  set ρ := radius b a c ‖x‖
  obtain ⟨hd1, hd⟩ := topIndex_spec (b := b) (a := a) (c := c) (by have := h.two_le; omega)
    hρ0.le
  set d := topIndex b a c ρ
  rw [hosc] at hd
  have ht0 : taylorCoeff a c d ≠ 0 := by
    intro h0
    rw [h0, norm_zero, zero_mul] at hd
    exact hx0 (norm_eq_zero.mp hd.symm)
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (x / taylorCoeff a c d) (by omega : 0 < d)
  refine ⟨y, ?_⟩
  have hny : ‖y‖ ^ d = ρ ^ d := by
    rw [← norm_pow, hy, norm_div, ← hd, mul_div_cancel_left₀ _ (norm_ne_zero_iff.mpr ht0)]
  exact (pow_left_inj₀ (norm_nonneg y) hρ0.le (by omega : d ≠ 0)).mp hny

end SectionConjecture.MetroSeries
