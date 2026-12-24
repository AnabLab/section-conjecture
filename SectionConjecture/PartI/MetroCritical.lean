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

theorem mem_iff_norm_le_one (x : ℂ_[p]) : x ∈ 𝒪 ↔ ‖x‖ ≤ 1 := by
  rw [PadicComplex.norm_eq_norm]
  exact (Valued.toNormedField.norm_le_one_iff (L := ℂ_[p]) (Γ₀ := NNReal)).symm

theorem norm_coe_le_one (x : 𝒪) : ‖(x : ℂ_[p])‖ ≤ 1 := (mem_iff_norm_le_one _).1 x.2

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

theorem isUnit_iff_norm_eq_one (x : 𝒪) : IsUnit x ↔ ‖(x : ℂ_[p])‖ = 1 := by
  rw [← notMem_maximalIdeal, mem_maximalIdeal_iff, not_lt]
  exact ⟨fun h ↦ le_antisymm (norm_coe_le_one x) h, fun h ↦ h.ge⟩

theorem norm_natCast_eq_one {n : ℕ} (h : ¬ p ∣ n) : ‖(n : ℂ_[p])‖ = 1 := by
  have : ‖(n : ℂ_[p])‖ = ‖(n : ℚ_[p])‖ := by
    rw [← PadicComplex.norm_extends']
    congr 1
    exact (map_natCast (algebraMap ℚ_[p] ℂ_[p]) n).symm
  rw [this]
  simpa [(Fact.out : p.Prime).coprime_iff_not_dvd] using h

theorem norm_natCast_le_one (n : ℕ) : ‖(n : ℂ_[p])‖ ≤ 1 :=
  IsUltrametricDist.norm_natCast_le_one ℂ_[p] n

/-! ### Recentring a power series -/

/-- A power series over `ℂ_p` has bounded coefficients. -/
def BddCoeff (g : PowerSeries ℂ_[p]) : Prop := ∃ K, ∀ m, ‖coeff m g‖ ≤ K

/-- **Recentring** `g ↦ g(c + T)`: the `i`-th coefficient is `Σ_m C(m + i, i) g_{m+i} c^m`. -/
def recenter (c : ℂ_[p]) (g : PowerSeries ℂ_[p]) : PowerSeries ℂ_[p] :=
  PowerSeries.mk fun i ↦ ∑' m : ℕ, ((m + i).choose i : ℂ_[p]) * coeff (m + i) g * c ^ m

theorem coeff_recenter (c : ℂ_[p]) (g : PowerSeries ℂ_[p]) (i : ℕ) :
    coeff i (recenter c g) = ∑' m : ℕ, ((m + i).choose i : ℂ_[p]) * coeff (m + i) g * c ^ m :=
  coeff_mk _ _

variable {c : ℂ_[p]} {g h : PowerSeries ℂ_[p]}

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

theorem BddCoeff.add (hg : BddCoeff g) (hh : BddCoeff h) : BddCoeff (g + h) := by
  obtain ⟨K, hK⟩ := hg
  obtain ⟨L, hL⟩ := hh
  exact ⟨K + L, fun m ↦ by rw [map_add]; exact (norm_add_le _ _).trans (add_le_add (hK m) (hL m))⟩

theorem BddCoeff.C_mul (a : ℂ_[p]) (hg : BddCoeff g) : BddCoeff (C a * g) := by
  obtain ⟨K, hK⟩ := hg
  exact ⟨‖a‖ * K, fun m ↦ by
    rw [coeff_C_mul, norm_mul]; exact mul_le_mul_of_nonneg_left (hK m) (norm_nonneg _)⟩

theorem BddCoeff.X_mul (hg : BddCoeff g) : BddCoeff (X * g) := by
  obtain ⟨K, hK⟩ := hg
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  refine ⟨K, fun m ↦ ?_⟩
  rcases m with _ | m
  · simpa using hK0
  · rw [coeff_succ_X_mul]; exact hK m

theorem bddCoeff_one : BddCoeff (1 : PowerSeries ℂ_[p]) :=
  ⟨1, fun m ↦ by rw [coeff_one]; split_ifs <;> simp⟩

theorem BddCoeff.coe_mul (P : Polynomial ℂ_[p]) (hg : BddCoeff g) :
    BddCoeff ((P : PowerSeries ℂ_[p]) * g) := by
  induction P using Polynomial.induction_on with
  | C a => rw [Polynomial.coe_C]; exact hg.C_mul a
  | add P Q hP hQ => rw [Polynomial.coe_add, add_mul]; exact hP.add hQ
  | monomial n a ih =>
    have : ((Polynomial.C a * Polynomial.X ^ (n + 1) : Polynomial ℂ_[p]) : PowerSeries ℂ_[p]) * g
        = X * (((Polynomial.C a * Polynomial.X ^ n : Polynomial ℂ_[p]) : PowerSeries ℂ_[p]) * g) := by
      simp only [Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X]
      ring
    rw [this]
    exact ih.X_mul

theorem recenter_add (hg : BddCoeff g) (hh : BddCoeff h) (hc : ‖c‖ < 1) :
    recenter c (g + h) = recenter c g + recenter c h := by
  ext i
  rw [map_add, coeff_recenter, coeff_recenter, coeff_recenter,
    ← (summable_recenter hg hc i).tsum_add (summable_recenter hh hc i)]
  congr 1
  ext m
  rw [map_add]
  ring

theorem recenter_C_mul (a : ℂ_[p]) : recenter c (C a * g) = C a * recenter c g := by
  ext i
  rw [coeff_C_mul, coeff_recenter, coeff_recenter, ← tsum_mul_left]
  congr 1
  ext m
  rw [coeff_C_mul]
  ring

theorem recenter_one : recenter c (1 : PowerSeries ℂ_[p]) = 1 := by
  ext i
  rw [coeff_recenter, tsum_eq_single 0]
  · simp
  · intro m hm
    rw [coeff_one, ite_eq_right_iff.mpr (fun h ↦ by omega), mul_zero, zero_mul]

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

theorem recenter_coe_mul (P : Polynomial ℂ_[p]) (hg : BddCoeff g) (hc : ‖c‖ < 1) :
    recenter c ((P : PowerSeries ℂ_[p]) * g) =
      ((Polynomial.taylor c P : Polynomial ℂ_[p]) : PowerSeries ℂ_[p]) * recenter c g := by
  induction P using Polynomial.induction_on with
  | C a => rw [Polynomial.coe_C, recenter_C_mul, Polynomial.taylor_C, Polynomial.coe_C]
  | add P Q hP hQ =>
    rw [Polynomial.coe_add, add_mul, recenter_add (hg.coe_mul P) (hg.coe_mul Q) hc, hP, hQ,
      map_add, Polynomial.coe_add, add_mul]
  | monomial n a ih =>
    have e1 : ((Polynomial.C a * Polynomial.X ^ (n + 1) : Polynomial ℂ_[p]) : PowerSeries ℂ_[p]) * g
        = X * (((Polynomial.C a * Polynomial.X ^ n : Polynomial ℂ_[p]) : PowerSeries ℂ_[p]) * g) := by
      simp only [Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X]
      ring
    rw [e1, recenter_X_mul (hg.coe_mul _) hc, ih,
      show (Polynomial.C a * Polynomial.X ^ (n + 1) : Polynomial ℂ_[p]) =
        Polynomial.C a * Polynomial.X ^ n * Polynomial.X by ring,
      Polynomial.taylor_mul _ _ Polynomial.X, Polynomial.taylor_X, Polynomial.coe_mul, Polynomial.coe_add, Polynomial.coe_X,
      Polynomial.coe_C]
    ring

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

theorem coeff_toC (f : PowerSeries 𝒪) (n : ℕ) :
    coeff n (toC f) = ((coeff n f : 𝒪) : ℂ_[p]) := by
  simp [toC]

theorem norm_coeff_toC_le_one (f : PowerSeries 𝒪) (n : ℕ) : ‖coeff n (toC f)‖ ≤ 1 := by
  rw [coeff_toC]; exact norm_coe_le_one _

theorem bddCoeff_toC (f : PowerSeries 𝒪) : BddCoeff (toC f) := ⟨1, norm_coeff_toC_le_one f⟩

/-- **The hypotheses of D3.1** (draft §3 l.95–102) on a power series `a = Σ a_m t^m` over
`𝒪 = 𝒪_{ℂ_p}`: `2 ≤ b < p`, `a_1, …, a_{b−1} ∈ 𝔪` and `a_b` a unit. In the draft, `a` is the
expansion of a Kummer function at a zero of order `b − 1` of `dā/ā`. -/
structure Cond (b : ℕ) (a : PowerSeries 𝒪) : Prop where
  two_le : 2 ≤ b
  lt : b < p
  coeff_mem : ∀ m, 1 ≤ m → m < b → coeff m a ∈ maximalIdeal 𝒪
  coeff_notMem : coeff b a ∉ maximalIdeal 𝒪

/-- **The Taylor coefficients** of `a` at `c` (draft §3 l.104):
`a(c + t) = Σ_i a_i(c) t^i` with `a_i(c) = Σ_m C(m, i) a_m c^{m−i}`, written here as
`Σ_m C(m + i, i) a_{m+i} c^m`. -/
def taylorCoeff (a : PowerSeries 𝒪) (c : ℂ_[p]) (i : ℕ) : ℂ_[p] :=
  ∑' m : ℕ, ((m + i).choose i : ℂ_[p]) * ((coeff (m + i) a : 𝒪) : ℂ_[p]) * c ^ m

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

theorem oscillation_nonneg : 0 ≤ oscillation b a c r := NNReal.coe_nonneg _

theorem le_oscillation (hr : 0 ≤ r) {i : ℕ} (hi : 1 ≤ i) (hib : i ≤ b) :
    ‖taylorCoeff a c i‖ * r ^ i ≤ oscillation b a c r := by
  have := Finset.le_sup (f := fun i ↦ ‖taylorCoeff a c i‖₊ * r.toNNReal ^ i)
    (Finset.mem_Icc.mpr ⟨hi, hib⟩)
  have h2 := NNReal.coe_le_coe.mpr this
  simpa [oscillation, Real.coe_toNNReal _ hr] using h2

theorem exists_eq_oscillation (hb : 1 ≤ b) (hr : 0 ≤ r) :
    ∃ i, 1 ≤ i ∧ i ≤ b ∧ ‖taylorCoeff a c i‖ * r ^ i = oscillation b a c r := by
  obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_sup (Finset.Icc 1 b) ⟨b, Finset.mem_Icc.mpr ⟨hb, le_rfl⟩⟩
    (fun i ↦ ‖taylorCoeff a c i‖₊ * r.toNNReal ^ i)
  refine ⟨i, (Finset.mem_Icc.mp hi).1, (Finset.mem_Icc.mp hi).2, ?_⟩
  have h2 := congrArg (fun x : NNReal ↦ (x : ℝ)) heq
  simp only [oscillation] at h2 ⊢
  rw [h2]
  simp [Real.coe_toNNReal _ hr]

theorem topIndex_spec (hb : 1 ≤ b) (hr : 0 ≤ r) :
    1 ≤ topIndex b a c r ∧
      ‖taylorCoeff a c (topIndex b a c r)‖ * r ^ topIndex b a c r = oscillation b a c r := by
  classical
  obtain ⟨i, hi1, hib, hi⟩ := exists_eq_oscillation (a := a) (c := c) hb hr
  exact Nat.findGreatest_spec (P := fun i ↦ 1 ≤ i ∧
    ‖taylorCoeff a c i‖ * r ^ i = oscillation b a c r) hib ⟨hi1, hi⟩

theorem topIndex_le : topIndex b a c r ≤ b := Nat.findGreatest_le _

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

theorem norm_taylorCoeff_le_one (hc : ‖c‖ < 1) (i : ℕ) : ‖taylorCoeff a c i‖ ≤ 1 := by
  rw [taylorCoeff_eq]; exact norm_coeff_recenter_le_one (norm_coeff_toC_le_one a) hc i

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

theorem pow_le_oscillation (h : Cond b a) (hc : ‖c‖ < 1) (hr : 0 ≤ r) :
    r ^ b ≤ oscillation b a c r := by
  have := le_oscillation (a := a) (c := c) (i := b) hr (by have := h.two_le; omega) le_rfl
  rwa [norm_taylorCoeff_b h hc, one_mul] at this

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

theorem coeff_recenter_derivative (a : PowerSeries 𝒪) (c : ℂ_[p]) (i : ℕ) :
    coeff i (recenter c (d⁄dX (toC a))) = taylorCoeff a c (i + 1) * ((i : ℂ_[p]) + 1) := by
  rw [recenter_derivative, coeff_derivative, taylorCoeff_eq]

theorem norm_coeff_recenter_derivative_le (h : Cond b a) (hc : ‖c‖ < 1) (hr0 : 0 < r)
    (hr1 : r < 1) (m : ℕ) :
    ‖coeff m (recenter c (d⁄dX (toC a)))‖ * r ^ m ≤ oscillation b a c r / r := by
  rw [le_div_iff₀ hr0, coeff_recenter_derivative, norm_mul, mul_assoc, ← pow_succ]
  have h1 : ‖(m : ℂ_[p]) + 1‖ ≤ 1 := by exact_mod_cast norm_natCast_le_one (p := p) (m + 1)
  calc ‖taylorCoeff a c (m + 1)‖ * ‖(m : ℂ_[p]) + 1‖ * r ^ (m + 1)
      ≤ ‖taylorCoeff a c (m + 1)‖ * 1 * r ^ (m + 1) := by gcongr
    _ = ‖taylorCoeff a c (m + 1)‖ * r ^ (m + 1) := by ring
    _ ≤ oscillation b a c r := norm_taylorCoeff_mul_pow_le h hc hr0 hr1 (by omega)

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

theorem norm_eq_of_norm_sub_lt {x y : ℂ_[p]} (h : ‖x - y‖ < ‖y‖) : ‖x‖ = ‖y‖ := by
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne
  rwa [sub_add_cancel, max_eq_right h.le] at this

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

end SectionConjecture.MetroSeries
