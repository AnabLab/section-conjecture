import SectionConjecture.LogBound.MovingGates.RadialArc
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.PowerSeries

/-!
# Numerators after substitution of the digit series

Trperiod 782–846. In degree `j` write a homogeneous polynomial as a sum of
words in the parameter coordinates. Allow zero coefficients, so each
monomial may use just one ordering. The digit series are taken from a single
finite alphabet. The time slope is independent of their individual digits.
-/

namespace SectionConjecture.LogBound.MovingGates.Radial

noncomputable section

open OAI.NumberTheory.Transcendence
open Arith PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds Real Finset

variable {ι κ : Type} [Fintype ι] (u : (j : ℕ) → (Fin j → ι) → qbar)
  (d : κ → qbar) (r : ι → ℕ → κ)

/-- Substitution of the digit series into the homogeneous numerator of
degree j. The common factor `T^j` is kept outside this expression. -/
def component (j : ℕ) : PowerSeries qbar :=
  ∑ w : Fin j → ι, PowerSeries.C (u j w) *
    ∏ i, PowerSeries.mk (fun l => d (r (w i) l))

/-- After inserting the mandatory power of time only the coefficient in
degree `m-j` is used when `j ≤ m`. -/
def grouped (m j : ℕ) : qbar :=
  PowerSeries.coeff (m - j) (component u d r j)

/-- Substitute the scaled parameters into all the homogeneous terms through
degree n, dividing by the degree as in radial integration. -/
def integrated (p : Nat.Primes) (c n : ℕ) : PowerSeries qbar :=
  ∑ j ∈ Icc 1 n, PowerSeries.C ((p.val : qbar) ^ ((c + 1) * j) / j) *
    (PowerSeries.X ^ j * component u d r j)

/-- Substitution cannot move the denominator `j` to a degree below `j`.
The coefficients up to time degree n agree with the formula priced in
`TimeSlope`, including the constant term. -/
theorem coeff_integrated (p : Nat.Primes) (c : ℕ) {m n : ℕ} (hm : m ≤ n) :
    PowerSeries.coeff m (integrated u d r p c n) = coeff p c (grouped u d r) m := by
  rw [integrated, map_sum, coeff, ← Finset.sum_subset (Icc_subset_Icc le_rfl hm)]
  · refine Finset.sum_congr rfl fun j hj => ?_
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', ite_eq_left (mem_Icc.mp hj).2,
      grouped]
    ring
  · intro j hj hjm
    have h : ¬ j ≤ m := fun he => hjm (mem_Icc.mpr ⟨(mem_Icc.mp hj).1, he⟩)
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', ite_eq_right h, mul_zero]

/-- The finite alphabet has one archimedean bound and is integral at
every finite place. The bound is chosen before selecting any digits. -/
theorem alphabet [Finite κ] (hd : ∀ x, IsIntegral ℤ (d x)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (v : Emb qbar) x, v.abv (d x) ≤ exp (v.arch D) := by
  obtain ⟨D, hD⟩ := (Emb.light_logsAff (Set.finite_range d)).bounded
  refine ⟨max D 0, le_max_right .., fun v x => ?_⟩
  by_cases hv : v.base = none
  · refine (v.abv_le_exp_logsAff (Set.finite_range d) x).trans (exp_le_exp.mpr ?_)
    rw [Emb.arch, ite_eq_left hv]
    exact (le_abs_self _).trans ((hD v).trans (le_max_left ..))
  · rw [Emb.arch, ite_eq_right hv, exp_zero]
    exact (Emb.isIntegral_iff _).mp (hd x) v hv

/-- Exponential bounds on the coefficients of the fixed forms and
the alphabet give the same type of bound on each numerator after
substitution. The number of coordinates enters only at infinity. -/
theorem grouped_bound {L D : ℝ} (hL : 0 ≤ L) (hD : 0 ≤ D)
    (hu : ∀ (v : Emb qbar) (j : ℕ), 0 < j → ∀ w, v.abv (u j w) ≤ exp (v.arch (L * j)))
    (hd : ∀ (v : Emb qbar) x, v.abv (d x) ≤ exp (v.arch D)) (n : ℕ) :
    Numerators (log (Fintype.card ι) + L + D + 1) n (grouped u d r) := by
  intro v m _ _ j hj
  obtain ⟨hj, hjm⟩ := mem_Icc.mp hj
  let x := fun i => PowerSeries.mk (fun l => d (r i l))
  have hb (w : Fin j → ι) :
      v.abv (PowerSeries.coeff (m - j) (∏ i, x (w i))) ≤
        exp (v.arch (j + ((m - j : ℕ) : ℝ)) + ((j : ℝ) * v.arch D)) := by
    simpa using v.abv_coeff_prod_le (n := m - j) (x := x ∘ w) (d := j)
      (b := fun _ => v.arch D) (B := 0) (by simp) (fun _ _ => v.arch_nonneg hD)
      (fun _ _ i l _ => by simpa [x] using hd v (r (w i) l)) le_rfl
  rw [grouped, component, map_sum]
  simp_rw [PowerSeries.coeff_C_mul]
  refine (v.abv_sum_le (fun w _ => v.abv_mul_le (hu v j hj w) (hb w))).trans
    (exp_le_exp.mpr ?_)
  by_cases hv : v.base = none
  · simp only [card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, log_pow, Emb.arch,
      ite_eq_left hv, Nat.cast_sub hjm]
    have hle : (j : ℝ) ≤ m := by exact_mod_cast hjm
    linarith only [mul_le_mul_of_nonneg_left hle
      (add_nonneg (add_nonneg (log_natCast_nonneg (Fintype.card ι)) hL) hD)]
  · simp [Emb.arch, hv]

open VolumeComparison Puiseux MarkedCharts
open CompositeHeights (Airy)

variable {A J Z : Type} [Fintype Z]

/-- The powered polynomial of this particular integrated arc meets the
moving substitution estimate. The error coordinate enters independently. -/
theorem integrated_argument (p : Nat.Primes) (c n : ℕ) {H : ℝ} (hH : 0 ≤ H)
    (ha : Numerators H n (grouped u d r)) (I : Type) [Fintype I] (w : Ink A)
    (C : Airy qbar) (s : Subst A J qbar) (T : Option Nat.Primes → Finset J)
    (e : J → ℕ+) (φ : Z ↪ J) (t b : Z)
    (ht : φ t ∈ s.new) (hb : φ b ∈ s.new) (hbt : ∀ l, φ b ∉ T l)
    (hp : ∀ l, φ t ∈ T l → l = some p)
    (hsmall : ∀ v : Emb qbar, v.base = some p → C v + w.s v ≤ c * log p.val) :
    s.Argument I w C (slope p c hH n) n T e φ (Puiseux.rename φ (sew Z qbar
      ((∑ m ∈ range (n + 1), MvPowerSeries.C (PowerSeries.coeff m (integrated u d r p c n)) *
        (MvPowerSeries.X t ^ (e (φ t) : ℕ)) ^ m) +
        MvPowerSeries.X b ^ (e (φ b) : ℕ)))) := by
  have heq : (∑ m ∈ range (n + 1), MvPowerSeries.C
      (PowerSeries.coeff m (integrated u d r p c n)) *
        (MvPowerSeries.X t ^ (e (φ t) : ℕ)) ^ m) =
      ∑ m ∈ range (n + 1), MvPowerSeries.C (coeff p c (grouped u d r) m) *
        (MvPowerSeries.X t ^ (e (φ t) : ℕ)) ^ m :=
    Finset.sum_congr rfl fun _ hm => by
      rw [coeff_integrated u d r p c (Nat.lt_succ_iff.mp (mem_range.mp hm))]
  rw [heq]
  exact argument p c hH n I w C s T e φ t b ha ht hb hbt hp hsmall

/-- Trperiod 798–846 and 935–948. Choose the scale and the constant in
the time estimate before the level, the digits, and all chart choices.
Here `C` is the fixed inverse-chart bound, and `D` need only dominate the
previous slope over the specified prime. Each powered arc then has the
same budget and may use zero time slope over that prime. -/
theorem uniform [Finite κ] (ι : Type) [Fintype ι] (p : Nat.Primes) (I : Type) [Fintype I]
    (hd : ∀ x, IsIntegral ℤ (d x)) {L : ℝ} (hL : 0 ≤ L)
    (C D : Airy qbar) {a : ℝ} (hC : Emb.Budget C.val a) :
    ∃ (c : ℕ) (G : ℝ), 0 ≤ G ∧ ∀ (k : ℕ), 0 < k → ∃ B : Airy qbar,
      ∀ {A : Type} (w : Ink A) (b₀ : ℝ), Emb.Budget w.s.val b₀ →
      (∀ v : Emb qbar, v.base = some p → w.s v ≤ D v) →
      Emb.Budget (newRate I w C B (k ^ 2)).val (b₀ + G * (1 + log k) ^ 2) ∧
      ∀ (u : (j : ℕ) → (Fin j → ι) → qbar),
        (∀ (v : Emb qbar) (j : ℕ), 0 < j → ∀ w, v.abv (u j w) ≤ exp (v.arch (L * j))) →
        ∀ (r : ι → ℕ → κ) {J Z : Type} [Fintype Z] (s : Subst A J qbar)
          (T : Option Nat.Primes → Finset J) (e : J → ℕ+) (φ : Z ↪ J) (t b : Z),
          φ t ∈ s.new → φ b ∈ s.new → (∀ l, φ b ∉ T l) → (∀ l, φ t ∈ T l → l = some p) →
          s.Argument I w C B (k ^ 2) T e φ (Puiseux.rename φ (sew Z qbar
            ((∑ m ∈ range (k ^ 2 + 1),
              MvPowerSeries.C (σ := Z) (PowerSeries.coeff m (integrated u d r p c (k ^ 2))) *
              (MvPowerSeries.X t ^ (e (φ t) : ℕ)) ^ m) +
              MvPowerSeries.X b ^ (e (φ b) : ℕ)))) := by
  obtain ⟨E, hE, hval⟩ := alphabet d hd
  obtain ⟨c, hc⟩ := exists_scale p C D
  let H := log (Fintype.card ι) + L + E + 1
  have hH : 0 ≤ H := by unfold H; positivity
  let U := archRate p c H + a + geo (fun _ : I => 1) (fun _ => 1)
  have hU : 0 ≤ U := add_nonneg (add_nonneg (by unfold archRate; positivity)
    hC.cost_nonneg) (geo_nonneg _ (fun _ => one_pos))
  refine ⟨c, U + 4, by positivity, fun k hk =>
    ⟨slope p c hH (k ^ 2), fun w b₀ hw hw' => ⟨?_, ?_⟩⟩⟩
  · apply (newRate_square p c hH I w C hw hC k hk).mono
    have hsq : 1 ≤ (1 + log k) ^ 2 := by nlinarith [log_natCast_nonneg k]
    change U + b₀ + _ ≤ _
    linarith only [mul_le_mul_of_nonneg_left hsq hU]
  · intro f hf r J Z _ s T e φ t b ht hb hbt hp
    exact integrated_argument f d r p c (k ^ 2) hH
      (grouped_bound f d r hL hE hf hval _) I w C s T e φ t b ht hb hbt hp
      fun v hv => (add_le_add le_rfl (hw' v hv)).trans (hc v)

end
end SectionConjecture.LogBound.MovingGates.Radial
