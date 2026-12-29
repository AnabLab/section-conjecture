import SectionConjecture.LogBound.MovingGates.JetDivision

/-!
# Size of the extra arc series and their quotients

Trperiod 886–921, Lemma `lem:divide` and Proof-UniversalPrices §3. A
product of any number of coordinates of uniformly bounded exponential
growth adds a fixed multiple of its degree to the offset. The slope is
independent of that degree. Division by a fixed power of `X - θ` charges
an additional constant to both quantities.
-/

namespace SectionConjecture.LogBound.MovingGates.Radial

noncomputable section

open OAI.NumberTheory.Transcendence
open Arith PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds Finset Real

/-- Logarithmic coefficient bound at every complex embedding. -/
def Arch (B L : ℝ) (f : PowerSeries qbar) : Prop :=
  ∀ v : Emb qbar, v.base = none → ∀ i : ℕ, v.abv (PowerSeries.coeff i f) ≤ exp (B + L * i)

namespace Arch

variable {B L : ℝ} {f g : PowerSeries qbar} {ι κ : Type}

/-- Growth bound on one integrated coordinate from the homogeneous terms. -/
theorem integrated [Fintype ι] (p : Nat.Primes) (c : ℕ)
    (u : (j : ℕ) → (Fin j → ι) → qbar) (d : κ → qbar) (r : ι → ℕ → κ)
    {D : ℝ} (hL : 0 ≤ L) (hD : 0 ≤ D)
    (hu : ∀ (v : Emb qbar) (j : ℕ), 0 < j → ∀ w, v.abv (u j w) ≤ exp (v.arch (L * j)))
    (hd : ∀ (v : Emb qbar) x, v.abv (d x) ≤ exp (v.arch D)) :
    Arch 0 (archRate p c (log (Fintype.card ι) + L + D + 1)) (series p c (grouped u d r)) := by
  intro v hv i
  rw [series, PowerSeries.coeff_mk, zero_add]
  rcases i.eq_zero_or_pos with rfl | hi
  · simp
  have h := grouped_bound u d r hL hD hu hd i v i hi le_rfl
  simp only [Emb.arch, ite_eq_left hv] at h
  exact coeff_arch p c _ hv h

/-- The number of factors contributes only to the offset. -/
theorem prod [Fintype ι] {x : ι → PowerSeries qbar} (hB : 0 ≤ B)
    (hx : ∀ i, Arch B L (x i)) :
    Arch (Fintype.card ι * (1 + B)) (L + 1) (∏ i, x i) := by
  intro v hv n
  refine (v.abv_coeff_prod_le (n := n) (d := Fintype.card ι) (x := x)
    (b := fun _ => B) (B := L) le_rfl (fun _ _ => hB)
    (fun _ _ i j _ => hx i v hv j) le_rfl).trans (exp_le_exp.mpr ?_)
  rw [Emb.arch, ite_eq_left hv, sum_const, card_range, nsmul_eq_mul]
  exact le_of_eq (by ring)

/-- Growth of a linear combination of monomials. -/
theorem linear {s : Finset ι} {x : ι → PowerSeries qbar} {a : ι → qbar} {U : ℝ}
    (ha : ∀ v : Emb qbar, v.base = none → ∀ i ∈ s, v.abv (a i) ≤ exp U)
    (hx : ∀ i ∈ s, Arch B L (x i)) :
    Arch (log s.card + U + B) L (∑ i ∈ s, PowerSeries.C (a i) * x i) := by
  intro v hv n
  rw [map_sum]
  simp_rw [PowerSeries.coeff_C_mul]
  refine (v.abv_sum_le (fun i hi => v.abv_mul_le (ha v hv i hi)
    (hx i hi v hv n))).trans (exp_le_exp.mpr ?_)
  rw [Emb.arch, ite_eq_left hv]
  exact le_of_eq (by ring)

open PowerSeries

variable {θ : qbar} {U : ℝ}

private theorem div (h0 : θ ≠ 0) (hU : 0 ≤ U)
    (hu : ∀ v : Emb qbar, v.abv θ⁻¹ ≤ exp U)
    (hf : Arch B L ((X - C θ) * g)) (hL : 0 ≤ L) :
    Arch (B + (U + log 2)) (L + (U + log 2)) g := by
  intro v hv i
  have h2 : 0 ≤ log 2 := log_nonneg (by norm_num)
  induction i with
  | zero =>
    have he : PowerSeries.coeff 0 g = θ⁻¹ *
        (-PowerSeries.coeff 0 ((X - C θ) * g)) := by
      rw [sub_mul, map_sub, coeff_zero_X_mul, coeff_C_mul, zero_sub, neg_neg,
        inv_mul_cancel_left₀ h0]
    rw [he]
    refine (v.abv_mul_le (hu v) (show v.abv (-PowerSeries.coeff 0 ((X - C θ) * g)) ≤
      exp (B + L * (0 : ℕ)) by rw [v.abv.map_neg]; exact hf v hv 0)).trans (exp_le_exp.mpr ?_)
    push_cast
    linarith
  | succ i ih =>
    have he : PowerSeries.coeff (i + 1) g = θ⁻¹ * (PowerSeries.coeff i g -
        PowerSeries.coeff (i + 1) ((X - C θ) * g)) := by
      rw [sub_mul, map_sub, coeff_succ_X_mul, coeff_C_mul, sub_sub_cancel, inv_mul_cancel_left₀ h0]
    rw [he]
    let H := B + (U + log 2) + (L + (U + log 2)) * i
    have hprev : v.abv (PowerSeries.coeff i g) ≤ exp (H + L) :=
      ih.trans (exp_le_exp.mpr (le_add_of_nonneg_right hL))
    have hnext : v.abv (PowerSeries.coeff (i + 1) ((X - C θ) * g)) ≤ exp (H + L) := by
      refine (hf v hv _).trans (exp_le_exp.mpr ?_)
      unfold H
      push_cast
      linarith [mul_nonneg (add_nonneg hU h2) (Nat.cast_nonneg (α := ℝ) i)]
    refine (v.abv_mul_le (hu v) (v.abv_sub_le hprev hnext)).trans (exp_le_exp.mpr ?_)
    rw [Emb.arch, ite_eq_left hv]
    unfold H
    push_cast
    exact le_of_eq (by ring)

/-- Division by `(X - θ)^R` costs `R (U + log 2)` in each of the offset
and slope, for a fixed bound U on the log size of `θ⁻¹`. -/
theorem div_pow (h0 : θ ≠ 0) (hU : 0 ≤ U)
    (hu : ∀ v : Emb qbar, v.abv θ⁻¹ ≤ exp U)
    {R : ℕ} (hf : Arch B L ((X - C θ) ^ R * g)) (hL : 0 ≤ L) :
    Arch (B + R * (U + log 2)) (L + R * (U + log 2)) g := by
  induction R generalizing B L with
  | zero => simpa using hf
  | succ R ih =>
    rw [pow_succ', mul_assoc] at hf
    have h2 : 0 ≤ log 2 := log_nonneg (by norm_num)
    have h := ih (div h0 hU hu hf hL) (by positivity)
    simpa only [Nat.cast_succ, add_mul, one_mul, add_assoc, add_comm, add_left_comm] using h

end Arch

variable {p : Nat.Primes} {b n : ℕ} {B L : ℝ} {f : PowerSeries qbar}

/-- One p-free integer for every coefficient in the truncated series.
Its log size is charged only once in the bound for the numerator. -/
theorem numerator (hd : Clears p b f) (ha : Arch B L f) (n : ℕ) :
    let D := multiplier p n ^ b
    0 < D ∧ p.val.Coprime D ∧ log D ≤ b * (7 * (n : ℝ)) ∧
      ∀ i ≤ n, IsIntegral ℤ ((D : qbar) * PowerSeries.coeff i f) ∧
        ∀ v : Emb qbar, v.base = none →
          v.abv ((D : qbar) * PowerSeries.coeff i f) ≤ exp (log D + (B + L * i)) := by
  have hD := pow_pos (multiplier_pos p n) b
  refine ⟨hD, coprime_multiplier p n b, log_multiplier p n b, fun i hi => ⟨?_, fun v hv => ?_⟩⟩
  · rw [Nat.cast_pow]
    exact hd.through hi
  · apply v.abv_mul_le _ (ha v hv i)
    rw [abv_count hv, exp_log (by positivity)]

open PowerSeries

/-- Lemma `lem:divide` for an arbitrary family of equations. The additional
complex cost depends only on θ and the jet order. At every cutoff and for
every equation of the same logarithmic degree use exactly the same p-free
multiplier for the original series and for the quotient. -/
theorem quotient_price {θ : qbar} (h0 : θ ≠ 0) (R : ℕ) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ {p : Nat.Primes} {b : ℕ} {B L : ℝ} {f : PowerSeries qbar},
      0 ≤ L → Clears p b f → Arch B L f →
      (∀ v : Emb qbar, v.base ≠ none → v.abv θ < 1 →
        v.base = some p ∧ Jet.Vanishes θ f v R) →
      ∃ g : PowerSeries qbar, f = (X - C θ) ^ R * g ∧ Clears p b g ∧
        Arch (B + C₀) (L + C₀) g := by
  obtain ⟨U, hU⟩ := (Emb.light_log θ⁻¹).bounded
  let V := max U 0
  have hV : 0 ≤ V := le_max_right ..
  have hv (v : Emb qbar) : v.abv θ⁻¹ ≤ exp V := by
    apply (log_le_iff_le_exp (v.abv.pos (inv_ne_zero h0))).mp
    exact (le_abs_self _).trans ((hU v).trans (le_max_left ..))
  have h2 : 0 ≤ log 2 := log_nonneg (by norm_num)
  refine ⟨R * (V + log 2), by positivity, fun hL hd ha hj => ?_⟩
  obtain ⟨g, rfl, hg⟩ := Jet.exists_quotient h0 hd hj
  exact ⟨g, rfl, hg, Arch.div_pow h0 hV hv ha hL⟩

end
end SectionConjecture.LogBound.MovingGates.Radial
