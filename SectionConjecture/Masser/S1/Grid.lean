import SectionConjecture.Masser.S1.Interpolation
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# S1c. Schwarz lemma on a Cartesian grid (Masser 1984, Lemma 10)

There is `c ≥ 2` (depending on `t`) such that an entire `F` on `ℂ^t` vanishing on the grid
`{0, …, N}^t` with `|F| ≤ M` on the polydisc of radius `R ≥ c r`, `r ≥ N ≥ 1`, satisfies
`|F| ≤ M (c r / R)^(N+1) (c r / N)^(t N)` on the polydisc of radius `r`.

Proof: induction on `t`, applying `norm_le_of_small_values` in the first variable.
-/

open Finset

namespace SectionConjecture.Masser

/-! ### Schwarz lemma on a Cartesian grid -/

theorem norm_finCons_le {t : ℕ} (a : ℂ) (z : Fin t → ℂ) {R : ℝ} (ha : ‖a‖ ≤ R)
    (hz : ‖z‖ ≤ R) : ‖(Fin.cons a z : Fin (t + 1) → ℂ)‖ ≤ R := by
  refine (pi_norm_le_iff_of_nonneg ((norm_nonneg a).trans ha)).mpr fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa using ha
  · exact (by simpa using (norm_le_pi_norm z j).trans hz)

theorem differentiable_finCons_left {t : ℕ} (z : Fin t → ℂ) :
    Differentiable ℂ fun w : ℂ => (Fin.cons w z : Fin (t + 1) → ℂ) := by
  refine differentiable_pi.mpr fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · simp

theorem differentiable_finCons_right {t : ℕ} (a : ℂ) :
    Differentiable ℂ fun z : Fin t → ℂ => (Fin.cons a z : Fin (t + 1) → ℂ) := by
  refine differentiable_pi.mpr fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · simpa using differentiable_apply j

/-- The constant of the one-variable step, at least `1`. -/
noncomputable def gridK (N : ℕ) (r : ℝ) : ℝ := max 1 (3 * (N + 1) * (16 * r) ^ N / N.factorial)

theorem one_le_gridK (N : ℕ) (r : ℝ) : 1 ≤ gridK N r := le_max_left _ _

/-- Inductive form: small values on the grid give small values on the polydisc. -/
theorem norm_le_of_grid_small {N : ℕ} {r R M : ℝ} (hN : 1 ≤ N) (hr : (N : ℝ) ≤ r)
    (hR : 2 * r ≤ R) (hM : 0 ≤ M) :
    ∀ (t : ℕ) (ε : ℝ), 0 ≤ ε → ∀ F : (Fin t → ℂ) → ℂ, Differentiable ℂ F →
      (∀ s : Fin t → ℕ, (∀ i, s i ≤ N) → ‖F (fun i => (s i : ℂ))‖ ≤ ε) →
      (∀ w, ‖w‖ ≤ R → ‖F w‖ ≤ M) →
      ∀ z, ‖z‖ ≤ r → ‖F z‖ ≤ t * gridK N r ^ t * (M * (4 * r / R) ^ (N + 1)) +
        gridK N r ^ t * ε := by
  have hr0 : 0 < r := lt_of_lt_of_le (by exact_mod_cast hN) hr
  have hR0 : 0 < R := by linarith
  have hK := one_le_gridK N r
  have hY : 0 ≤ M * (4 * r / R) ^ (N + 1) := by positivity
  intro t
  induction t with
  | zero =>
    intro ε hε F _ hgrid _ z _
    have hz : z = fun i => ((Fin.elim0 i : ℕ) : ℂ) := funext fun i => Fin.elim0 i
    simpa [hz] using hgrid Fin.elim0 fun i => Fin.elim0 i
  | succ t ih =>
    intro ε hε F hF hgrid hbound z hz
    set ε' := M * (4 * r / R) ^ (N + 1) + gridK N r * ε
    -- Values at `(a, s')` with `|a| ≤ r` and `s'` on the grid.
    have hstep : ∀ a : ℂ, ‖a‖ ≤ r → ∀ s' : Fin t → ℕ, (∀ i, s' i ≤ N) →
        ‖F (Fin.cons a fun i => (s' i : ℂ))‖ ≤ ε' := by
      intro a ha s' hs'
      have hs'n : ‖(fun i => (s' i : ℂ))‖ ≤ r := by
        refine (pi_norm_le_iff_of_nonneg hr0.le).mpr fun i => ?_
        rw [Complex.norm_natCast]
        exact (Nat.cast_le.mpr (hs' i)).trans hr
      have hf : Differentiable ℂ fun w : ℂ => F (Fin.cons w fun i => (s' i : ℂ)) :=
        hF.comp (differentiable_finCons_left _)
      have h1 := norm_le_of_small_values hf hε hr hr0 hR (ε := ε) (M := M)
        (fun s hs => by
          have := hgrid (Fin.cons s s') fun i => Fin.cases (by simpa using hs)
            (fun j => by simpa using hs' j) i
          convert this using 3
          funext i
          refine Fin.cases ?_ (fun j => ?_) i <;> simp)
        (fun w hw => hbound _ (norm_finCons_le _ _ hw.le (hs'n.trans (by linarith)))) ha
      refine h1.trans (add_le_add le_rfl ?_)
      have : 3 * (N + 1) * ε * (16 * r) ^ N / N.factorial =
          (3 * (N + 1) * (16 * r) ^ N / N.factorial) * ε := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) hε
    obtain ⟨a, z', rfl⟩ : ∃ a z', z = Fin.cons a z' :=
      ⟨z 0, Fin.tail z, (Fin.cons_self_tail z).symm⟩
    have ha : ‖a‖ ≤ r := by
      simpa using (norm_le_pi_norm (Fin.cons a z' : Fin (t + 1) → ℂ) 0).trans hz
    have hz' : ‖z'‖ ≤ r := by
      refine (pi_norm_le_iff_of_nonneg hr0.le).mpr fun j => ?_
      simpa using (norm_le_pi_norm (Fin.cons a z' : Fin (t + 1) → ℂ) j.succ).trans hz
    have hε' : 0 ≤ ε' := by positivity
    have h2 := ih ε' hε' (fun z' => F (Fin.cons a z')) (hF.comp (differentiable_finCons_right a))
      (fun s' hs' => hstep a ha s' hs')
      (fun w hw => hbound _ (norm_finCons_le _ _ (ha.trans (by linarith)) hw)) z' hz'
    set Y' := M * (4 * r / R) ^ (N + 1)
    set K := gridK N r
    have hX : 0 ≤ ((t : ℝ) + 1) * K ^ t * Y' := by positivity
    calc ‖F (Fin.cons a z')‖ ≤ t * K ^ t * Y' + K ^ t * (Y' + K * ε) := h2
      _ = ((t : ℝ) + 1) * K ^ t * Y' + K ^ t * K * ε := by ring
      _ ≤ (((t : ℝ) + 1) * K ^ t * Y') * K + K ^ t * K * ε := by
        linarith [le_mul_of_one_le_right hX hK]
      _ = ((t + 1 : ℕ) : ℝ) * K ^ (t + 1) * Y' + K ^ (t + 1) * ε := by
        push_cast
        ring

theorem gridK_le {N : ℕ} {r : ℝ} (hN : 1 ≤ N) (hr : (N : ℝ) ≤ r) :
    gridK N r ≤ 3 * (96 * r / N) ^ N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hr0 : 0 < r := hN0.trans_le hr
  have hq : 1 ≤ 96 * r / N := by rw [le_div_iff₀ hN0]; linarith
  refine max_le ?_ ?_
  · nlinarith [one_le_pow₀ (n := N) hq]
  · have hfac : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
    have he : (N : ℝ) ^ N / N.factorial ≤ 3 ^ N := by
      refine (Real.pow_div_factorial_le_exp _ hN0.le N).trans ?_
      rw [← Real.exp_one_rpow, Real.rpow_natCast]
      exact pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le N
    have h2 : (N : ℝ) + 1 ≤ 2 ^ N := by
      have := Nat.lt_two_pow_self (n := N)
      exact_mod_cast this
    have hsplit : (16 * r) ^ N / N.factorial = (16 * r / N) ^ N * ((N : ℝ) ^ N / N.factorial) := by
      rw [div_pow]
      field_simp
    calc 3 * (N + 1) * (16 * r) ^ N / N.factorial
        = 3 * (N + 1) * ((16 * r / N) ^ N * ((N : ℝ) ^ N / N.factorial)) := by
          rw [← hsplit]; ring
      _ ≤ 3 * 2 ^ N * ((16 * r / N) ^ N * 3 ^ N) := by gcongr
      _ = 3 * (96 * r / N) ^ N := by
        rw [show (96 * r / N) = 2 * (16 * r / N) * 3 by ring, mul_pow, mul_pow]
        ring

/-- **Schwarz lemma on a grid** (Masser 1984, Lemma 10). -/
theorem norm_le_of_grid (t : ℕ) :
    ∃ c : ℝ, 2 ≤ c ∧ ∀ (N : ℕ) (r R M : ℝ), 1 ≤ N → (N : ℝ) ≤ r → c * r ≤ R →
      ∀ F : (Fin t → ℂ) → ℂ, Differentiable ℂ F →
        (∀ s : Fin t → ℕ, (∀ i, s i ≤ N) → F (fun i => (s i : ℂ)) = 0) →
        (∀ w, ‖w‖ ≤ R → ‖F w‖ ≤ M) →
        ∀ z, ‖z‖ ≤ r → ‖F z‖ ≤ M * (c * r / R) ^ (N + 1) * (c * r / N) ^ (t * N) := by
  refine ⟨576, by norm_num, fun N r R M hN hr hR F hF hgrid hbound z hz => ?_⟩
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hr0 : 0 < r := hN0.trans_le hr
  have hR0 : 0 < R := by nlinarith
  have hM : 0 ≤ M := (norm_nonneg _).trans (hbound 0 (by simp [hR0.le]))
  have h := norm_le_of_grid_small hN hr (by linarith) hM t 0 le_rfl F hF
    (fun s hs => by rw [hgrid s hs, norm_zero]) hbound z hz
  rw [mul_zero, add_zero] at h
  refine h.trans ?_
  have hq : 1 ≤ 96 * r / N := by rw [le_div_iff₀ hN0]; linarith
  have hY : (4 * r / R) ^ (N + 1) ≤ (576 * r / R) ^ (N + 1) :=
    pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (by linarith) hR0.le) _
  have hT : (t : ℝ) * gridK N r ^ t ≤ (576 * r / N) ^ (t * N) := by
    have h6 : (t : ℝ) * 3 ^ t ≤ 6 ^ (t * N) := by
      have h1 : (t : ℝ) ≤ 2 ^ t := by exact_mod_cast (Nat.lt_two_pow_self (n := t)).le
      calc (t : ℝ) * 3 ^ t ≤ 2 ^ t * 3 ^ t := by gcongr
        _ = 6 ^ t := by rw [← mul_pow]; norm_num
        _ ≤ 6 ^ (t * N) := pow_le_pow_right₀ (by norm_num) (Nat.le_mul_of_pos_right t hN)
    calc (t : ℝ) * gridK N r ^ t ≤ t * (3 * (96 * r / N) ^ N) ^ t := by
          gcongr
          · exact zero_le_one.trans (one_le_gridK N r)
          · exact gridK_le hN hr
      _ = (t * 3 ^ t) * (96 * r / N) ^ (t * N) := by rw [mul_pow, ← pow_mul, mul_comm N t]; ring
      _ ≤ 6 ^ (t * N) * (96 * r / N) ^ (t * N) := by gcongr
      _ = (576 * r / N) ^ (t * N) := by
        rw [← mul_pow]
        congr 1
        ring
  calc (t : ℝ) * gridK N r ^ t * (M * (4 * r / R) ^ (N + 1))
      ≤ (576 * r / N) ^ (t * N) * (M * (576 * r / R) ^ (N + 1)) := by gcongr
    _ = M * (576 * r / R) ^ (N + 1) * (576 * r / N) ^ (t * N) := by ring

end SectionConjecture.Masser
