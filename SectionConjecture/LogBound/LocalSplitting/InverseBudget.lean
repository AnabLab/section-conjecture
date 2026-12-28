import SectionConjecture.LogBound.LocalSplitting.ReceiverPrice
import SectionConjecture.LogBound.InverseChart.UniformChart
import SectionConjecture.LogBound.InverseChart.Clearing

/-!
# The global cost of the inverse chart at a varying algebraic centre

Trperiod 779–795, trmark 119–141 and trchoice 42–51. The chart and
the frozen coordinates determine one finite list of regular functions.
At each centre the height of this list controls the mean of the least
slope for the ordinary increments used in the moving substitution.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.LocalSplitting.Receiver.Lift

open OAI.NumberTheory.Transcendence Arith PeriodBounds VolumeComparison Puiseux
open MarkedCharts MovingGates
open scoped Classical

section Helpers

open InverseChart MvPowerSeries

variable {F Z I R σ : Type} [Field F] [Fintype Z] [Fintype I] [CommRing R] [Fintype σ]

/-- At a nonarchimedean absolute value, if `1 ≤ w b` and `w b` bounds the values under `c` of
the entries of `L` and of the coefficients of `P`, then every coefficient of degree `n` of a
centred solution of `chartSystem η c L P` has absolute value at most `w b ^ (2 * n)`. Unlike
`coeff_le_of_cost_le`, the bound has no term count. -/
private theorem chartSystem_coeff_le [DecidableEq Z] (η : I → Option Z) (c : R →+* F)
    (L : σ → I → R) (P : σ → σ × σ → MvPolynomial σ R) (w : AbsoluteValue F ℝ)
    (hw : IsNonarchimedean w) {y : σ → MvPowerSeries Z F}
    (h : (chartSystem η c L P).Solves X y) (h₀ : ∀ i, constantCoeff (y i) = 0) {b : F}
    (hb : 1 ≤ w b) (hL : ∀ i l, w (c (L i l)) ≤ w b)
    (hP : ∀ i e d, d ∈ (P i e).support → w (c ((P i e).coeff d)) ≤ w b) (i : σ)
    (d : Z →₀ ℕ) : w (coeff d (y i)) ≤ w b ^ (2 * d.degree) := by
  have hb₀ : b ≠ 0 := by
    rintro rfl
    norm_num at hb
  have hwb : 0 < w b := w.pos hb₀
  let A : Subring F :=
    { carrier := {z | w z ≤ 1}
      one_mem' := (map_one w).le
      mul_mem' := fun {x y} hx hy => (map_mul w x y).le.trans
        ((mul_le_of_le_one_left (w.nonneg _) hx).trans hy)
      zero_mem' := (map_zero w).le.trans zero_le_one
      add_mem' := fun hx hy => (hw _ _).trans (max_le hx hy)
      neg_mem' := fun hx => (w.map_neg _).le.trans hx }
  have hA (z : F) (hz : w z ≤ w b) : b⁻¹ * z ∈ A := by
    change w (b⁻¹ * z) ≤ 1
    rw [map_mul, map_inv₀]
    exact inv_mul_le_one_of_le₀ hz hwb.le
  have hc := h.scaled h₀ (inv_ne_zero hb₀) A (by simpa using hA 1 (by simpa using hb))
    (fun i z => by
      change b⁻¹ * ∑ l, (if η l = some z then c (L i l) else 0) ∈ A
      rw [Finset.mul_sum]
      refine sum_mem fun l _ => ?_
      split_ifs
      · exact hA _ (hL i l)
      · rw [mul_zero]
        exact A.zero_mem)
    (fun i e d hd => by
      change b⁻¹ * (MvPolynomial.map c (P i e)).coeff d ∈ A
      simp only [MvPolynomial.coeff_map]
      exact hA _ (hP i e d (MvPolynomial.support_map_subset c (P i e) hd))) i d
  rw [scale_coeff] at hc
  change w ((b⁻¹ ^ 2) ^ d.degree * coeff d (y i)) ≤ 1 at hc
  rwa [map_mul, map_pow, map_pow, map_inv₀, ← pow_mul, inv_pow,
    inv_mul_le_iff₀ (pow_pos hwb _), mul_one] at hc

end Helpers

/-- Fix the chart and coordinate functions before choosing the algebraic
centre, its ground embedding and the Taylor lift. -/
theorem lowest_budget {S : Bottom} (W : Coords S) {k R I Z : Type}
    [Field k] [CommRing R] [Fintype I] [Fintype Z]
    [Algebra (MvPolynomial I k) R] [Algebra.Etale (MvPolynomial I k) R]
    (π : S.A →+* R) (η : I → Option Z) :
    ∃ (F : Finset R) (K : ℝ), 1 ≤ K ∧
      ∀ (q : R →+* qbar) (l : Lift k q η),
        Emb.Budget (l.feasible W π).lowest.val
          (K * (1 + affineHeight (fun r : F => q r.val))) := by
  let _ : Algebra k R := ((algebraMap (MvPolynomial I k) R).comp MvPolynomial.C).toAlgebra
  have : IsScalarTower k (MvPolynomial I k) R := .of_algebraMap_eq fun _ => rfl
  obtain ⟨s, hs⟩ := (Algebra.FiniteType.trans (S := MvPolynomial I k) (A := R)
    inferInstance inferInstance : Algebra.FiniteType k R).out
  let u : s ⊕ Fin (W.g + 1) → R := Sum.elim Subtype.val (π ∘ W.u)
  have hu : Algebra.adjoin k (Set.range u) = ⊤ :=
    top_unique (hs.symm.le.trans (Algebra.adjoin_mono fun x hx => ⟨Sum.inl ⟨x, hx⟩, rfl⟩))
  obtain ⟨L, P, hLP⟩ := InverseChart.exists_universal_system (I := I) u hu
  let F : Finset R := insert 1 ((Finset.univ.image fun p : (s ⊕ Fin (W.g + 1)) × I =>
    L p.1 p.2) ∪ Finset.univ.biUnion fun p : (s ⊕ Fin (W.g + 1)) ×
      ((s ⊕ Fin (W.g + 1)) × (s ⊕ Fin (W.g + 1))) =>
        (P p.1 p.2).support.image fun d => (P p.1 p.2).coeff d)
  have hF₁ : (1 : R) ∈ F := Finset.mem_insert_self _ _
  have hFL (i : s ⊕ Fin (W.g + 1)) (j : I) : L i j ∈ F :=
    Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_image_of_mem (fun p : (s ⊕ Fin (W.g + 1)) × I => L p.1 p.2)
        (Finset.mem_univ (i, j))))
  have hFP (i : s ⊕ Fin (W.g + 1)) (e : (s ⊕ Fin (W.g + 1)) × (s ⊕ Fin (W.g + 1)))
      (d : (s ⊕ Fin (W.g + 1)) →₀ ℕ) (hd : d ∈ (P i e).support) : (P i e).coeff d ∈ F :=
    Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨(i, e), Finset.mem_univ _, Finset.mem_image_of_mem (fun d => (P i e).coeff d) hd⟩))
  let N : ℝ := 1 + ∑ i, ((Fintype.card Z * Fintype.card I : ℝ) +
    ∑ e, ((P i e).support.card : ℝ))
  have hN : 1 ≤ N := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ =>
    add_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun e _ => Nat.cast_nonneg _))
  have hNi (i : s ⊕ Fin (W.g + 1)) :
      (Fintype.card Z * Fintype.card I : ℝ) + ∑ e, ((P i e).support.card : ℝ) ≤ N :=
    (Finset.single_le_sum (f := fun i => (Fintype.card Z * Fintype.card I : ℝ) +
      ∑ e, ((P i e).support.card : ℝ)) (fun _ _ => add_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (Nat.cast_nonneg _)) (Finset.sum_nonneg fun e _ => Nat.cast_nonneg _))
      (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg hN
  refine ⟨F, 2 * (1 + Real.log N), by linarith, fun q l => ?_⟩
  set x : F → qbar := fun r => q r.val
  have hx : (Set.range x).Finite := Set.finite_range x
  have hq (r : R) : MvPowerSeries.constantCoeff (l.map r) = q r :=
    RingHom.congr_fun l.through.2 r
  have hk : (MvPowerSeries.C.comp q).comp (algebraMap k R) = l.map.comp (algebraMap k R) := by
    refine RingHom.ext fun a => ?_
    obtain ⟨b, hb⟩ := l.onChart.ground a
    change MvPowerSeries.C (q (algebraMap (MvPolynomial I k) R (MvPolynomial.C a))) =
      l.map (algebraMap (MvPolynomial I k) R (MvPolynomial.C a))
    rw [← hq, hb, MvPowerSeries.constantCoeff_C]
  have hX (i : I) : l.map (algebraMap (MvPolynomial I k) R (MvPolynomial.X i)) -
      MvPowerSeries.C (q (algebraMap (MvPolynomial I k) R (MvPolynomial.X i))) =
        (η i).elim 0 MvPowerSeries.X := by
    have hm : l.map (algebraMap (MvPolynomial I k) R (MvPolynomial.X i)) =
        MvPowerSeries.C (q (algebraMap (MvPolynomial I k) R (MvPolynomial.X i))) +
          (η i).elim 0 MvPowerSeries.X := by
      simpa [base, coord] using RingHom.congr_fun l.through.1 (MvPolynomial.X i)
    rw [hm, add_sub_cancel_left]
  let y : s ⊕ Fin (W.g + 1) → MvPowerSeries Z qbar :=
    fun i => l.map (u i) - MvPowerSeries.C (q (u i))
  have hS : (InverseChart.chartSystem η q L P).Solves MvPowerSeries.X y :=
    InverseChart.chartSystem_solves η q L P fun i => by
      have h := hLP (MvPowerSeries.C.comp q) l.map hk i
      simp only [RingHom.comp_apply, hX] at h
      exact h
  have h₀ (i : s ⊕ Fin (W.g + 1)) : MvPowerSeries.constantCoeff (y i) = 0 := by
    simp [y, hq]
  have hy (j : Fin (W.g + 1)) (d : Z →₀ ℕ) (hd : d ≠ 0) :
      MvPowerSeries.coeff d (y (Sum.inr j)) = MvPowerSeries.coeff d (l.map (π (W.u j))) := by
    simp [y, u, MvPowerSeries.coeff_C, hd]
  have key (v : Emb qbar) :
      2 * (v.logsAff x + v.arch (Real.log N)) ∈ (l.increments W π).costs v := by
    have hA := v.logsAff_nonneg hx
    refine l.costs_of_coeff W π v
      (mul_nonneg zero_le_two (add_nonneg hA (v.arch_nonneg hlogN))) fun j d hd => ?_
    rw [← hy j d hd]
    have hF (r : R) (hr : r ∈ F) : v.abv (q r) ≤ Real.exp (v.logsAff x) :=
      v.abv_le_exp_logsAff hx ⟨r, hr⟩
    by_cases hv : v.base = none
    · have harch : v.arch (Real.log N) = Real.log N := by simp [Emb.arch, hv]
      have hNA : 1 ≤ N * Real.exp (v.logsAff x) :=
        one_le_mul_of_one_le_of_one_le hN (Real.one_le_exp hA)
      have hM (i : s ⊕ Fin (W.g + 1)) :
          InverseChart.System.cost v.abv (InverseChart.chartSystem η q L P) i ≤
            N * Real.exp (v.logsAff x) := by
        refine (InverseChart.chartSystem_cost_le η q L P v.abv (fun r => v.abv (q r))
          (fun r => le_rfl) i).trans ?_
        have hle (r : R) (hr : r ∈ F) : |v.abv (q r)| ≤ Real.exp (v.logsAff x) := by
          rw [abs_of_nonneg (v.abv.nonneg _)]
          exact hF r hr
        calc _ ≤ (∑ _z : Z, ∑ _l : I, Real.exp (v.logsAff x)) +
              ∑ e, ∑ _d ∈ (P i e).support, Real.exp (v.logsAff x) := by
              gcongr with z _ l _ e _ d hd
              · exact hle _ (hFL i l)
              · exact hle _ (hFP i e d hd)
          _ = ((Fintype.card Z * Fintype.card I : ℝ) + ∑ e, ((P i e).support.card : ℝ)) *
              Real.exp (v.logsAff x) := by
              simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_mul,
                add_mul]
              ring
          _ ≤ N * Real.exp (v.logsAff x) := by gcongr; exact hNi i
      have h := InverseChart.coeff_le_of_cost_le v.abv hS h₀ hM (Sum.inr j) d
      rw [max_eq_right hNA] at h
      refine h.trans_eq ?_
      rw [harch, ← pow_mul, show N * Real.exp (v.logsAff x) = Real.exp (v.logsAff x + Real.log N)
        by rw [Real.exp_add, Real.exp_log (by linarith), mul_comm], ← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    · have harch : v.arch (Real.log N) = 0 := by simp [Emb.arch, hv]
      obtain ⟨r₀, hr₀, hmax⟩ := F.exists_max_image (fun r => v.abv (q r)) ⟨1, hF₁⟩
      have hb : 1 ≤ v.abv (q r₀) := by simpa using hmax 1 hF₁
      refine (chartSystem_coeff_le η q L P v.abv (v.isNonarchimedean hv) hS h₀ hb
        (fun i l => hmax _ (hFL i l)) (fun i e d hd => hmax _ (hFP i e d hd)) (Sum.inr j)
          d).trans ?_
      rw [harch, add_zero]
      calc v.abv (q r₀) ^ (2 * d.degree) ≤ Real.exp (v.logsAff x) ^ (2 * d.degree) :=
            pow_le_pow_left₀ (v.abv.nonneg _) (hF r₀ hr₀) _
        _ = Real.exp (2 * v.logsAff x * d.degree) := by
            rw [← Real.exp_nat_mul]
            congr 1
            push_cast
            ring
  refine ((((Emb.budget_logsAff hx).add (Emb.budget_arch hlogN)).mul zero_le_two).of_le
    (l.feasible W π).lowest.nonneg fun v => (l.feasible W π).lowest_le (key v)).mono ?_
  nlinarith [mul_nonneg (affineHeight_nonneg x) hlogN]

end SectionConjecture.LogBound.LocalSplitting.Receiver.Lift
