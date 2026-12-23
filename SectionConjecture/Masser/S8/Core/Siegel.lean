import SectionConjecture.Masser.S8.Core.Arith
import SectionConjecture.Masser.S2.Siegel

/-!
# S8a. The auxiliary polynomial (Masser 1984, Lemma 12)

Let `y s ∈ Fᴼ⁽ᵍ⁾` (for `1 ≤ s ≤ S₀`) be points with coordinates in a number field `F` of
degree `≤ d` and affine heights `≤ H`. If `4 d S₀ ≤ (L' + 1)^(g+1)` there is a nonzero
polynomial `P₀` with integer coefficients, of degree `≤ L'` in each of its `g + 1`
variables, vanishing at all `y s`, whose coefficients satisfy
`log |coeff| ≤ C (log (L' + 1)^(g+1) + d (g+1) L' H + 1)` (`C` from Siegel's lemma S2b).

We work with a single copy (`t = 1` in Masser's notation): the exponents of the final
theorem are worse than Masser's, which does not matter for `masser_core`. The unknowns are
the coefficients of the monomials `∏ y_k^(j k)` with `j k ≤ L'`, the equations are the
values at the points `y s`; the heights of the rows are bounded by the Veronese bound
`Masser.affineHeight_monomials_le_complex`.
-/

open MvPolynomial OAI.NumberTheory.Transcendence Arith Real

namespace SectionConjecture.Masser.S8a

noncomputable section

variable {κ : Type} [Fintype κ] [DecidableEq κ]

omit [DecidableEq κ] in
/-- The exponent vector of a box index. -/
def mono {L' : ℕ} (j : κ → Fin (L' + 1)) : κ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun k => (j k : ℕ)

omit [DecidableEq κ] in
theorem mono_apply {L' : ℕ} (j : κ → Fin (L' + 1)) (k : κ) : mono j k = j k := rfl

omit [DecidableEq κ] in
theorem mono_injective {L' : ℕ} : Function.Injective (mono (κ := κ) (L' := L')) := by
  intro j j' h
  funext k
  exact Fin.ext (by simpa [mono_apply] using DFunLike.congr_fun h k)

omit [DecidableEq κ] in
theorem degree_mono_le {L' : ℕ} (j : κ → Fin (L' + 1)) :
    (mono j).degree ≤ Fintype.card κ * L' := by
  rw [Finsupp.degree_eq_sum]
  calc ∑ k, mono j k ≤ ∑ _k : κ, L' :=
        Finset.sum_le_sum fun k _ => by rw [mono_apply]; exact Nat.lt_succ_iff.mp (j k).2
    _ = Fintype.card κ * L' := by simp

/-- The polynomial with coefficients `x j` at the monomials `mono j`. -/
def boxPoly {L' : ℕ} (x : (κ → Fin (L' + 1)) → ℤ) : MvPolynomial κ ℤ :=
  ∑ j, monomial (mono j) (x j)

theorem coeff_boxPoly {L' : ℕ} (x : (κ → Fin (L' + 1)) → ℤ) (j : κ → Fin (L' + 1)) :
    (boxPoly x).coeff (mono j) = x j := by
  classical
  simp only [boxPoly, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single j]
  · simp
  · intro j' _ hj'
    exact ite_eq_right_iff.mpr fun h => absurd (mono_injective h) hj'
  · simp

theorem coeff_boxPoly_of_not {L' : ℕ} (x : (κ → Fin (L' + 1)) → ℤ) {m : κ →₀ ℕ}
    (hm : ∀ j : κ → Fin (L' + 1), mono j ≠ m) : (boxPoly x).coeff m = 0 := by
  classical
  simp only [boxPoly, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  exact Finset.sum_eq_zero fun j _ => ite_eq_right_iff.mpr fun h => absurd h (hm j)

theorem abs_coeff_boxPoly_le {L' : ℕ} (x : (κ → Fin (L' + 1)) → ℤ) {X : ℝ}
    (hx : ∀ j, |(x j : ℝ)| ≤ exp X) (m : κ →₀ ℕ) :
    ‖(boxPoly x).coeff m‖ ≤ exp X := by
  by_cases h : ∃ j : κ → Fin (L' + 1), mono j = m
  · obtain ⟨j, rfl⟩ := h
    rw [coeff_boxPoly, Int.norm_eq_abs]
    exact hx j
  · push Not at h
    rw [coeff_boxPoly_of_not x h, norm_zero]
    exact (exp_pos X).le

theorem boxPoly_ne_zero {L' : ℕ} {x : (κ → Fin (L' + 1)) → ℤ} (hx : x ≠ 0) :
    boxPoly x ≠ 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
  intro h
  apply hj
  rw [← coeff_boxPoly x j, h]
  simp

theorem totalDegree_boxPoly_le {L' : ℕ} (x : (κ → Fin (L' + 1)) → ℤ) :
    (boxPoly x).totalDegree ≤ Fintype.card κ * L' := by
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => ?_)
  refine (totalDegree_monomial_le _ _).trans ?_
  exact degree_mono_le j

theorem aeval_boxPoly {L' : ℕ} (x : (κ → Fin (L' + 1)) → ℤ) (y : κ → ℂ) :
    aeval y (boxPoly x) = ∑ j, (∏ k, y k ^ (j k : ℕ)) * x j := by
  rw [boxPoly, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp [mono_apply, mul_comm]

/-- Masser's Lemma 12 with one copy: integer coefficients `x j` of the box monomials. -/
theorem exists_auxPoly :
    ∃ C : ℝ, 0 < C ∧ ∀ (g L' S₀ d : ℕ) (H : ℝ) (F : IntermediateField ℚ ℂ)
      [FiniteDimensional ℚ F] (y : ℕ → Option (Fin g) → ℂ),
      Module.finrank ℚ F ≤ d → 0 ≤ H →
      (∀ s, 1 ≤ s → s ≤ S₀ → ∀ k, y s k ∈ F) →
      (∀ s, 1 ≤ s → s ≤ S₀ → affineHeight (y s) ≤ H) →
      4 * d * S₀ ≤ (L' + 1) ^ (g + 1) →
      ∃ x : (Option (Fin g) → Fin (L' + 1)) → ℤ, x ≠ 0 ∧
        (∀ j, |(x j : ℝ)| ≤ exp (C * (log ((L' + 1) ^ (g + 1) : ℕ) +
          d * ((g + 1) * L' * H) + 1))) ∧
        ∀ s, 1 ≤ s → s ≤ S₀ → ∑ j, (∏ k, y s k ^ (j k : ℕ)) * x j = 0 := by
  classical
  obtain ⟨C, hC, hS⟩ := Masser.exists_int_solution
  refine ⟨C, hC, fun g L' S₀ d H F _ y hd hH hyF hyH hdim => ?_⟩
  let J := Option (Fin g) → Fin (L' + 1)
  have hJ : Fintype.card J = (L' + 1) ^ (g + 1) := by
    simp [J, Fintype.card_option]
  let a : Fin S₀ → J → ℂ := fun i j => ∏ k, y (i + 1) k ^ (j k : ℕ)
  have hs1 (i : Fin S₀) : 1 ≤ (i : ℕ) + 1 := Nat.le_add_left 1 i
  have hs2 (i : Fin S₀) : (i : ℕ) + 1 ≤ S₀ := i.2
  have haF (i : Fin S₀) (j : J) : a i j ∈ F :=
    prod_mem fun k _ => pow_mem (hyF _ (hs1 i) (hs2 i) k) _
  have halg (i : Fin S₀) (j : J) : IsAlgebraic ℚ (a i j) := isAlgebraic_of_mem (haF i j)
  have hyalg (i : Fin S₀) (k : Option (Fin g)) : IsAlgebraic ℚ (y (i + 1) k) :=
    isAlgebraic_of_mem (hyF _ (hs1 i) (hs2 i) k)
  have hrank : Module.finrank ℚ (IntermediateField.adjoin ℚ
      (Set.range fun p : Fin S₀ × J => a p.1 p.2)) ≤ d := by
    refine le_trans (IntermediateField.finrank_le_of_le_right ?_) hd
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨p, rfl⟩
    exact haF p.1 p.2
  have hheight (i : Fin S₀) : affineHeight (a i) ≤ (g + 1) * L' * H := by
    have h := affineHeight_monomials_le_complex (y (i + 1)) (hyalg i) ((g + 1) * L')
      (fun j : J => mono j) fun j => by
        simpa [Fintype.card_option] using degree_mono_le j
    simp only [mono_apply] at h
    refine h.trans ?_
    push_cast
    exact mul_le_mul_of_nonneg_left (hyH _ (hs1 i) (hs2 i)) (by positivity)
  have hcardI : 4 * d * Fintype.card (Fin S₀) ≤ Fintype.card J := by
    rw [Fintype.card_fin, hJ]; exact hdim
  have hcardJ : 0 < Fintype.card J := Fintype.card_pos
  obtain ⟨x, hx0, hxeq, hxle⟩ :=
    hS a d ((g + 1) * L' * H) halg hrank (by positivity) hheight hcardI hcardJ
  rw [hJ] at hxle
  set X := C * (log ((L' + 1) ^ (g + 1) : ℕ) + d * ((g + 1) * L' * H) + 1) with hXdef
  refine ⟨x, hx0, fun j => ?_, ?_⟩
  · by_cases hj : x j = 0
    · rw [hj, Int.cast_zero, abs_zero]; exact (exp_pos X).le
    · have hpos : 0 < |(x j : ℝ)| := abs_pos.mpr (by exact_mod_cast hj)
      rw [← exp_log hpos]
      exact exp_le_exp.mpr (hxle j)
  · intro s hs1' hs2'
    obtain ⟨i, rfl⟩ : ∃ i : Fin S₀, (i : ℕ) + 1 = s :=
      ⟨⟨s - 1, by omega⟩, by simp; omega⟩
    exact hxeq i

end

end SectionConjecture.Masser.S8a
