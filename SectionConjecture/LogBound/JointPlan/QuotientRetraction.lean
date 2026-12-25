import SectionConjecture.LogBound.JointPlan.Quotients

/-!
# A quotient test from a bounded retraction

Lemma 17.1 (`lem:table`), the rows with zero output; "The quotient minor" in Proof-RankTable.
A matrix `r` with bounded entries, `r f = 1` and `r (G t) ⊆ F t` gives a quotient test at the
level `t`, without a global splitting of the filtration.

Write `K^I → K^I / F t` in a basis as an onto matrix `B` with kernel `F t`. Among all column
selections `s` (not necessarily injective) take one with `|det B_s|` maximal; it is nonzero,
since some `n` columns of `B` form a basis. The rows `A = B_s⁻¹ B` then have entries of size at
most `1`: by Cramer's rule, `A_{kj}` is the quotient of the minor with column `k` replaced by
column `j` of `B` by the maximal minor. With `Q = A r` and the coordinate inclusion `C` at `s`,
`Q f C = A C = 1`, so the priced minor is the identity. No bound on `B` or on `B_s⁻¹` is needed.

* `QuotientTest.of_step_retraction`.
-/

namespace SectionConjecture.LogBound.JointPlan

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink.Availability
open OAI.NumberTheory.Transcendence PeriodBounds FlagInterpolation Matrix

variable {V : Type} [Field V] [LinearOrder V] [IsStrictOrderedRing V]
  {K : Type} [Field K] [Readout V K]
  {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {p : V → Prop} {F : Tape K I} {G : Tape K J} {f : Matrix J I K}

/-- An onto matrix with kernel `F t`, together with `n` of its columns forming a nonzero
minor. -/
private theorem exists_onto (t : ℤ) :
    ∃ (n : ℕ) (B : Matrix (Fin n) I K) (s₀ : Fin n → I),
      (∀ x, B *ᵥ x = 0 ↔ x ∈ F t) ∧ (B.submatrix id s₀).det ≠ 0 := by
  classical
  let b := Module.finBasis K ((I → K) ⧸ F t)
  let L : (I → K) →ₗ[K] (Fin (Module.finrank K ((I → K) ⧸ F t)) → K) :=
    b.equivFun.toLinearMap ∘ₗ (F t).mkQ
  let B := LinearMap.toMatrix' L
  have hBx (x : I → K) : B *ᵥ x = L x := LinearMap.toMatrix'_mulVec L x
  have hker (x : I → K) : B *ᵥ x = 0 ↔ x ∈ F t := by
    rw [hBx]
    simp [L, Submodule.Quotient.mk_eq_zero]
  have hsurj : Function.Surjective L :=
    b.equivFun.surjective.comp (Submodule.mkQ_surjective _)
  -- The columns of `B` span, so `n` of them form a basis.
  have hspan : Submodule.span K (Set.range B.col) = ⊤ := by
    have hcol : B.col = L ∘ Pi.basisFun K I := funext fun i => by
      rw [Function.comp_apply, Pi.basisFun_apply, ← hBx, mulVec_single_one]
    rw [hcol, Set.range_comp, ← Submodule.map_span, (Pi.basisFun K I).span_eq,
      Submodule.map_top, LinearMap.range_eq_top.mpr hsurj]
  obtain ⟨κ, a, -, hsp, hli⟩ := exists_linearIndependent' K B.col
  have : Finite κ := hli.finite
  have : Fintype κ := Fintype.ofFinite κ
  have hcard : Fintype.card κ = Module.finrank K ((I → K) ⧸ F t) := by
    rw [← finrank_span_eq_card hli, hsp, hspan, finrank_top, Module.finrank_fin_fun]
  let σ := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨_, B, a ∘ σ, hker, ?_⟩
  have hcols : (B.submatrix id (a ∘ σ)).col = B.col ∘ a ∘ σ := rfl
  have hu : IsUnit (B.submatrix id (a ∘ σ)) := by
    rw [← linearIndependent_cols_iff_isUnit, hcols]
    exact hli.comp σ σ.injective
  exact (isUnit_iff_isUnit_det _).mp hu |>.ne_zero

omit [DecidableEq J] in
/-- **A quotient test from a bounded retraction.** If `r` has entries of cost `p`, `r f = 1`
and `r` maps `G t` into `F t`, there is a quotient test at the level `t`. -/
theorem QuotientTest.of_step_retraction [Alcove p] {t : ℤ} {r : Matrix I J K}
    (hr : MaxEntry p r) (hrf : r * f = 1) (hG : ∀ y ∈ G t, r *ᵥ y ∈ F t) :
    Nonempty (QuotientTest p F G f t) := by
  classical
  obtain ⟨n, B, s₀, hker, hs₀⟩ := exists_onto (F := F) t
  -- A column selection with maximal absolute minor.
  obtain ⟨s, -, hs⟩ := Finset.exists_max_image Finset.univ
    (fun s : Fin n → I => abv V (B.submatrix id s).det) ⟨s₀, Finset.mem_univ _⟩
  set D := B.submatrix id s with hDdef
  have hD : D.det ≠ 0 := by
    intro h
    have h₀ := hs s₀ (Finset.mem_univ _)
    rw [h, map_zero] at h₀
    exact hs₀ ((abv V).eq_zero.mp (le_antisymm h₀ ((abv V).nonneg _)))
  have hDu : IsUnit D.det := isUnit_iff_ne_zero.mpr hD
  set A := D⁻¹ * B with hAdef
  -- Cramer's rule bounds the normalized rows.
  have hA : MaxEntry p A := by
    intro k j
    refine Holds.of_le (OneCut.one (p := p)) ?_
    have h₁ : A k j = (D⁻¹ *ᵥ B.col j) k := by
      simp [hAdef, mulVec, dotProduct, mul_apply, Matrix.col]
    have h₂ : (B.submatrix id (Function.update s k j)).det = cramer D (B.col j) k := by
      rw [cramer_apply]
      congr 1
      ext a c
      rw [submatrix_apply, updateCol_apply, Function.update_apply, id]
      split_ifs <;> rfl
    have h₃ : abv V (A k j) * abv V D.det ≤ 1 * abv V D.det := by
      rw [one_mul, ← map_mul, mul_comm, h₁, ← smul_eq_mul, ← Pi.smul_apply,
        det_smul_inv_mulVec_eq_cramer _ _ hDu, ← h₂]
      exact hs _ (Finset.mem_univ _)
    exact le_of_mul_le_mul_right h₃ ((abv V).pos hD)
  -- The coordinate inclusion at the selected columns.
  let C : Matrix I (Fin n) K := Matrix.of fun i k => if s k = i then 1 else 0
  have hC : MaxEntry p C := by
    intro i k
    simp only [C, of_apply]
    split_ifs
    · exact Holds.one
    · exact Holds.zero
  have hBC : B * C = D := by
    ext a k
    simp [C, hDdef, mul_apply]
  have hQfC : A * r * f * C = 1 := by
    rw [Matrix.mul_assoc A r f, hrf, Matrix.mul_one, hAdef, Matrix.mul_assoc, hBC,
      nonsing_inv_mul D hDu]
  have hAx (x : I → K) : A *ᵥ x = D⁻¹ *ᵥ (B *ᵥ x) := by
    rw [hAdef, mulVec_mulVec]
  refine ⟨⟨n, n, C, A * r, hC, hA.mul hr, fun y hy => ?_, fun x hx => ?_, n, ?_,
    Function.Embedding.refl _, Function.Embedding.refl _, ?_, ?_⟩⟩
  · rw [← mulVec_mulVec, hAx, (hker _).mpr (hG y hy), mulVec_zero]
  · have h : D⁻¹ *ᵥ (B *ᵥ x) = 0 := by
      rw [← hAx, ← hx, mulVec_mulVec, Matrix.mul_assoc, hrf, Matrix.mul_one]
    refine (hker x).mp ?_
    rw [← one_mulVec (B *ᵥ x), ← mul_nonsing_inv D hDu, ← mulVec_mulVec, h, mulVec_zero]
  · exact (Submodule.finrank_le _).trans (Module.finrank_fin_fun K).le
  · simp [hQfC]
  · simpa [hQfC] using (Holds.one : Holds p (1 : K))

end

end SectionConjecture.LogBound.JointPlan
