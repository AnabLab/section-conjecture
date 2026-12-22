import SectionConjecture.PartI.SplitRank

/-!
# The rank step of draft Lemma 5.2 (`lem:approx`)

The draft proves that multiplication by a nonzero `b ∈ 𝔽_p[[P]]` on `𝔽_p[P/P_j]` has rank
`(1 - o(1))[P : P_j]`. On associated graded rings it reads: in the truncated polynomial ring
`𝔽_p[X_1, …, X_u]/(X_i^{p^j})`, "if the initial form of `b̄` has degree `t`, multiplication by
it is injective on the span of the monomials with all exponents `< p^j - t`. No term of the
product is lost to truncation there."

We prove this over any field and for any truncation orders, for an arbitrary (not necessarily
homogeneous) `b` having some term of degree `≤ t`. The proof uses the deg-lex least monomials
of `b` and of the second factor: their sum occurs in the product with nonzero coefficient and lies
below the truncation orders. We then derive the codimension bound
`p^{ju} ≤ rank + u t p^{j(u-1)}`, which is the `(1 - o(1))` claim.

The passage from the associated graded ring to `𝔽_p[P/P_j]` itself (filtered ranks dominate
graded ranks) and the identification of the graded ring (uniform generators) are separate.
-/

noncomputable section

namespace SectionConjecture

open MvPolynomial Finset

variable {k σ : Type*} [Field k]

/-- The least monomial of a nonempty set of exponents for the deg-lex order (with respect to some
linear order on the variables). -/
private theorem exists_degLex_min [LinearOrder σ] (s : Finset (σ →₀ ℕ)) (hs : s.Nonempty) :
    ∃ a ∈ s, ∀ x ∈ s, toDegLex a ≤ toDegLex x :=
  s.exists_min_image toDegLex hs

/-- **No term is lost.** If `b` has a monomial of total degree `≤ t` and every monomial of
`Q ≠ 0` stays `t` below the truncation orders, then `b * Q` is not in the truncation ideal. -/
theorem mul_not_mem_truncIdeal {b Q : MvPolynomial σ k} {t : ℕ} {N : σ → ℕ}
    (hb : ∃ ν ∈ b.support, ν.degree ≤ t) (hQ : Q ≠ 0)
    (hQN : ∀ μ ∈ Q.support, ∀ i, μ i + t < N i) :
    b * Q ∉ truncIdeal N := by
  classical
  let _ : LinearOrder σ := IsWellOrder.linearOrder WellOrderingRel
  obtain ⟨ν, hν, hνt⟩ := hb
  obtain ⟨a₀, ha₀, hamin⟩ := exists_degLex_min b.support ⟨ν, hν⟩
  obtain ⟨b₀, hb₀, hbmin⟩ := exists_degLex_min Q.support
    (Finset.nonempty_iff_ne_empty.mpr (by rwa [Ne, support_eq_empty]))
  -- the coefficient of `a₀ + b₀` in the product is the product of the two least coefficients
  have hcoeff : (b * Q).coeff (a₀ + b₀) = b.coeff a₀ * Q.coeff b₀ := by
    rw [coeff_mul, Finset.sum_eq_single (a₀, b₀)]
    · rintro ⟨x₁, x₂⟩ hx hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      dsimp only at hx ⊢
      by_contra hc
      have h1 : x₁ ∈ b.support := mem_support_iff.mpr (left_ne_zero_of_mul hc)
      have h2 : x₂ ∈ Q.support := mem_support_iff.mpr (right_ne_zero_of_mul hc)
      have l1 := hamin x₁ h1
      have l2 := hbmin x₂ h2
      have hsum : toDegLex x₁ + toDegLex x₂ = toDegLex a₀ + toDegLex b₀ := by
        rw [← toDegLex_add, ← toDegLex_add, hx]
      rcases eq_or_lt_of_le l1 with e1 | e1
      · have e1' : x₁ = a₀ := toDegLex.injective e1.symm
        subst e1'
        exact hne (Prod.ext rfl (add_left_cancel (a := x₁) (by simpa using hx)))
      · have := add_lt_add_of_lt_of_le e1 l2
        rw [hsum] at this
        exact lt_irrefl _ this
    · intro h
      exact (h (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl)).elim
  have hne : (b * Q).coeff (a₀ + b₀) ≠ 0 := by
    rw [hcoeff]
    exact mul_ne_zero (mem_support_iff.mp ha₀) (mem_support_iff.mp hb₀)
  -- `a₀` has degree at most `t`, so `a₀ + b₀` lies below the truncation orders
  have hdeg : a₀.degree ≤ t :=
    (Finsupp.DegLex.monotone_degree (hamin ν hν)).trans hνt
  intro hI
  rw [truncIdeal, mem_ideal_span_monomial_image] at hI
  obtain ⟨_, ⟨i, rfl⟩, hle⟩ := hI _ (mem_support_iff.mpr hne)
  have h1 := Finsupp.single_le_iff.mp hle
  have h2 := hQN b₀ hb₀ i
  have h3 := (Finsupp.le_degree i a₀).trans hdeg
  simp only [Finsupp.coe_add, Pi.add_apply] at h1
  omega

/-- Multiplication by `b` on the truncated polynomial ring. -/
def truncMul (N : σ → ℕ) (b : MvPolynomial σ k) :
    (MvPolynomial σ k ⧸ truncIdeal N) →ₗ[k] (MvPolynomial σ k ⧸ truncIdeal N) :=
  LinearMap.mulLeft k (Ideal.Quotient.mk _ b)

/-- **Rank step of Lemma 5.2, truncated form.** If `b` has a monomial of total degree `≤ t`,
then multiplication by `b` on `k[X]/(X_i^{N_i})` has rank at least `∏ (N_i - t)`. -/
theorem prod_sub_le_finrank_range_truncMul [Fintype σ] {b : MvPolynomial σ k} {t : ℕ}
    (hb : ∃ ν ∈ b.support, ν.degree ≤ t) (N : σ → ℕ) :
    ∏ i, (N i - t) ≤ Module.finrank k (LinearMap.range (truncMul N b)) := by
  classical
  have := finite_quotient_truncIdeal (k := k) N
  let box : Finset (σ →₀ ℕ) :=
    (Fintype.piFinset fun i => Finset.range (N i - t)).map
      Finsupp.equivFunOnFinite.symm.toEmbedding
  have hmem : ∀ μ ∈ box, ∀ i, μ i + t < N i := by
    intro μ hμ i
    simp only [box, Finset.mem_map, Fintype.mem_piFinset, Finset.mem_range,
      Equiv.coe_toEmbedding] at hμ
    obtain ⟨g, hg, rfl⟩ := hμ
    have := hg i
    rw [Finsupp.coe_equivFunOnFinite_symm]
    omega
  have hcard : box.card = ∏ i, (N i - t) := by
    simp [box, Fintype.card_piFinset]
  have h0 : LinearIndependent k (fun μ : (box : Set (σ →₀ ℕ)) =>
      (monomial (μ : σ →₀ ℕ) (1 : k))) := by
    have := (basisMonomials σ k).linearIndependent.comp
      (fun μ : (box : Set (σ →₀ ℕ)) => (μ : σ →₀ ℕ)) Subtype.val_injective
    simpa [Function.comp_def, coe_basisMonomials] using this
  have hli : LinearIndependent k (fun μ : (box : Set (σ →₀ ℕ)) =>
      Ideal.Quotient.mk (truncIdeal N) (b * monomial (μ : σ →₀ ℕ) 1)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    set Q : MvPolynomial σ k := ∑ μ, g μ • monomial (μ : σ →₀ ℕ) (1 : k) with hQdef
    have hbQ : b * Q ∈ truncIdeal N := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.mkₐ_eq_mk k, hQdef, Finset.mul_sum,
        map_sum]
      simp_rw [mul_smul_comm, map_smul, Ideal.Quotient.mkₐ_eq_mk]
      exact hg
    have hQ : Q = 0 := by
      by_contra hQ
      refine mul_not_mem_truncIdeal hb hQ ?_ hbQ
      intro μ hμ i
      have hsupp : Q ∈ restrictSupport k (box : Set (σ →₀ ℕ)) := by
        refine Submodule.sum_mem _ fun μ _ => Submodule.smul_mem _ _ ?_
        exact (monomial_mem_restrictSupport (R := k)).mpr (Or.inl μ.2)
      exact hmem μ ((mem_restrictSupport_iff (R := k)).mp hsupp hμ) i
    exact Fintype.linearIndependent_iff.mp h0 g hQ
  have hspan := finrank_span_eq_card hli
  simp only [Finset.coe_sort_coe, Fintype.card_coe, hcard] at hspan
  rw [← hspan]
  apply Submodule.finrank_mono
  rw [Submodule.span_le]
  rintro _ ⟨μ, rfl⟩
  exact ⟨Ideal.Quotient.mk _ (monomial (μ : σ →₀ ℕ) 1), by simp [truncMul]⟩

/-- `N^u ≤ (N - t)^u + u t N^{u-1}`. -/
theorem pow_le_sub_pow_add (N t : ℕ) : ∀ u : ℕ, N ^ (u + 1) ≤ (N - t) ^ (u + 1) + (u + 1) * t * N ^ u
  | 0 => by simp; omega
  | u + 1 => by
    have ih := pow_le_sub_pow_add N t u
    have hM : N ≤ (N - t) + t := by omega
    have hMN : (N - t) ^ (u + 1) ≤ N ^ (u + 1) := Nat.pow_le_pow_left (by omega) _
    calc N ^ (u + 2) = N * N ^ (u + 1) := by ring
      _ ≤ N * ((N - t) ^ (u + 1) + (u + 1) * t * N ^ u) := Nat.mul_le_mul_left _ ih
      _ = N * (N - t) ^ (u + 1) + (u + 1) * t * N ^ (u + 1) := by ring
      _ ≤ ((N - t) + t) * (N - t) ^ (u + 1) + (u + 1) * t * N ^ (u + 1) := by gcongr
      _ = (N - t) ^ (u + 2) + t * (N - t) ^ (u + 1) + (u + 1) * t * N ^ (u + 1) := by ring
      _ ≤ (N - t) ^ (u + 2) + t * N ^ (u + 1) + (u + 1) * t * N ^ (u + 1) := by gcongr
      _ = (N - t) ^ (u + 2) + (u + 2) * t * N ^ (u + 1) := by ring

/-- **Rank step of Lemma 5.2, draft form.** On `k[X_1, …, X_u]/(X_i^{p^j})`, of dimension
`p^{ju} = [P : P_j]`, multiplication by any `b` with initial form of degree `≤ t` has corank at
most `u t p^{j(u-1)}`, i.e. rank `(1 - o(1)) p^{ju}` as `j → ∞` with `t, u` fixed. -/
theorem pow_le_finrank_range_truncMul_add [Fintype σ] {b : MvPolynomial σ k} {t : ℕ}
    (hb : ∃ ν ∈ b.support, ν.degree ≤ t) (p j : ℕ) :
    p ^ (j * Fintype.card σ) ≤
      Module.finrank k (LinearMap.range (truncMul (fun _ => p ^ j) b)) +
        Fintype.card σ * t * p ^ (j * (Fintype.card σ - 1)) := by
  have key := prod_sub_le_finrank_range_truncMul hb (fun _ : σ => p ^ j)
  rw [Finset.prod_const, Finset.card_univ] at key
  rcases Nat.eq_zero_or_pos (Fintype.card σ) with h | h
  · rw [h] at key ⊢
    simpa using key
  · obtain ⟨u, hu⟩ : ∃ u, Fintype.card σ = u + 1 := ⟨_, (Nat.succ_pred_eq_of_pos h).symm⟩
    rw [hu] at key ⊢
    have := pow_le_sub_pow_add (p ^ j) t u
    have e1 : p ^ (j * (u + 1)) = (p ^ j) ^ (u + 1) := pow_mul p j (u + 1)
    have e2 : p ^ (j * (u + 1 - 1)) = (p ^ j) ^ u := by rw [Nat.add_sub_cancel, pow_mul]
    rw [e1, e2]
    omega

end SectionConjecture

end

