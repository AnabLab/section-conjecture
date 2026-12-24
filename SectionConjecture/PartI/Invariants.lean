import SectionConjecture.PartI.SplitRank

/-!
# The invariant-ring step of draft Prop 4.4 (`prop:splitrank`)

Put `R = 𝔽_p[X_1, …, X_d]` and let `B` be the subalgebra of `GL_d(𝔽_p)`-invariants. The draft says:
"There is an absolute bound `m_0` depending only on `d, p, l` on the number of module generators
of `R` over `B^{p^l}`. Indeed each `X_i` is a root of the monic polynomial
`∏_{v' ∈ 𝔽_p^d} (t + v'ᵗ X)` with invariant coefficients. Its `p^l`-th power is a monic equation
over `B^{p^l}`. Thus one can use monomials with each exponent `< p^{d+l}`." Then
`dim \overline{P B^{p^l}} ≥ m_0^{-1} dim \overline{P R}`.

We prove both statements, with `m_0 = (p^{d+l})^d`.
-/

noncomputable section

namespace SectionConjecture

open MvPolynomial Finset

/-! ### Module generation gives a dimension bound -/

section General

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A]

theorem finrank_sum_le {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    {ι : Type*} (G : Finset ι) (W : ι → Submodule k V) :
    Module.finrank k (∑ g ∈ G, W g : Submodule k V) ≤ ∑ g ∈ G, Module.finrank k (W g) := by
  classical
  induction G using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, Submodule.zero_eq_bot, finrank_bot]
  | insert a G ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (Nat.add_le_add_left ih _)

theorem sum_mem_sum_submodule {V : Type*} [AddCommGroup V] [Module k V] {ι : Type*}
    (G : Finset ι) (W : ι → Submodule k V) (f : ι → V) (hf : ∀ i ∈ G, f i ∈ W i) :
    ∑ i ∈ G, f i ∈ (∑ i ∈ G, W i : Submodule k V) := by
  classical
  induction G using Finset.induction_on with
  | empty => simp
  | insert a G ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Submodule.add_eq_sup]
    exact Submodule.add_mem_sup (hf a (Finset.mem_insert_self _ _))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- **Dimension bound from module generators.** Suppose every element of `A` is `∑_{g ∈ G} m_g g`
with all `m_g` in a `k`-subspace `M`. Then the image of `P·A` in `A/I` has dimension at most
`#G` times the dimension of the image of `P·M`. -/
theorem finrank_image_mul_le (I : Ideal A) [FiniteDimensional k (A ⧸ I)] (M : Submodule k A)
    {ι : Type*} (G : Finset ι) (gen : ι → A)
    (hG : ∀ a : A, ∃ m : ι → A, (∀ g, m g ∈ M) ∧ a = ∑ g ∈ G, m g * gen g) (P : A) :
    Module.finrank k ((Ideal.map (Ideal.Quotient.mk I) (Ideal.span {P})).restrictScalars k) ≤
      G.card * Module.finrank k
        ((M.map (LinearMap.mulLeft k P)).map (Ideal.Quotient.mkₐ k I).toLinearMap) := by
  set WS := (M.map (LinearMap.mulLeft k P)).map (Ideal.Quotient.mkₐ k I).toLinearMap
  have hle : (Ideal.map (Ideal.Quotient.mk I) (Ideal.span {P})).restrictScalars k ≤
      ∑ g ∈ G, WS.map (LinearMap.mulLeft k (Ideal.Quotient.mk I (gen g))) := by
    intro x hx
    rw [Submodule.restrictScalars_mem, Ideal.map_span, Set.image_singleton,
      Ideal.mem_span_singleton] at hx
    obtain ⟨y, rfl⟩ := hx
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨m, hm, rfl⟩ := hG a
    rw [← map_mul, Finset.mul_sum, map_sum]
    refine sum_mem_sum_submodule _ _ _ fun g _ => ?_
    refine ⟨Ideal.Quotient.mk I (P * m g), ⟨P * m g, ⟨m g, hm g, rfl⟩, rfl⟩, ?_⟩
    simp only [LinearMap.mulLeft_apply, ← map_mul]
    ring_nf
  calc _ ≤ Module.finrank k (∑ g ∈ G, WS.map (LinearMap.mulLeft k (Ideal.Quotient.mk I (gen g))) :
          Submodule k (A ⧸ I)) := Submodule.finrank_mono hle
    _ ≤ ∑ g ∈ G, Module.finrank k (WS.map (LinearMap.mulLeft k (Ideal.Quotient.mk I (gen g)))) :=
        finrank_sum_le _ _
    _ ≤ ∑ _g ∈ G, Module.finrank k WS :=
        Finset.sum_le_sum fun g _ => Submodule.finrank_map_le _ _
    _ = _ := by rw [Finset.sum_const, smul_eq_mul]

end General

/-! ### Integrality gives monomial generators -/

section Integral

variable {k σ : Type*} [Field k] [Fintype σ] [DecidableEq σ]

/-- The monomials with all exponents below `D`. -/
def monomialsBelow (D : ℕ) : Finset (σ →₀ ℕ) :=
  (Fintype.piFinset fun _ => Finset.range D).map Finsupp.equivFunOnFinite.symm.toEmbedding

theorem mem_monomialsBelow {D : ℕ} {μ : σ →₀ ℕ} : μ ∈ monomialsBelow D ↔ ∀ i, μ i < D := by
  simp only [monomialsBelow, Finset.mem_map, Fintype.mem_piFinset, Finset.mem_range,
    Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨g, hg, rfl⟩ i
    rw [Finsupp.coe_equivFunOnFinite_symm]
    exact hg i
  · intro h
    exact ⟨μ, h, Finsupp.equivFunOnFinite_symm_coe μ⟩

theorem card_monomialsBelow (D : ℕ) : (monomialsBelow (σ := σ) D).card = D ^ Fintype.card σ := by
  simp [monomialsBelow, Fintype.card_piFinset]

/-- **Monomial generators from monic equations.** Let `S` be a subalgebra of `k[X]` such that each
variable satisfies a monic equation of degree `D` with coefficients in `S`. Then every polynomial
is an `S`-combination of the monomials with all exponents `< D`. -/
theorem exists_sum_monomialsBelow (S : Subalgebra k (MvPolynomial σ k)) (D : ℕ)
    (hX : ∀ i, ∃ F : Polynomial (MvPolynomial σ k), F.Monic ∧ F.natDegree = D ∧
      (∀ n, F.coeff n ∈ S) ∧ F.eval (X i) = 0)
    (Q : MvPolynomial σ k) :
    ∃ s : (σ →₀ ℕ) → MvPolynomial σ k, (∀ μ, s μ ∈ S) ∧
      Q = ∑ μ ∈ monomialsBelow D, s μ * monomial μ 1 := by
  classical
  -- the `S`-span of the generators, as a set closed under the needed operations
  let T : Set (MvPolynomial σ k) :=
    {a | ∃ s : (σ →₀ ℕ) → MvPolynomial σ k, (∀ μ, s μ ∈ S) ∧
      a = ∑ μ ∈ monomialsBelow D, s μ * monomial μ 1}
  have hT0 : (0 : MvPolynomial σ k) ∈ T := ⟨0, fun _ => S.zero_mem, by simp⟩
  have hTadd : ∀ a b, a ∈ T → b ∈ T → a + b ∈ T := by
    rintro a b ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩
    exact ⟨s + t, fun g => S.add_mem (hs g) (ht g), by simp [add_mul, Finset.sum_add_distrib]⟩
  have hTsmul : ∀ c a, c ∈ S → a ∈ T → c * a ∈ T := by
    rintro c a hc ⟨s, hs, rfl⟩
    exact ⟨fun g => c * s g, fun g => S.mul_mem hc (hs g), by simp [Finset.mul_sum, mul_assoc]⟩
  let Tsub : AddSubmonoid (MvPolynomial σ k) :=
    { carrier := T, zero_mem' := hT0, add_mem' := fun ha hb => hTadd _ _ ha hb }
  have hgen : ∀ μ ∈ monomialsBelow (σ := σ) D, monomial μ (1 : k) ∈ T := by
    intro μ hμ
    refine ⟨fun ν => if ν = μ then 1 else 0, fun ν => ?_, ?_⟩
    · by_cases h : ν = μ
      · simp only [h, ite_true]; exact S.one_mem
      · simp only [h, ite_false]; exact S.zero_mem
    · rw [Finset.sum_eq_single μ]
      · simp
      · intro ν _ hν; simp [hν]
      · intro h; exact absurd hμ h
  -- every monomial lies in `T`, by strong induction on the degree
  have hmono : ∀ n (μ : σ →₀ ℕ), μ.degree = n → monomial μ (1 : k) ∈ T := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro μ hμ
      by_cases hall : ∀ i, μ i < D
      · exact hgen μ (mem_monomialsBelow.mpr hall)
      · push Not at hall
        obtain ⟨i, hi⟩ := hall
        obtain ⟨F, hFm, hFd, hFS, hF0⟩ := hX i
        -- `X_i ^ D = - ∑_{j < D} F_j X_i ^ j`
        have hrel : X i ^ D = -∑ j ∈ Finset.range D, F.coeff j * X i ^ j := by
          have h := hF0
          rw [hFm.as_sum, hFd, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
            Polynomial.eval_finsetSum] at h
          simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
            Polynomial.eval_X] at h
          exact eq_neg_of_add_eq_zero_left h
        set ν := μ - Finsupp.single i D
        have hμν : μ = ν + Finsupp.single i D := by
          ext x
          simp only [ν, Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
            Finsupp.single_apply]
          split_ifs with h
          · subst h; omega
          · omega
        have hsplit : monomial μ (1 : k) =
            -∑ j ∈ Finset.range D, F.coeff j * monomial (ν + Finsupp.single i j) 1 := by
          rw [hμν, ← mul_one (1 : k), ← monomial_mul_monomial, ← X_pow_eq_monomial, hrel, mul_neg,
            Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [X_pow_eq_monomial, mul_left_comm, monomial_mul_monomial, mul_one]
        rw [hsplit, ← neg_one_mul, Finset.mul_sum]
        refine Tsub.sum_mem fun j hj => ?_
        show _ ∈ T
        rw [← mul_assoc]
        refine hTsmul _ _ (S.mul_mem (S.neg_mem S.one_mem) (hFS j)) ?_
        refine ih _ ?_ _ rfl
        rw [← hμ, hμν, map_add, map_add, Finsupp.degree_single, Finsupp.degree_single]
        have := Finset.mem_range.mp hj
        omega
  -- hence every polynomial
  have hQ : Q ∈ T := by
    rw [Q.as_sum]
    refine Tsub.sum_mem fun μ _ => ?_
    show _ ∈ T
    have : monomial μ (Q.coeff μ) = C (Q.coeff μ) * monomial μ 1 := by
      rw [C_mul_monomial, mul_one]
    rw [this]
    exact hTsmul _ _ (S.algebraMap_mem _) (hmono _ μ rfl)
  exact hQ

end Integral

/-! ### The invariants of `GL_d(𝔽_p)`

The variables are indexed by a finite type `σ`, and `d` is its cardinality. -/

section GLInvariants

variable (p : ℕ) [hp : Fact p.Prime] (σ : Type*) [Fintype σ] [DecidableEq σ]

local notation "R" => MvPolynomial σ (ZMod p)

/-- The linear substitution `X ↦ g X`. -/
def linSubst (g : GL σ (ZMod p)) : R →ₐ[ZMod p] R :=
  aeval fun i => ∑ j, (g : Matrix σ σ (ZMod p)) i j • X j

/-- The subalgebra `B` of `GL_d(𝔽_p)`-invariant polynomials. -/
def glInvariants : Subalgebra (ZMod p) R :=
  ⨅ g : GL σ (ZMod p), AlgHom.equalizer (linSubst p σ g) (AlgHom.id _ _)

theorem mem_glInvariants {Q : R} :
    Q ∈ glInvariants p σ ↔ ∀ g, linSubst p σ g Q = Q := by
  simp [glInvariants, Algebra.mem_iInf, AlgHom.mem_equalizer]

/-- The `p^l`-th power map, as an algebra map over `𝔽_p`. -/
def frobAlgHom (l : ℕ) : R →ₐ[ZMod p] R :=
  { iterateFrobenius R p l with
    commutes' := fun r => by
      obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective r
      simp [map_natCast] }

/-- `B^{p^l}`. -/
def glInvariantsPow (l : ℕ) : Subalgebra (ZMod p) R :=
  (glInvariants p σ).map (frobAlgHom p σ l)

/-- The polynomial `∏_{v ∈ 𝔽_p^d} (t + vᵗ X)`. -/
def linearFormsPoly : Polynomial R :=
  ∏ v : σ → ZMod p, (Polynomial.X + Polynomial.C (∑ k, v k • X k))

theorem linearFormsPoly_monic : (linearFormsPoly p σ).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_add_C _

theorem linearFormsPoly_natDegree : (linearFormsPoly p σ).natDegree = p ^ Fintype.card σ := by
  rw [linearFormsPoly, Polynomial.natDegree_prod_of_monic _ _ fun _ _ =>
    Polynomial.monic_X_add_C _]
  simp only [Polynomial.natDegree_X_add_C, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    mul_one, Fintype.card_fun, ZMod.card]

theorem linearFormsPoly_eval (i : σ) : (linearFormsPoly p σ).eval (X i) = 0 := by
  classical
  rw [linearFormsPoly, Polynomial.eval_prod]
  refine Finset.prod_eq_zero (Finset.mem_univ (Pi.single i (-1))) ?_
  simp [Pi.single_apply]

theorem linearFormsPoly_coeff_mem (n : ℕ) : (linearFormsPoly p σ).coeff n ∈ glInvariants p σ := by
  rw [mem_glInvariants]
  intro g
  -- the substitution permutes the linear forms
  let M : Matrix σ σ (ZMod p) := g
  let e : (σ → ZMod p) ≃ (σ → ZMod p) :=
    { toFun := fun v => Matrix.vecMul v M
      invFun := fun v => Matrix.vecMul v (↑g⁻¹ : Matrix σ σ (ZMod p))
      left_inv := fun v => by
        simp [M, Matrix.vecMul_vecMul]
      right_inv := fun v => by
        simp [M, Matrix.vecMul_vecMul] }
  have hmap : (linearFormsPoly p σ).map (linSubst p σ g : R →+* R) = linearFormsPoly p σ := by
    rw [linearFormsPoly, Polynomial.map_prod]
    simp only [Polynomial.map_add, Polynomial.map_X, Polynomial.map_C]
    refine Fintype.prod_equiv e _ _ fun v => ?_
    congr 2
    simp only [RingHom.coe_coe, map_sum, map_smul, linSubst, aeval_X, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [e, Equiv.coe_fn_mk, Matrix.vecMul, dotProduct, Finset.sum_smul, M]
  have := congrArg (Polynomial.coeff · n) hmap
  simpa [Polynomial.coeff_map] using this

/-- `(∏_v (t + vᵗX))^{p^l}` is a monic equation of degree `p^{d+l}` for each `X_i` over
`B^{p^l}`. -/
theorem exists_monic_glInvariantsPow (l : ℕ) (i : σ) :
    ∃ F : Polynomial R, F.Monic ∧ F.natDegree = p ^ (Fintype.card σ + l) ∧
      (∀ n, F.coeff n ∈ glInvariantsPow p σ l) ∧ F.eval (X i) = 0 := by
  refine ⟨linearFormsPoly p σ ^ p ^ l, (linearFormsPoly_monic p σ).pow _, ?_, fun n => ?_, ?_⟩
  · rw [(linearFormsPoly_monic p σ).natDegree_pow, linearFormsPoly_natDegree, ← pow_add,
      add_comm]
  · rw [← Polynomial.map_iterateFrobenius_expand, Polynomial.coeff_map]
    refine ⟨_, ?_, rfl⟩
    rw [Polynomial.coeff_expand (pow_pos hp.out.pos _)]
    split_ifs
    · exact linearFormsPoly_coeff_mem p σ _
    · exact (glInvariants p σ).zero_mem
  · rw [Polynomial.eval_pow, linearFormsPoly_eval, zero_pow (pow_ne_zero _ hp.out.ne_zero)]

/-- **Invariant-ring step of Prop 4.4.** Every polynomial in `𝔽_p[X_1..X_d]` is a
`B^{p^l}`-combination of the monomials with all exponents `< p^{d+l}`. -/
theorem exists_sum_glInvariantsPow (l : ℕ) (Q : R) :
    ∃ s : (σ →₀ ℕ) → R, (∀ μ, s μ ∈ glInvariantsPow p σ l) ∧
      Q = ∑ μ ∈ monomialsBelow (p ^ (Fintype.card σ + l)), s μ * monomial μ 1 :=
  exists_sum_monomialsBelow _ _ (exists_monic_glInvariantsPow p σ l) Q

/-- **Prop 4.4: `dim \overline{P B^{p^l}} ≥ m_0^{-1} dim \overline{P R}`** with
`m_0 = (p^{d+l})^d`, for any truncation orders. -/
theorem finrank_image_le_glInvariantsPow (l : ℕ) (t : σ → ℕ) (P : R) :
    Module.finrank (ZMod p)
        ((Ideal.map (Ideal.Quotient.mk (truncIdeal t)) (Ideal.span {P})).restrictScalars
          (ZMod p)) ≤
      (p ^ (Fintype.card σ + l)) ^ Fintype.card σ * Module.finrank (ZMod p)
        ((Subalgebra.toSubmodule (glInvariantsPow p σ l)).map (LinearMap.mulLeft (ZMod p) P)
          |>.map (Ideal.Quotient.mkₐ (ZMod p) (truncIdeal t)).toLinearMap) := by
  classical
  have := finite_quotient_truncIdeal (k := ZMod p) t
  refine (finrank_image_mul_le (truncIdeal t) (Subalgebra.toSubmodule (glInvariantsPow p σ l))
    (monomialsBelow (p ^ (Fintype.card σ + l)))
    (fun μ => monomial μ 1) (fun a => ?_) P).trans ?_
  · obtain ⟨s, hs, h⟩ := exists_sum_glInvariantsPow p σ l a
    exact ⟨s, fun μ => (Subalgebra.mem_toSubmodule _).mpr (hs μ), h⟩
  · rw [card_monomialsBelow]

end GLInvariants

end SectionConjecture

end
