import SectionConjecture.PartI.LeastDegree

/-!
# Filtered rank bounds from a basis of ordered monomials

Draft §5, Lemma 5.2 (`lem:approx`, splitglobal.tex l.257–268) bounds the rank of multiplication
by the reduction `b̄` on `𝔽_p[P/P_j]` through the associated graded ring for the augmentation
ideal, a truncated polynomial ring: "If the initial form of `b̄` has degree `t`, multiplication by
it is injective on the span of the monomials with all exponents `< p^j - t`. No term of the
product is lost to truncation there. This proves the rank bound first on associated graded spaces,
then modulo `p`".

We prove this step for an algebra `A` over a field with a filtration `F` and elements `y i`, such
that
* the ordered monomials `y^γ = y 0 ^ γ 0 * ⋯ * y (d - 1) ^ γ (d - 1)` with all `γ i < N` form a
  basis of `A`, and those of degree `≥ n` span `F n`;
* ordered monomials multiply like monomials, up to terms of higher filtration degree.

These two conditions say that the associated graded ring of `F` is the truncated polynomial ring
`k[X_0, …, X_{d-1}]/(X_i^N)`, with `X_i` the class of `y i`. Multiplication by any `a ∉ F (t + 1)`
then has rank at least `(N - t)^d` (`pow_sub_le_finrank_range_lmul_of_basis`). The proof reads off
the initial form `f` of `a`, a nonzero homogeneous polynomial of degree `s ≤ t`. For exponents `β`
with all `β i < N - s`, the leading term of `a * y^β` is `f X^β`: no term is lost to truncation,
as in `PartI/ApproxRank.lean`. Since `f ≠ 0` and polynomial rings are domains, these leading
terms are independent, and least-degree independence (`PartI/LeastDegree.lean`) transfers this to
the products `a * y^β`. The second condition follows from commutation of the `y i` modulo `F 3`
(`orderedMonomial_mul_sub_mem`).
-/

namespace SectionConjecture

open MvPolynomial Module

section OrderedMonomial

variable {M : Type*} [Monoid M]

/-- The ordered monomial `y 0 ^ γ 0 * ⋯ * y (d - 1) ^ γ (d - 1)` in a possibly noncommutative
monoid. -/
def orderedMonomial {d : ℕ} (y : Fin d → M) (γ : Fin d → ℕ) : M :=
  (List.ofFn fun i ↦ y i ^ γ i).prod

@[simp]
theorem orderedMonomial_fin_zero (y : Fin 0 → M) (γ : Fin 0 → ℕ) : orderedMonomial y γ = 1 := by
  simp [orderedMonomial]

theorem orderedMonomial_succ {d : ℕ} (y : Fin (d + 1) → M) (γ : Fin (d + 1) → ℕ) :
    orderedMonomial y γ = y 0 ^ γ 0 * orderedMonomial (Fin.tail y) (Fin.tail γ) := by
  simp [orderedMonomial, List.ofFn_succ, Fin.tail]

@[simp]
theorem orderedMonomial_zero {d : ℕ} (y : Fin d → M) : orderedMonomial y 0 = 1 := by
  simp [orderedMonomial]

theorem orderedMonomial_single : ∀ {d : ℕ} (y : Fin d → M) (i : Fin d) (n : ℕ),
    orderedMonomial y (Pi.single i n) = y i ^ n
  | 0, _, i, _ => i.elim0
  | d + 1, y, i, n => by
    rw [orderedMonomial_succ]
    cases i using Fin.cases with
    | zero =>
      have h : Fin.tail (Pi.single (0 : Fin (d + 1)) n : Fin (d + 1) → ℕ) = 0 := by
        funext k
        exact Pi.single_eq_of_ne (Fin.succ_ne_zero k) n
      rw [h, orderedMonomial_zero, mul_one, Pi.single_eq_same]
    | succ i =>
      have h : Fin.tail (Pi.single i.succ n : Fin (d + 1) → ℕ) = Pi.single i n := by
        funext k
        simp only [Fin.tail, Pi.single_apply, Fin.succ_inj]
      rw [h, orderedMonomial_single (Fin.tail y) i n,
        Pi.single_eq_of_ne (Fin.succ_ne_zero i).symm, pow_zero, one_mul]
      rfl

end OrderedMonomial

section Filtration

variable {k A : Type*} [Field k] [Ring A] [Algebra k A] {F : ℕ → Submodule k A}
  (hmul : ∀ {m n : ℕ} {a b : A}, a ∈ F m → b ∈ F n → a * b ∈ F (m + n))
include hmul

private theorem comm_mul_left {u₁ u₂ v : A} {m₁ m₂ n : ℕ} (hu₁ : u₁ ∈ F m₁) (hu₂ : u₂ ∈ F m₂)
    (h₁ : u₁ * v - v * u₁ ∈ F (m₁ + n + 1)) (h₂ : u₂ * v - v * u₂ ∈ F (m₂ + n + 1)) :
    u₁ * u₂ * v - v * (u₁ * u₂) ∈ F (m₁ + m₂ + n + 1) := by
  have e : u₁ * u₂ * v - v * (u₁ * u₂) = u₁ * (u₂ * v - v * u₂) + (u₁ * v - v * u₁) * u₂ := by
    noncomm_ring
  rw [e]
  refine add_mem ?_ ?_
  · have := hmul hu₁ h₂
    rwa [show m₁ + (m₂ + n + 1) = m₁ + m₂ + n + 1 by omega] at this
  · have := hmul h₁ hu₂
    rwa [show m₁ + n + 1 + m₂ = m₁ + m₂ + n + 1 by omega] at this

private theorem comm_mul_right {u v₁ v₂ : A} {m n₁ n₂ : ℕ} (hv₁ : v₁ ∈ F n₁) (hv₂ : v₂ ∈ F n₂)
    (h₁ : u * v₁ - v₁ * u ∈ F (m + n₁ + 1)) (h₂ : u * v₂ - v₂ * u ∈ F (m + n₂ + 1)) :
    u * (v₁ * v₂) - v₁ * v₂ * u ∈ F (m + (n₁ + n₂) + 1) := by
  have e : u * (v₁ * v₂) - v₁ * v₂ * u = (u * v₁ - v₁ * u) * v₂ + v₁ * (u * v₂ - v₂ * u) := by
    noncomm_ring
  rw [e]
  refine add_mem ?_ ?_
  · have := hmul h₁ hv₂
    rwa [show m + n₁ + 1 + n₂ = m + (n₁ + n₂) + 1 by omega] at this
  · have := hmul hv₁ h₂
    rwa [show n₁ + (m + n₂ + 1) = m + (n₁ + n₂) + 1 by omega] at this

variable (h1 : (1 : A) ∈ F 0)
include h1

private theorem pow_mem_of_mem_one {u : A} (hu : u ∈ F 1) : ∀ a : ℕ, u ^ a ∈ F a
  | 0 => by simpa using h1
  | a + 1 => by
    rw [pow_succ]
    exact hmul (pow_mem_of_mem_one hmul h1 hu a) hu

/-- An ordered monomial in elements of `F 1` lies in the filtration step of its degree. -/
theorem orderedMonomial_mem : ∀ {d : ℕ} (y : Fin d → A), (∀ i, y i ∈ F 1) →
    ∀ γ : Fin d → ℕ, orderedMonomial y γ ∈ F (∑ i, γ i)
  | 0, y, _, γ => by simpa using h1
  | d + 1, y, hy, γ => by
    rw [orderedMonomial_succ, Fin.sum_univ_succ]
    exact hmul (pow_mem_of_mem_one hmul h1 (hy 0) _)
      (orderedMonomial_mem hmul h1 (Fin.tail y) (fun i ↦ hy i.succ) (Fin.tail γ))

private theorem pow_comm {u v : A} {n : ℕ} (hu : u ∈ F 1) (h : u * v - v * u ∈ F (1 + n + 1)) :
    ∀ a : ℕ, u ^ a * v - v * u ^ a ∈ F (a + n + 1)
  | 0 => by simp
  | a + 1 => by
    rw [pow_succ]
    exact comm_mul_left hmul (pow_mem_of_mem_one hmul h1 hu a) hu (pow_comm hmul h1 hu h a) h

private theorem comm_pow {u v : A} {m : ℕ} (hv : v ∈ F 1) (h : u * v - v * u ∈ F (m + 1 + 1)) :
    ∀ b : ℕ, u * v ^ b - v ^ b * u ∈ F (m + b + 1)
  | 0 => by simp
  | b + 1 => by
    rw [pow_succ]
    exact comm_mul_right hmul (pow_mem_of_mem_one hmul h1 hv b) hv (comm_pow hmul h1 hv h b) h

private theorem orderedMonomial_comm : ∀ {d : ℕ} (y : Fin d → A), (∀ i, y i ∈ F 1) →
    ∀ {v : A} {n : ℕ}, (∀ i, y i * v - v * y i ∈ F (1 + n + 1)) →
    ∀ γ : Fin d → ℕ, orderedMonomial y γ * v - v * orderedMonomial y γ ∈ F (∑ i, γ i + n + 1)
  | 0, y, _, v, n, _, γ => by simp
  | d + 1, y, hy, v, n, h, γ => by
    rw [orderedMonomial_succ, Fin.sum_univ_succ]
    exact comm_mul_left hmul (pow_mem_of_mem_one hmul h1 (hy 0) _)
      (orderedMonomial_mem hmul h1 (Fin.tail y) (fun i ↦ hy i.succ) _)
      (pow_comm hmul h1 (hy 0) (h 0) _)
      (orderedMonomial_comm hmul h1 (Fin.tail y) (fun i ↦ hy i.succ) (fun i ↦ h i.succ) _)

/-- **Ordered monomials multiply like monomials up to higher filtration degree.** If elements
`y i ∈ F 1` commute modulo `F 3`, then `y^α * y^β ≡ y^(α + β)` modulo `F (|α| + |β| + 1)`:
the associated graded ring is commutative and generated by the classes of the `y i`. -/
theorem orderedMonomial_mul_sub_mem : ∀ {d : ℕ} (y : Fin d → A), (∀ i, y i ∈ F 1) →
    (∀ i j, y i * y j - y j * y i ∈ F 3) →
    ∀ α β : Fin d → ℕ, orderedMonomial y α * orderedMonomial y β - orderedMonomial y (α + β) ∈
      F (∑ i, α i + ∑ i, β i + 1)
  | 0, y, _, _, α, β => by simp
  | d + 1, y, hy, hc, α, β => by
    have hy' : ∀ i, Fin.tail y i ∈ F 1 := fun i ↦ hy i.succ
    have hXw := orderedMonomial_comm hmul h1 (Fin.tail y) hy' (v := y 0 ^ β 0) (n := β 0)
      (fun i ↦ comm_pow hmul h1 (hy 0) (hc i.succ 0) (β 0)) (Fin.tail α)
    have IH := orderedMonomial_mul_sub_mem hmul h1 (Fin.tail y) hy' (fun i j ↦ hc i.succ j.succ)
      (Fin.tail α) (Fin.tail β)
    have hu := pow_mem_of_mem_one hmul h1 (hy 0) (α 0)
    have huw := hmul hu (pow_mem_of_mem_one hmul h1 (hy 0) (β 0))
    have hY := orderedMonomial_mem hmul h1 (Fin.tail y) hy' (Fin.tail β)
    have hα : ∑ i, Fin.tail α i = ∑ i : Fin d, α i.succ := rfl
    have hβ : ∑ i, Fin.tail β i = ∑ i : Fin d, β i.succ := rfl
    rw [hα] at hXw IH
    rw [hβ] at IH hY
    have e : ∀ u w X Y Z : A, u * X * (w * Y) - u * w * Z =
        u * (X * w - w * X) * Y + u * w * (X * Y - Z) := fun _ _ _ _ _ ↦ by noncomm_ring
    rw [orderedMonomial_succ, orderedMonomial_succ, orderedMonomial_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ]
    change _ - y 0 ^ (α 0 + β 0) * orderedMonomial (Fin.tail y) (Fin.tail α + Fin.tail β) ∈ _
    rw [pow_add, e]
    refine add_mem ?_ ?_
    · have := hmul (hmul hu hXw) hY
      rwa [show α 0 + (∑ i : Fin d, α i.succ + β 0 + 1) + ∑ i : Fin d, β i.succ =
        α 0 + ∑ i : Fin d, α i.succ + (β 0 + ∑ i : Fin d, β i.succ) + 1 by omega] at this
    · have := hmul huw IH
      rwa [show α 0 + β 0 + (∑ i : Fin d, α i.succ + ∑ i : Fin d, β i.succ + 1) =
        α 0 + ∑ i : Fin d, α i.succ + (β 0 + ∑ i : Fin d, β i.succ) + 1 by omega] at this

end Filtration

section RankBound

variable {k A : Type*} [Field k] [Ring A] [Algebra k A]

private theorem lcoeff_sum_monomial {d : ℕ} {S : Finset (Fin d → ℕ)}
    {toF : (Fin d → ℕ) → (Fin d →₀ ℕ)} (htoF : Function.Injective toF) (c : S → k) (γ₀ : S) :
    lcoeff k (toF γ₀) (∑ γ : S, monomial (toF γ) (c γ)) = c γ₀ := by
  classical
  rw [map_sum, Finset.sum_eq_single γ₀]
  · simp [coeff_monomial]
  · intro γ _ hne
    rw [lcoeff_apply, coeff_monomial, ite_eq_right]
    exact fun h ↦ hne (Subtype.ext (htoF h))
  · simp

/-- **Draft Lemma 5.2, the rank bound through the associated graded ring**
(splitglobal.tex l.257–268, `lem:approx`). Let `F` be a multiplicative filtration of a finite
dimensional algebra with `F 0 = A`. Suppose that the ordered monomials `y^γ` with all `γ i < N`
form a basis, that those of degree `≥ n` span `F n`, and that ordered monomials multiply like
monomials modulo higher filtration degree. Then the associated graded ring is
`k[X_0, …, X_{d-1}]/(X_i^N)`, and multiplication by any `a ∉ F (t + 1)` has rank at least
`(N - t)^d`. The initial form `f` of `a` has degree `s ≤ t`; for `β i < N - s` the leading term of
`a * y^β` is `f X^β`, and no term of it is lost to truncation. -/
theorem pow_sub_le_finrank_range_lmul_of_basis [FiniteDimensional k A] {F : ℕ → Submodule k A}
    (hmul : ∀ {m n : ℕ} {a b : A}, a ∈ F m → b ∈ F n → a * b ∈ F (m + n))
    (htop : F 0 = ⊤) {d N : ℕ} (y : Fin d → A)
    (hspan : ∀ n, F n = Submodule.span k
      (orderedMonomial y '' {γ | (∀ i, γ i < N) ∧ n ≤ ∑ i, γ i}))
    (hli : LinearIndependent k fun γ : Fintype.piFinset (fun _ : Fin d ↦ Finset.range N) ↦
      orderedMonomial y γ)
    (hmono : ∀ α β : Fin d → ℕ, orderedMonomial y α * orderedMonomial y β -
      orderedMonomial y (α + β) ∈ F (∑ i, α i + ∑ i, β i + 1))
    {t : ℕ} {a : A} (ha : a ∉ F (t + 1)) :
    (N - t) ^ d ≤ finrank k (LinearMap.range (Algebra.lmul k A a)) := by
  classical
  set B := Fintype.piFinset (fun _ : Fin d ↦ Finset.range N) with hBdef
  have memB : ∀ γ : Fin d → ℕ, γ ∈ B ↔ ∀ i, γ i < N := by
    intro γ
    simp [hBdef]
  -- the basis of ordered monomials
  have hsp : ⊤ ≤ Submodule.span k (Set.range fun γ : B ↦ orderedMonomial y γ) := by
    rw [← htop, hspan 0]
    refine Submodule.span_mono ?_
    rintro _ ⟨γ, ⟨hγ, -⟩, rfl⟩
    exact ⟨⟨γ, (memB γ).2 hγ⟩, rfl⟩
  let bas : Basis B k A := Basis.mk hli hsp
  have hbas : ∀ γ : B, bas γ = orderedMonomial y γ := fun γ ↦ Basis.mk_apply hli hsp γ
  -- the filtration in coordinates
  have memF : ∀ n z, z ∈ F n ↔ ∀ γ : B, ∑ i, (γ : Fin d → ℕ) i < n → bas.repr z γ = 0 := by
    intro n z
    constructor
    · intro hz
      rw [hspan n] at hz
      induction hz using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨γ', ⟨hγ'N, hγ'n⟩, rfl⟩ := hx
        intro γ hγ
        rw [← hbas ⟨γ', (memB γ').2 hγ'N⟩, bas.repr_self, Finsupp.single_apply, ite_eq_right]
        rintro rfl
        exact absurd hγ'n (not_le.2 hγ)
      | zero => intro γ _; simp
      | add x z _ _ hx hz => intro γ hγ; simp [hx γ hγ, hz γ hγ]
      | smul c x _ hx => intro γ hγ; simp [hx γ hγ]
    · intro h
      rw [← bas.sum_repr z]
      refine Submodule.sum_mem _ fun γ _ ↦ ?_
      by_cases hγ : ∑ i, (γ : Fin d → ℕ) i < n
      · rw [h γ hγ, zero_smul]
        exact zero_mem _
      · refine Submodule.smul_mem _ _ ?_
        rw [hbas, hspan n]
        exact Submodule.subset_span ⟨γ, ⟨(memB γ).1 γ.2, not_lt.1 hγ⟩, rfl⟩
  have hanti : Antitone F := by
    intro m n hmn z hz
    rw [memF] at hz ⊢
    exact fun γ hγ ↦ hz γ (lt_of_lt_of_le hγ hmn)
  have mono_mem : ∀ γ : Fin d → ℕ, (∀ i, γ i < N) → orderedMonomial y γ ∈ F (∑ i, γ i) := by
    intro γ hγ
    rw [hspan]
    exact Submodule.subset_span ⟨γ, ⟨hγ, le_rfl⟩, rfl⟩
  -- the filtration degree `s ≤ t` of `a`
  have hex : ∃ n, a ∉ F (n + 1) := ⟨t, ha⟩
  obtain ⟨s, has1, has, hst⟩ : ∃ s, a ∉ F (s + 1) ∧ a ∈ F s ∧ s ≤ t := by
    refine ⟨Nat.find hex, Nat.find_spec hex, ?_, Nat.find_min' hex ha⟩
    rcases hfind : Nat.find hex with _ | s'
    · rw [htop]
      exact Submodule.mem_top
    · have := Nat.find_min hex (show s' < Nat.find hex by omega)
      simpa using this
  -- the homogeneous components in degree `n`, as polynomials
  let toF : (Fin d → ℕ) → (Fin d →₀ ℕ) := Finsupp.equivFunOnFinite.symm
  have htoF : Function.Injective toF := Finsupp.equivFunOnFinite.symm.injective
  have toF_add : ∀ γ β, toF (γ + β) = toF γ + toF β := fun γ β ↦ by
    ext i
    simp [toF]
  let sym : ℕ → A →ₗ[k] MvPolynomial (Fin d) k := fun n ↦
    bas.constr k fun γ ↦ if ∑ i, (γ : Fin d → ℕ) i = n then monomial (toF γ) 1 else 0
  have sym_bas : ∀ n (γ : B), sym n (bas γ) =
      if ∑ i, (γ : Fin d → ℕ) i = n then monomial (toF γ) 1 else 0 := fun n γ ↦ by
    simp only [sym, Basis.constr_basis]
  have sym_eq : ∀ n z, sym n z = ∑ γ : B,
      monomial (toF γ) (if ∑ i, (γ : Fin d → ℕ) i = n then bas.repr z γ else 0) := by
    intro n z
    conv_lhs => rw [← bas.sum_repr z]
    rw [map_sum]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [map_smul, sym_bas]
    split_ifs <;> simp [smul_monomial]
  have sym_zero : ∀ n z, z ∈ F (n + 1) → sym n z = 0 := by
    intro n z hz
    rw [sym_eq]
    refine Finset.sum_eq_zero fun γ _ ↦ ?_
    split_ifs with h
    · rw [(memF _ _).1 hz γ (by omega), monomial_zero]
    · exact monomial_zero
  -- the initial form `f` of `a`
  set f := sym s a with hfdef
  have hf : f ≠ 0 := by
    obtain ⟨γ₀, hγ₀, hrepr⟩ : ∃ γ : B, ∑ i, (γ : Fin d → ℕ) i < s + 1 ∧ bas.repr a γ ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      exact has1 ((memF _ _).2 hcon)
    have hγ₀s : ∑ i, (γ₀ : Fin d → ℕ) i = s := by
      by_contra hne
      exact hrepr ((memF _ _).1 has γ₀ (by omega))
    intro hf0
    have := congrArg (lcoeff k (toF γ₀)) hf0
    rw [hfdef, sym_eq, lcoeff_sum_monomial htoF, ite_eq_left hγ₀s, map_zero] at this
    exact hrepr this
  -- the leading term of `a * y^β` for `β i < N - s` is `f X^β`
  set B' := Fintype.piFinset (fun _ : Fin d ↦ Finset.range (N - s)) with hB'def
  have memB' : ∀ β : Fin d → ℕ, β ∈ B' ↔ ∀ i, β i < N - s := by
    intro β
    simp [hB'def]
  have key : ∀ β : Fin d → ℕ, β ∈ B' →
      sym (s + ∑ i, β i) (a * orderedMonomial y β) = f * monomial (toF β) 1 := by
    intro β hβ
    have hβN : ∀ i, β i < N := fun i ↦ by
      have := (memB' β).1 hβ i
      omega
    have ha' : a * orderedMonomial y β =
        ∑ γ : B, bas.repr a γ • (bas γ * orderedMonomial y β) := by
      conv_lhs => rw [← bas.sum_repr a]
      rw [Finset.sum_mul]
      simp_rw [smul_mul_assoc]
    rw [ha', map_sum, hfdef, sym_eq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [map_smul]
    rcases lt_trichotomy (∑ i, (γ : Fin d → ℕ) i) s with hlt | heq | hgt
    · rw [(memF _ _).1 has γ hlt, zero_smul, ite_eq_right (by omega), monomial_zero, zero_mul]
    · rw [ite_eq_left heq, monomial_mul_monomial, mul_one, hbas]
      have hγβ : (γ : Fin d → ℕ) + β ∈ B := by
        rw [memB]
        intro i
        have h1 : (γ : Fin d → ℕ) i ≤ s :=
          heq ▸ Finset.single_le_sum (fun j _ ↦ Nat.zero_le ((γ : Fin d → ℕ) j))
            (Finset.mem_univ i)
        have h2 := (memB' β).1 hβ i
        simp only [Pi.add_apply]
        omega
      have hsum : ∑ i, ((γ : Fin d → ℕ) + β) i = s + ∑ i, β i := by
        simp [Finset.sum_add_distrib, heq]
      have herr := hmono γ β
      rw [heq] at herr
      have h0 := sym_zero _ _ herr
      rw [map_sub, sub_eq_zero] at h0
      rw [h0, ← hbas ⟨_, hγβ⟩, sym_bas]
      dsimp only
      rw [ite_eq_left hsum, smul_monomial, smul_eq_mul, mul_one, toF_add]
    · rw [ite_eq_right (by omega), monomial_zero, zero_mul]
      have hγmem : bas γ ∈ F (∑ i, (γ : Fin d → ℕ) i) := by
        rw [hbas]
        exact mono_mem γ ((memB γ).1 γ.2)
      have hmem : bas γ * orderedMonomial y β ∈ F (s + ∑ i, β i + 1) :=
        hanti (by omega) (hmul hγmem (mono_mem β hβN))
      rw [sym_zero _ _ hmem, smul_zero]
  have hcard : Fintype.card B' = (N - s) ^ d := by
    simp [hB'def, Fintype.card_piFinset]
  have hmain := card_le_finrank_range_of_leading (Algebra.lmul k A a) F hanti
    (fun β : B' ↦ orderedMonomial y β) (fun β ↦ s + ∑ i, (β : Fin d → ℕ) i)
    (fun β ↦ hmul has (mono_mem β fun i ↦ by have := (memB' β).1 β.2 i; omega))
    (by
      intro n c hc hsum
      have h0 := sym_zero n _ hsum
      rw [map_sum] at h0
      have hterm : ∀ β : B', sym n (c β • Algebra.lmul k A a (orderedMonomial y β)) =
          f * monomial (toF β) (c β) := by
        intro β
        by_cases hcβ : c β = 0
        · simp [hcβ]
        · rw [map_smul, ← hc β hcβ, Algebra.coe_lmul_eq_mul, LinearMap.mul_apply', key β β.2,
            ← mul_smul_comm, smul_monomial, smul_eq_mul, mul_one]
      simp_rw [hterm, ← Finset.mul_sum] at h0
      have hG := (mul_eq_zero.1 h0).resolve_left hf
      funext β
      have := congrArg (lcoeff k (toF β)) hG
      rwa [lcoeff_sum_monomial htoF, map_zero] at this)
  calc (N - t) ^ d ≤ (N - s) ^ d := Nat.pow_le_pow_left (by omega) d
    _ = Fintype.card B' := hcard.symm
    _ ≤ _ := hmain

end RankBound

end SectionConjecture
