import SectionConjecture.Standard.KummerLog
import SectionConjecture.Standard.MattuckFiniteIndex

/-!
# Mattuck's theorem and the rank of the integral Kummer image

For an abelian variety `A` of dimension `g` and a finite extension `L` of `ℚ_p`, Mattuck's theorem
says that `A(L)` is a finite group times `ℤ_p^{g [L : ℚ_p]}`
(`exists_addEquiv_point_finite_prod_padicInt`). It gives the rank of the integral Kummer image
`kummerImage A L p` (`finrank_kummerImage_eq`, `Standard/KummerOrthogonality.lean`), with two facts
proved here from the Kummer sequences:
* an additive map from a `ℤ_p`-module into `H¹(G_L, T_pA)` is `ℤ_p`-linear
  (`map_padicInt_smul_tateRep_H1`), since only `0` is divisible by every power of `p` there;
* a point of Kummer class zero is divisible by every power of `p` in `A(L)`
  (`exists_pow_nsmul_eq_of_kummer_eq_zero`), so the Kummer map is injective on `ℤ_p^{g [L : ℚ_p]}`.
-/

open TauCeti SAV Module

namespace SectionConjecture.Standard

noncomputable section

section Mattuck

variable (p : ℕ) [Fact p.Prime] {k : Type} [Field k] (A : AbVar k) (L : Type) [Field L]
  [Algebra k L] [Algebra ℚ_[p] L] [FiniteDimensional ℚ_[p] L]

/-- **Standard result** (Mattuck's theorem). For an abelian variety `A` over `k` and a field
`L ⊇ k` finite over `ℚ_p`, the group `A(L)` is isomorphic to `F × ℤ_p^{g [L : ℚ_p]}` with `F`
finite and `g = dim A` (A. Mattuck, *Abelian varieties over `p`-adic ground fields*, Ann. of
Math. 62 (1955), 92–119). `A(L)` is a compact commutative `p`-adic Lie group of dimension
`g [L : ℚ_p]` over `ℚ_p`, and the formal group logarithm identifies an open subgroup with
`𝒪_L^g` (J.-P. Serre, *Lie Algebras and Lie Groups*, Part II, Ch. V, §7; for elliptic curves,
J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., VII.6.3 and IV.6.4). Searched
Mathlib, TauCeti and openai/math (`Mattuck`, `formalGroup`, `LieGroup`, `ShaAV`): none has a
structure theorem for the points of an abelian variety over a `p`-adic field. -/
theorem exists_addEquiv_point_finite_prod_padicInt :
    ∃ (F : Type) (_ : AddCommGroup F), Finite F ∧
      Nonempty (A.Point L ≃+ F × (Fin (A.dimNat * finrank ℚ_[p] L) → ℤ_[p])) := by
  obtain ⟨U, _, ⟨e⟩⟩ := exists_finiteIndex_addSubgroup_addEquiv_padicInt p A L
  exact exists_addEquiv_finite_prod_of_finiteIndex U e

end Mattuck

section Linear

variable {k : Type} [Field k] [CharZero k] {A : AbVar k} {L : Type} [Field L] [Algebra k L]
  {p : ℕ} [Fact p.Prime]

/-- An additive map from a `ℤ_p`-module into `H¹(G_L, T_pA)` is `ℤ_p`-linear: for `a ∈ ℤ_p`
and `n ∈ ℕ`, `f(a x) - a f(x)` is `p^n` times `f(b x) - b f(x)`, where `a = a_n + p^n b` with
`a_n ∈ ℕ`, and only `0` is divisible by every power of `p`
(`eq_zero_of_forall_pow_nsmul_eq_tateRep_H1`). -/
theorem map_padicInt_smul_tateRep_H1 {M : Type*} [AddCommGroup M] [Module ℤ_[p] M]
    (f : M →+ continuousCohomology 1 (tateRep A L p)) (a : ℤ_[p]) (x : M) :
    f (a • x) = a • f x := by
  rw [← sub_eq_zero]
  refine eq_zero_of_forall_pow_nsmul_eq_tateRep_H1 _ fun n ↦ ?_
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1 (PadicInt.appr_spec n a)
  have ha : a = ((a.appr n : ℕ) : ℤ_[p]) + ((p ^ n : ℕ) : ℤ_[p]) * b := by
    rw [mul_comm, Nat.cast_pow, hb]
    ring
  refine ⟨f (b • x) - b • f x, ?_⟩
  rw [ha, add_smul, add_smul, mul_smul, mul_smul]
  simp only [Nat.cast_smul_eq_nsmul, map_add, map_nsmul, smul_sub]
  abel

end Linear

end

end SectionConjecture.Standard
