import SectionConjecture.AbelianVarieties.Points
import SectionConjecture.Standard.TorsionFiniteEtale

/-!
# Finiteness of the torsion of an abelian variety

Multiplication by a positive integer on an abelian variety is an isogeny, so its kernel has
finitely many points over every field. It is used in §2 of *The Abelian Zilber–Pink
Conjecture* (24 September 2026, `02-sequences.tex`, lines 290–294): multiplication by a
positive integer does not change the dimension of a closed subset.

Torsion of an order invertible in the base field is finite because multiplication is étale
(`TorsionFiniteEtale.finite_nsmul_eq_zero`). An induction on `n` reduces the general case to
prime orders, which leaves the `p`-torsion in characteristic `p`.
-/

open SAV

namespace SectionConjecture.Standard

/-- If every prime torsion level of an abelian group is finite, so is every positive one. -/
theorem finite_nsmul_eq_zero_of_prime {G : Type*} [AddCommGroup G]
    (h : ∀ q : ℕ, q.Prime → Finite {x : G // q • x = 0}) {n : ℕ} (hn : 0 < n) :
    Finite {x : G // n • x = 0} := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases eq_or_ne n 1 with rfl | h1
    · refine Finite.of_injective (fun _ => ()) fun x y _ => Subtype.ext ?_
      have hx := x.2
      have hy := y.2
      rw [one_nsmul] at hx hy
      rw [hx, hy]
    have hq : n.minFac.Prime := Nat.minFac_prime h1
    obtain ⟨m, hnm⟩ := Nat.minFac_dvd n
    have hm : 0 < m := Nat.pos_of_mul_pos_left (hnm ▸ hn)
    have := ih m (hnm ▸ lt_mul_left hm hq.one_lt) hm
    have := h _ hq
    let s : G → G := fun y => Classical.epsilon fun z => n.minFac • z = y
    have hs (x : G) : n.minFac • s (n.minFac • x) = n.minFac • x :=
      Classical.epsilon_spec (p := fun z => n.minFac • z = n.minFac • x) ⟨x, rfl⟩
    refine Finite.of_injective
      (β := {y : G // m • y = 0} × {z : G // n.minFac • z = 0})
      (fun x => (⟨n.minFac • x.1, ?_⟩, ⟨x.1 - s (n.minFac • x.1), ?_⟩)) ?_
    · rw [smul_smul, mul_comm, ← hnm, x.2]
    · rw [smul_sub, hs, sub_self]
    · intro x y e
      simp only [Prod.mk.injEq, Subtype.mk.injEq] at e
      obtain ⟨e₁, e₂⟩ := e
      rw [e₁] at e₂
      exact Subtype.ext (sub_left_injective e₂)

/-- **Standard result.** D. Mumford, *Abelian Varieties*, §4, Application 2 (`n_A` is an
isogeny of degree `n ^ (2g)` for every `n > 0`, including `n` divisible by the
characteristic); J. S. Milne, *Abelian Varieties* (2008), Theorem 7.2. This is its case
`n = p` in characteristic `p`: the kernel of `p_A` is a finite group scheme, so its points with
values in any field extension `K` of `k` form a finite group (of order at most `p ^ dim A`,
Mumford §15). The étale argument of `TorsionFiniteEtale` does not apply, since `p_A` is
inseparable.

Searched Mathlib, TauCeti, openai/math and this repository: openai/math proves étaleness of
`n_A` only in characteristic zero (`SAV.AbVar.times_etale`), and nothing treats the `p`-torsion
in characteristic `p`. This needs further decomposition. -/
theorem finite_nsmul_char_eq_zero {k : Type} [Field k] (A : AbVar k) (K : Type) [Field K]
    [Algebra k K] (p : ℕ) [CharP k p] (hp : p.Prime) :
    Finite {x : A.Point K // p • x = 0} := by
  sorry

/-- **Standard result.** D. Mumford, *Abelian Varieties*, §4, Application 2 (`n_A` is an
isogeny of degree `n ^ (2g)`); J. S. Milne, *Abelian Varieties* (2008), Theorem 7.2.
For `n > 0`, multiplication by `n` on an abelian variety `A` over `k` is an isogeny, so it
has finite kernel. Hence the `n`-torsion of `A(K)` is finite for every field extension `K` of
`k`: it embeds in the `n`-torsion of `A` over an algebraic closure of `K`, which has at most
`n ^ (2 dim A)` points.

Prime orders suffice (`finite_nsmul_eq_zero_of_prime`). A prime invertible in `k` is handled
by `TorsionFiniteEtale.finite_nsmul_eq_zero`, the characteristic by
`finite_nsmul_char_eq_zero`. -/
theorem finite_nsmul_eq_zero {k : Type} [Field k] (A : AbVar k) (K : Type) [Field K]
    [Algebra k K] {n : ℕ} (hn : 0 < n) : Finite {x : A.Point K // n • x = 0} := by
  refine finite_nsmul_eq_zero_of_prime (fun q hq => ?_) hn
  by_cases hqk : (q : k) = 0
  · have : CharP k q := (CharP.charP_iff_prime_eq_zero hq).mpr hqk
    exact finite_nsmul_char_eq_zero A K q hq
  · exact TorsionFiniteEtale.finite_nsmul_eq_zero A K hqk

end SectionConjecture.Standard
