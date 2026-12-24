import SectionConjecture.AbelianVarieties.Represented
import SectionConjecture.Standard.IsogenyFactor

/-!
# Isogenies are invertible up to multiplication by an integer

An isogeny `α : A → Q` whose kernel is killed by `n` has an isogeny `β : Q → A` with
`β ∘ α = n_A`. It is used for the endomorphism killing an abelian subvariety in §2,
`lemma:real-calculus`, of *The Abelian Zilber–Pink Conjecture* (24 September 2026).
-/

open SAV

namespace SectionConjecture.Standard

open AV

/-- **Standard result.** Inverting an isogeny up to `n`: if `α : A → Q` is an isogeny of
abelian varieties with `Ker α ⊆ A_n`, then there is a homomorphism `β : Q → A` with
`β ∘ α = n_A`, because `α` identifies `Q` with `A / Ker α`. J. S. Milne, *Abelian
Varieties* (v2.00, 2008), Remark 8.6 (p. 36), with the existence of quotients,
Proposition 8.10 and Remark 8.12.

Stated on rational points over an algebraically closed field of characteristic zero: a
represented map that is surjective on points with kernel killed by `n` is an isogeny
(Milne, Proposition 7.1), and in characteristic zero its kernel is reduced, so the scheme
kernel lies in `A_n`. Searched Mathlib, TauCeti (`AbelianVariety.Isogeny` defines isogenies
but has no quotients or inverses), openai/math and this repository. -/
theorem exists_isogeny_inverse {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
    {A Q : AbVar k} {f : A.Point k →+ Q.Point k} (hf : Represented f)
    (hsurj : Function.Surjective f) {n : ℕ} (hn : 0 < n) (hker : ∀ x, f x = 0 → n • x = 0) :
    ∃ g : Q.Point k →+ A.Point k, Represented g ∧ ∀ x, g (f x) = n • x :=
  IsogenyFactor.exists_comp_eq_nsmul hf hsurj hker

end SectionConjecture.Standard
