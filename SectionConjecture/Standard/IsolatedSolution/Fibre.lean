import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Testing isolation on geometric solutions

To lift a solution of a square system, one needs to exclude positive-dimensional
components through the given point in the special fibre. It suffices to check
integrality of the coordinates on geometric solutions which specialize to it.
-/

namespace SectionConjecture.Standard.IsolatedSolution

open MvPolynomial

universe u

variable {R ι : Type u} [CommRing R]

/-- To check integrality of a polynomial quotient one can work with the
values of the variables in any field containing the quotient. -/
private theorem integral_quotient (J : Ideal (MvPolynomial ι R))
    {L : Type*} [Field L] [Algebra R L] (g : (MvPolynomial ι R ⧸ J) →ₐ[R] L)
    (hg : Function.Injective g) (hx : ∀ i : ι, IsIntegral R (g (Ideal.Quotient.mk J (X i)))) :
    Algebra.IsIntegral R (MvPolynomial ι R ⧸ J) := by
  let f := g.comp (Ideal.Quotient.mkₐ R J)
  constructor
  intro b
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
  apply (isIntegral_algHom_iff g hg).mp
  change IsIntegral R (f a)
  induction a using MvPolynomial.induction_on with
  | C r =>
    rw [show f (C r) = algebraMap R L r from f.commutes r]
    exact isIntegral_algebraMap
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | mul_X p i hp => rw [map_mul]; exact hp.mul (hx i)

/-- A solution is isolated if every geometric solution in its special fibre
specializing to it has coordinates integral over the base. The nonvanishing
hypothesis permits restricting to any open neighbourhood of the solution. -/
theorem isolated_of_integral {κ : Type*} (p : Ideal R) [p.IsMaximal] (c : ι → R)
    (F : κ → MvPolynomial ι R)
    (h : ∀ (L : Type u) [Field L] [IsAlgClosed L] [Algebra R L],
      RingHom.ker (algebraMap R L) = p → ∀ y : ι → L, (∀ i, aeval y (F i) = 0) →
      (∀ a : MvPolynomial ι R, eval c a ∉ p → aeval y a ≠ 0) → ∀ i, IsIntegral R (y i))
    (J : Ideal (MvPolynomial ι R)) [hJ : J.IsPrime] (hF : ∀ i, F i ∈ J)
    (hle : J ≤ p.comap (eval c)) (hu : J.under R = p) : J = p.comap (eval c) := by
  let B := MvPolynomial ι R ⧸ J
  let L := AlgebraicClosure (FractionRing B)
  let g := IsScalarTower.toAlgHom R B L
  have hg : Function.Injective g :=
    (algebraMap (FractionRing B) L).injective.comp (IsFractionRing.injective B (FractionRing B))
  let f := g.comp (Ideal.Quotient.mkₐ R J)
  have hf (a : MvPolynomial ι R) : f a = 0 ↔ a ∈ J := by
    change g (Ideal.Quotient.mk J a) = 0 ↔ _
    rw [← map_zero g, hg.eq_iff, Ideal.Quotient.eq_zero_iff_mem]
  have hk : RingHom.ker (algebraMap R L) = p := by
    rw [← hu]
    ext r
    rw [RingHom.mem_ker, ← f.commutes, hf]
    rfl
  have hx := h L hk (f ∘ X) (fun i ↦ by rw [← aeval_unique f]; exact (hf _).mpr (hF i))
    (fun a ha ↦ by rw [← aeval_unique f]; exact fun he ↦ ha (hle ((hf _).mp he)))
  have : Algebra.IsIntegral R B := integral_quotient J g hg hx
  have hbot : (⊥ : Ideal B).under (MvPolynomial ι R) = J := by
    change Ideal.comap (Ideal.Quotient.mk J) ⊥ = J
    rw [← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
  have : (⊥ : Ideal B).IsMaximal :=
    Ideal.isMaximal_of_isIntegral_of_isMaximal_under (R := R) _ (by
      rw [← Ideal.under_under (A := R) (B := MvPolynomial ι R), hbot, hu]
      infer_instance)
  have hm : J.IsMaximal := hbot ▸
    Ideal.comap_isMaximal_of_surjective (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
      (K := ⊥)
  exact hm.eq_of_le Ideal.IsPrime.ne_top' hle

end SectionConjecture.Standard.IsolatedSolution
