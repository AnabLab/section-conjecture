import Mathlib.ModelTheory.Algebra.Ring.FreeCommRing
import Mathlib.ModelTheory.ElementaryMaps
import Mathlib.RingTheory.MvPolynomial.FreeCommRing
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Elementary extensions and specialization

Use one formula for a finite polynomial system with parameters in the
smaller field, then apply the Hilbert basis theorem to the relations on a
finite generating set. This is the existential step after Fact 2.2 in
Koenigsmann's proof of Proposition 2.4.
-/

namespace SectionConjecture.Standard

open FirstOrder FirstOrder.Language FirstOrder.Ring
open MvPolynomial
open scoped FirstOrder

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

/-- An elementary embedding in the ring language reflects solvability of a
finite system of polynomial equations with coefficients in the smaller field.
The coefficients are realized as free parameters of a single existential formula. -/
theorem exists_polynomial_solution_of_elementary {k E : Type} [Field k] [Field E] [Algebra k E]
    (f : k ↪ₑ[Language.ring] E) (hf : ∀ a, f a = algebraMap k E a)
    (ι : Type) [Finite ι] (S : Finset (MvPolynomial ι k)) (x : ι → E)
    (hx : ∀ p ∈ S, MvPolynomial.aeval x p = 0) :
    ∃ y : ι → k, ∀ p ∈ S, MvPolynomial.aeval y p = 0 := by
  classical
  let monoms (p : S) := (p : MvPolynomial ι k).support
  let labels : (Σ p : S, ↥(monoms p)) ⊕ ι → k ⊕ ι :=
    Sum.map (fun q ↦ (q.1 : MvPolynomial ι k).coeff q.2) id
  let term (p : S) : Language.ring.Term (k ⊕ ι) :=
    (termOfFreeCommRing (genericPolyMap monoms p)).relabel labels
  let φ : Language.ring.Formula (k ⊕ ι) := Formula.iInf fun p : S ↦ (term p).equal 0
  have hφ (M : Type) [Field M] [Algebra k M] (z : ι → M) :
      φ.Realize (Sum.elim (algebraMap k M) z) ↔ ∀ p ∈ S, MvPolynomial.aeval z p = 0 := by
    let v : k ⊕ ι → M := Sum.elim (algebraMap k M) z
    let P (p : S) := MvPolynomial.map (algebraMap k M) (p : MvPolynomial ι k)
    let P' : {q : S → MvPolynomial ι M // ∀ p : S, (q p).support ⊆ monoms p} :=
      ⟨P, fun p ↦ MvPolynomial.support_map_subset _ _⟩
    have hpoly :
        (mvPolynomialSupportLEEquiv monoms).symm ((v ∘ labels) ∘ Sum.inl) = P' := by
      apply (mvPolynomialSupportLEEquiv (R := M) monoms).injective
      rw [Equiv.apply_symm_apply]
      funext q
      exact (MvPolynomial.coeff_map (algebraMap k M) _ _).symm
    have ht (p : S) : (term p).realize v = MvPolynomial.aeval z (p : MvPolynomial ι k) := by
      dsimp only [term]
      rw [Term.realize_relabel, realize_termOfFreeCommRing, lift_genericPolyMap, hpoly]
      exact (MvPolynomial.eval_map _ _ _).trans (MvPolynomial.aeval_def _ _).symm
    change φ.Realize v ↔ _
    simp only [φ, Formula.realize_iInf, Formula.realize_equal, ht, FirstOrder.Ring.realize_zero,
      Subtype.forall]
  have hE : (φ.iExs ι).Realize (algebraMap k E : k → E) :=
    Formula.realize_iExs.mpr ⟨x, (hφ E x).mpr hx⟩
  have hf' : f ∘ (id : k → k) = (algebraMap k E : k → E) := funext hf
  have hk : (φ.iExs ι).Realize (id : k → k) :=
    (f.map_formula _ id).mp (hf'.symm ▸ hE)
  obtain ⟨y, hy⟩ := Formula.realize_iExs.mp hk
  exact ⟨y, (hφ k y).mp hy⟩

end SectionConjecture.Standard

namespace SectionConjecture.Standard

/-- Transfer of solutions to finite polynomial systems gives specializations of
finitely generated subalgebras. The evaluation kernel has finitely many
generators by Noetherianity, so one transferred solution respects all relations.
This is the algebra step in Koenigsmann, arXiv:math/0305226v1, Proposition 2.4(2). -/
theorem nonempty_adjoin_algHom_of_polynomial_transfer {k E : Type} [Field k] [Field E]
    [Algebra k E]
    (h : ∀ (ι : Type) [Finite ι] (S : Finset (MvPolynomial ι k)) (x : ι → E),
      (∀ p ∈ S, MvPolynomial.aeval x p = 0) →
        ∃ y : ι → k, ∀ p ∈ S, MvPolynomial.aeval y p = 0)
    (T : Finset E) : Nonempty (Algebra.adjoin k (↑T : Set E) →ₐ[k] k) := by
  classical
  let x : T → E := Subtype.val
  let f : MvPolynomial T k →ₐ[k] E := MvPolynomial.aeval x
  have hf : f.range = Algebra.adjoin k (T : Set E) := by
    change (MvPolynomial.aeval x).range = _
    rw [MvPolynomial.aeval_range]
    congr 1
    exact Subtype.range_coe
  obtain ⟨S, hS⟩ : (RingHom.ker f.toRingHom).FG := IsNoetherian.noetherian _
  change Ideal.span (S : Set (MvPolynomial T k)) = RingHom.ker f.toRingHom at hS
  obtain ⟨y, hy⟩ := h T S x (fun p hp =>
    RingHom.mem_ker.mp (hS ▸ Ideal.subset_span hp))
  rw [← hf]
  refine ⟨f.rangeRestrict.liftOfSurjective f.rangeRestrict_surjective (MvPolynomial.aeval y) ?_⟩
  have hk : RingHom.ker f.rangeRestrict.toRingHom = RingHom.ker f.toRingHom :=
    AlgHom.ker_rangeRestrict f
  rw [hk, ← hS, Ideal.span_le]
  exact fun p hp => RingHom.mem_ker.mpr (hy p hp)

end SectionConjecture.Standard
