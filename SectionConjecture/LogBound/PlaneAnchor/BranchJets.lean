import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Ideal.Maps

/-!
# Recovering closed fibres and first jets from the normalized branches
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.Adjoint

/-- Let M be the extension to T of the plane point ideal m. A finite
list of distinct closed points describes the set-theoretic fibre.
If first-order readings on all branches can be prescribed at once,
M cuts out exactly that reduced fibre, and all the jets modulo M²
are already represented on the plane. -/
theorem branch_jets {A T ι : Type} [CommRing A] [CommRing T] [Algebra A T]
    [IsNoetherianRing T] [Fintype ι] (m : Ideal A)
    (q : ι → Ideal T) (maximal : ∀ i, (q i).IsMaximal) (distinct : Function.Injective q)
    (all : ∀ J : Ideal T, J.IsMaximal →
      (Ideal.map (algebraMap A T) m ≤ J ↔ J ∈ Set.range q))
    (jets : ∀ t : T, (∀ i, t ∈ q i) →
      ∃ a ∈ m, ∀ i, t - algebraMap A T a ∈ q i ^ 2) :
    let M := Ideal.map (algebraMap A T) m
    M = (⨅ i, q i) ∧ ∀ t ∈ M, ∃ a ∈ m, t - algebraMap A T a ∈ M ^ 2 := by
  intro M
  -- `M` lies in every `q i`, hence in their intersection.
  have hMJ : M ≤ ⨅ i, q i := le_iInf fun i => (all (q i) (maximal i)).2 ⟨i, rfl⟩
  -- Every maximal ideal containing `M` is some `q i`, so the intersection lies in
  -- the Jacobson radical of `M`.
  have hjac : (⨅ i, q i) ≤ M.jacobson := by
    refine le_sInf fun P hP => ?_
    obtain ⟨hMP, hP⟩ := hP
    obtain ⟨i, rfl⟩ := (all P hP).1 hMP
    exact iInf_le q i
  -- Distinct maximal ideals are comaximal, so the intersection of the squares is the
  -- square of the intersection.
  have hcop (n : ℕ) (i j : ι) (hij : i ≠ j) : IsCoprime (q i ^ n) (q j ^ n) :=
    Ideal.isCoprime_iff_sup_eq.2 (Ideal.pow_sup_pow_eq_top
      ((maximal i).coprime_of_ne (maximal j) (distinct.ne hij)))
  have hsq : (⨅ i, q i ^ 2) = (⨅ i, q i) ^ 2 := by
    have h1 := Ideal.prod_eq_iInf_of_pairwise_isCoprime (s := Finset.univ)
      (J := fun i => q i ^ 1) fun i _ j _ => hcop 1 i j
    have h2 := Ideal.prod_eq_iInf_of_pairwise_isCoprime (s := Finset.univ)
      (J := fun i => q i ^ 2) fun i _ j _ => hcop 2 i j
    simp only [pow_one, Finset.mem_univ, iInf_pos, Finset.prod_pow] at h1 h2
    rw [← h2, h1]
  -- The jets hypothesis says that the intersection lies in `M` plus its own square.
  have hNN : (⨅ i, q i) ≤ M ⊔ (⨅ i, q i) • (⨅ i, q i) := by
    intro t ht
    obtain ⟨a, ha, hta⟩ := jets t ((Submodule.mem_iInf q).1 ht)
    have h2 : t - algebraMap A T a ∈ (⨅ i, q i) • (⨅ i, q i) := by
      rw [Ideal.smul_eq_mul, ← sq, ← hsq]
      exact (Submodule.mem_iInf _).2 hta
    have := Submodule.add_mem_sup (Ideal.mem_map_of_mem (algebraMap A T) ha) h2
    rwa [add_sub_cancel] at this
  -- Nakayama's lemma.
  have key := Submodule.sup_eq_sup_smul_of_le_smul_of_le_jacobson
    (IsNoetherian.noetherian _) hjac hNN
  rw [sup_eq_right.2 hMJ, Ideal.smul_eq_mul, Ideal.sup_mul_right_self] at key
  refine ⟨key.symm, fun t ht => ?_⟩
  obtain ⟨a, ha, hta⟩ := jets t ((Submodule.mem_iInf q).1 (hMJ ht))
  refine ⟨a, ha, ?_⟩
  rw [← key, ← hsq]
  exact (Submodule.mem_iInf _).2 hta

end SectionConjecture.LogBound.PlaneAnchor.Adjoint
