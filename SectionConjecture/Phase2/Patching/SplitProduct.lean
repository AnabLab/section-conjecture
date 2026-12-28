import SectionConjecture.Phase2.Patching.Transfer
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import Mathlib.RingTheory.TensorProduct.Pi

/-!
# Split covers of a disjoint union

A finite flat algebra of constant rank that splits completely over each of finitely many rings
splits over their product. In the gluing step of §3 (`prop:patching`) of *The p-adic section
conjecture* (6 October 2026) the rings are the affinoid algebras of the circles in the overlap.
-/

namespace SectionConjecture.Phase2

open scoped TensorProduct

variable {R S : Type} [CommRing R] [IsDomain R] [CommRing S] [Algebra R S] [Module.Finite R S]
  [Module.Flat R S]

/-- The generic rank is the rank of every base change. -/
theorem rank_baseChange (A : Type) [CommRing A] [Algebra R A] (p : PrimeSpectrum A) :
    Module.rankAtStalk (R := A) (A ⊗[R] S) p = Module.rankAtStalk (R := R) S ⊥ := by
  rw [Module.rankAtStalk_baseChange]
  exact (Module.rankAtStalk_eq_of_le_of_finite_of_flat S bot_le).symm

/-- A finite flat algebra containing the base domain stays nonzero after base change to a nonzero
ring. -/
theorem nontrivial_baseChange (hi : Function.Injective (algebraMap R S)) (A : Type) [CommRing A]
    [Algebra R A] [Nontrivial A] : Nontrivial (A ⊗[R] S) := by
  obtain ⟨p⟩ : Nonempty (PrimeSpectrum A) := inferInstance
  refine Module.nontrivial_of_rankAtStalk_pos (R := A) ?_
  refine Pi.lt_def.mpr ⟨fun _ ↦ Nat.zero_le _, p, ?_⟩
  rw [rank_baseChange, Pi.zero_apply]
  rw [Module.rankAtStalk_pos_iff_mem_support, Module.mem_support_iff_exists_annihilator]
  refine ⟨1, fun r hr ↦ ?_⟩
  have h : r • (1 : S) = 0 := (Submodule.mem_annihilator_span_singleton _ _).mp hr
  rw [Algebra.smul_def, mul_one, map_eq_zero_iff _ hi] at h
  rw [h]
  exact zero_mem _

/-- A complete splitting has the generic rank as its number of sheets. -/
theorem exists_split_fin (A : Type) [CommRing A] [Algebra R A] {ι : Type} [Finite ι]
    (e : A ⊗[R] S ≃ₐ[A] (ι → A)) :
    Nonempty (A ⊗[R] S ≃ₐ[A] (Fin (Module.rankAtStalk (R := R) S ⊥) → A)) := by
  have := Fintype.ofFinite ι
  rcases subsingleton_or_nontrivial A with hA | hA
  · have : Subsingleton (A ⊗[R] S) := e.toEquiv.subsingleton
    let : Unique (A ⊗[R] S) := uniqueOfSubsingleton 0
    let : Unique (Fin (Module.rankAtStalk (R := R) S ⊥) → A) := uniqueOfSubsingleton 0
    exact ⟨AlgEquiv.ofRingEquiv (f := RingEquiv.ofUnique) fun _ ↦ Subsingleton.elim _ _⟩
  · obtain ⟨p⟩ : Nonempty (PrimeSpectrum A) := inferInstance
    have h : Fintype.card ι = Module.rankAtStalk (R := R) S ⊥ := by
      rw [← rank_baseChange A p, Module.rankAtStalk_eq_of_equiv e.toLinearEquiv,
        Module.rankAtStalk_eq_finrank_of_free]
      simp
    exact ⟨e.trans (AlgEquiv.piCongrLeft A (fun _ ↦ A) (Fintype.equivFinOfCardEq h))⟩

/-- A splitting over each factor gives a splitting over a finite product. -/
theorem exists_split_pi {β : Type} [Finite β] (A : β → Type) [∀ Q, CommRing (A Q)]
    [∀ Q, Algebra R (A Q)]
    (h : ∀ Q, ∃ ι : Type, Finite ι ∧ Nonempty (A Q ⊗[R] S ≃ₐ[A Q] (ι → A Q))) :
    Nonempty ((∀ Q, A Q) ⊗[R] S ≃ₐ[∀ Q, A Q]
      (Fin (Module.rankAtStalk (R := R) S ⊥) → ∀ Q, A Q)) := by
  classical
  have := Fintype.ofFinite β
  have h' (Q) : Nonempty (A Q ⊗[R] S ≃ₐ[A Q] (Fin (Module.rankAtStalk (R := R) S ⊥) → A Q)) := by
    obtain ⟨ι, _, ⟨e⟩⟩ := h Q
    exact exists_split_fin (A Q) e
  let e (Q) := (h' Q).some
  let E : (∀ Q, A Q) ⊗[R] S ≃ₐ[R] ∀ Q, A Q ⊗[R] S :=
    (Algebra.TensorProduct.comm R _ _).trans ((Algebra.TensorProduct.piRight R R S A).trans
      (AlgEquiv.piCongrRight fun Q ↦ Algebra.TensorProduct.comm R S (A Q)))
  let F : (∀ Q, A Q ⊗[R] S) ≃+* (∀ Q, Fin (Module.rankAtStalk (R := R) S ⊥) → A Q) :=
    RingEquiv.piCongrRight fun Q ↦ (e Q).toRingEquiv
  let G : (∀ Q, Fin (Module.rankAtStalk (R := R) S ⊥) → A Q) ≃+*
      (Fin (Module.rankAtStalk (R := R) S ⊥) → ∀ Q, A Q) :=
    { Equiv.piComm _ with
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  refine ⟨AlgEquiv.ofRingEquiv (f := (E.toRingEquiv.trans F).trans G) fun a ↦ ?_⟩
  ext i Q
  change e Q (a Q ⊗ₜ 1) i = a Q
  have := congrFun ((e Q).commutes (a Q)) i
  exact this

end SectionConjecture.Phase2
