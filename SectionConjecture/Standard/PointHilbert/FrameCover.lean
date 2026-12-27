import Mathlib.RingTheory.FiniteType
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Group.Pointwise.Set.Finite

/-!
# Finitely many frames suffice

Let `A` be an algebra of finite type over `R`. There is a finite subset of `A` that contains a
basis of every quotient algebra of dimension `g` of `A ⊗ K`, for every field `K` over `R`
(`PointHilbert.exists_finite_basis`): the products of at most `g` generators.
-/

noncomputable section

open Module
open scoped Pointwise

namespace SectionConjecture.PointHilbert

/-- In an algebra of dimension `g`, the products of `g` elements of a generating subspace that
contains `1` span. -/
lemma pow_finrank_eq_top {K C : Type*} [Field K] [CommRing C] [Algebra K C] [FiniteDimensional K C]
    (M : Submodule K C) (h1 : (1 : C) ∈ M) (hM : Algebra.adjoin K (M : Set C) = ⊤) :
    M ^ finrank K C = ⊤ := by
  have mono (n : ℕ) : M ^ n ≤ M ^ (n + 1) := by
    intro x hx
    rw [pow_succ]
    simpa using Submodule.mul_mem_mul hx h1
  have key (n : ℕ) : n ≤ finrank K ↥(M ^ n) ∨ M ^ n = M ^ (n + 1) := by
    induction n with
    | zero => exact .inl (Nat.zero_le _)
    | succ n ih =>
      by_cases h : M ^ n = M ^ (n + 1)
      · right
        conv_lhs => rw [pow_succ, h]
        rw [← pow_succ]
      · left
        exact (Nat.succ_le_succ (ih.resolve_right h)).trans
          (Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (mono n) h))
  rcases key (finrank K C) with h | h
  · exact Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) h)
  · set N := M ^ finrank K C with hN
    have hNM : N * M = N := by rw [hN, ← pow_succ, ← h]
    have h1N : (1 : C) ∈ N := by simpa using Submodule.pow_mem_pow M h1 (finrank K C)
    have hmul (x : C) : ∀ y ∈ N, y * x ∈ N := by
      have hx : x ∈ Algebra.adjoin K (M : Set C) := hM ▸ Algebra.mem_top
      induction hx using Algebra.adjoin_induction with
      | mem x hx => exact fun y hy ↦ hNM ▸ Submodule.mul_mem_mul hy hx
      | algebraMap r =>
        intro y hy
        rw [mul_comm, ← Algebra.smul_def]
        exact N.smul_mem r hy
      | add x x' _ _ h h' => exact fun y hy ↦ mul_add y x x' ▸ N.add_mem (h y hy) (h' y hy)
      | mul x x' _ _ h h' => exact fun y hy ↦ mul_assoc y x x' ▸ h' _ (h y hy)
    rw [eq_top_iff]
    rintro x -
    simpa using hmul x 1 h1N

/-- **Finitely many frames suffice.** -/
theorem exists_finite_basis (R A : Type) [CommRing R] [CommRing A] [Algebra R A]
    [Algebra.FiniteType R A] (g : ℕ) : ∃ E : Set A, E.Finite ∧
      ∀ {K C : Type} [Field K] [CommRing C] [Algebra R K] [Algebra K C] [Module.Finite K C]
        (α : A →+* C), (∀ r, α (algebraMap R A r) = algebraMap K C (algebraMap R K r)) →
        Submodule.span K (Set.range α) = ⊤ → finrank K C = g →
        ∃ (b : Fin g → A) (e : Module.Basis (Fin g) K C), (∀ k, b k ∈ E) ∧ ∀ k, e k = α (b k) := by
  classical
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := R) (A := A)
  let G : Set A := insert 1 (s : Set A)
  have hG : G.Finite := s.finite_toSet.insert 1
  have hGn (n : ℕ) : (G ^ n).Finite := by
    induction n with
    | zero => rw [pow_zero]; exact Set.finite_one
    | succ n ih => rw [pow_succ]; exact ih.mul hG
  refine ⟨G ^ g, hGn g, fun {K C} _ _ _ _ _ α hα hsp hg ↦ ?_⟩
  let M : Submodule K C := Submodule.span K (α '' G)
  have hMadj : Algebra.adjoin K (M : Set C) = ⊤ := by
    let D := Algebra.adjoin K (M : Set C)
    have hD (a : A) : α a ∈ D := by
      have ha : a ∈ Algebra.adjoin R (s : Set A) := hs ▸ Algebra.mem_top
      induction ha using Algebra.adjoin_induction with
      | mem x hx =>
        exact Algebra.subset_adjoin (Submodule.subset_span ⟨x, Set.mem_insert_of_mem _ hx, rfl⟩)
      | algebraMap r => exact hα r ▸ D.algebraMap_mem _
      | add x y _ _ hx hy => exact map_add α x y ▸ D.add_mem hx hy
      | mul x y _ _ hx hy => exact map_mul α x y ▸ D.mul_mem hx hy
    rw [eq_top_iff]
    rintro x -
    have hx : x ∈ Submodule.span K (Set.range α) := hsp ▸ Submodule.mem_top
    exact (Submodule.span_le (p := Subalgebra.toSubmodule D)).mpr
      (by rintro _ ⟨a, rfl⟩; exact hD a) hx
  have htop := pow_finrank_eq_top M (Submodule.subset_span ⟨1, Set.mem_insert _ _, map_one α⟩) hMadj
  rw [hg, Submodule.span_pow, ← Set.image_pow] at htop
  obtain ⟨t, ht, hspan, hli⟩ := exists_linearIndependent K (α '' (G ^ g))
  let e₀ : Module.Basis t K C := .mk hli (by rw [Subtype.range_coe, hspan, htop])
  have : Finite t := Module.Finite.finite_basis e₀
  have : Fintype t := Fintype.ofFinite _
  let ε : t ≃ Fin g := (Fintype.equivFinOfCardEq (by
    rw [← hg, Module.finrank_eq_card_basis e₀]))
  choose b hb hbα using fun k : Fin g ↦ ht (ε.symm k).2
  exact ⟨b, e₀.reindex ε, hb, fun k ↦ by simp [e₀, hbα]⟩

end SectionConjecture.PointHilbert
