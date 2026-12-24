import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Isotropic submodules of half rank are their own annihilators up to torsion

Let `B : M × M → R` be a bilinear map on a finite module over a domain whose left kernel is
torsion. A submodule `K` with `B(K, K) = 0` and `rank M ≤ 2 rank K` is its own left annihilator up
to torsion: if `B(x, K) = 0`, then `a • x ∈ K` for some `a ≠ 0`
(`exists_smul_mem_of_forall_apply_eq_zero`). This is the linear algebra that turns isotropy, local
Tate duality and a rank count into the self-annihilation of the Kummer image
(`Standard/TateDuality.lean`).
-/

open Module Submodule

namespace SectionConjecture.Standard

variable {R M : Type*} [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M]

/-- A linearly independent family of `finrank R Q` elements of a finite module `Q` over a domain
is maximal: every element has a nonzero multiple in its span. -/
theorem exists_smul_mem_span_of_linearIndependent [Module.Finite R M]
    {u : Fin (finrank R M) → M} (hu : LinearIndependent R u) (z : M) :
    ∃ c : R, c ≠ 0 ∧ c • z ∈ span R (Set.range u) := by
  by_contra! h
  have := (LinearIndependent.finCons' z u hu fun c y hy hc ↦ by
    by_contra hc0
    exact h c hc0 (by rw [eq_neg_of_add_eq_zero_left hc]; exact neg_mem hy)).fintype_card_le_finrank
  simp at this

/-- **An isotropic submodule of half rank is its own annihilator up to torsion.** Let
`B : M × M → R` be bilinear on a finite module over a domain, with torsion left kernel, and let
`K ≤ M` be isotropic with `rank M ≤ 2 rank K`. If `B(x, K) = 0`, then `a • x ∈ K` for some
`a ≠ 0`. -/
theorem exists_smul_mem_of_forall_apply_eq_zero [Module.Finite R M]
    (B : M →ₗ[R] M →ₗ[R] R) (K : Submodule R M)
    (hB : ∀ x, (∀ y, B x y = 0) → ∃ a : R, a ≠ 0 ∧ a • x = 0)
    (hK : ∀ a ∈ K, ∀ b ∈ K, B a b = 0) (hrank : finrank R M ≤ 2 * finrank R K)
    {x : M} (hx : ∀ k ∈ K, B x k = 0) :
    ∃ a : R, a ≠ 0 ∧ a • x ∈ K := by
  have hq := K.finrank_quotient_add_finrank
  obtain ⟨u, hu⟩ := exists_linearIndependent_of_le_finrank (le_refl (finrank R (M ⧸ K)))
  choose v hv using fun j ↦ K.mkQ_surjective (u j)
  -- an element orthogonal to `K` and to the lifts `v j` is orthogonal to everything
  have key : ∀ y, (∀ k ∈ K, B y k = 0) → (∀ j, B y (v j) = 0) →
      ∃ a : R, a ≠ 0 ∧ a • y = 0 := by
    intro y hyK hyv
    refine hB y fun z ↦ ?_
    obtain ⟨c, hc0, hc⟩ := exists_smul_mem_span_of_linearIndependent hu (K.mkQ z)
    obtain ⟨d, hd⟩ := (mem_span_range_iff_exists_fun R).1 hc
    have hmem : c • z - ∑ j, d j • v j ∈ K := by
      refine (Submodule.Quotient.mk_eq_zero K).1 ?_
      change K.mkQ _ = 0
      rw [map_sub, map_smul, map_sum]
      simp_rw [map_smul, hv]
      rw [hd, sub_self]
    have h := hyK _ hmem
    simp only [map_sub, map_smul, map_sum, hyv, smul_eq_mul, mul_zero, Finset.sum_const_zero,
      sub_zero] at h
    exact (mul_eq_zero.1 h).resolve_left hc0
  by_contra! hnot
  obtain ⟨w, hw⟩ := exists_linearIndependent_of_le_finrank (le_refl (finrank R K))
  let W : Fin (finrank R K + 1) → M := Fin.cons x (K.subtype ∘ w)
  have hW : LinearIndependent R W := by
    refine LinearIndependent.finCons' x _ (hw.map' K.subtype K.ker_subtype) fun c y hy hc ↦ ?_
    by_contra hc0
    have hyK : y ∈ K := (span_le.2 (by rintro _ ⟨j, rfl⟩; exact (w j).2)) hy
    exact hnot c hc0 (by rw [eq_neg_of_add_eq_zero_left hc]; exact neg_mem hyK)
  have hWK : ∀ i, ∀ k ∈ K, B (W i) k = 0 := by
    intro i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simpa [W] using hx
    · intro k hk
      simpa [W] using hK _ (w j).2 _ hk
  let Φ : M →ₗ[R] (Fin (finrank R (M ⧸ K)) → R) := LinearMap.pi fun j ↦ B.flip (v j)
  have hind : LinearIndependent R (Φ ∘ W) := by
    rw [Fintype.linearIndependent_iff] at hW ⊢
    intro g hg
    obtain ⟨a, ha0, ha⟩ := key (∑ i, g i • W i)
      (fun k hk ↦ by simp [map_sum, hWK _ k hk])
      (fun j ↦ by simpa [Φ, map_sum] using congr_fun hg j)
    have h := hW (fun i ↦ a * g i) (by simp only [mul_smul, ← Finset.smul_sum, ha])
    exact fun i ↦ (mul_eq_zero.1 (h i)).resolve_left ha0
  have := hind.fintype_card_le_finrank
  simp only [Fintype.card_fin, finrank_fin_fun] at this
  omega

end SectionConjecture.Standard
