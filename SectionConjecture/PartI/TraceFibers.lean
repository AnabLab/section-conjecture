import Mathlib.FieldTheory.PrimitiveElement

/-!
# Partitioning a trace after extending the base field

In the descent step of Lemma 2.2 (draft §2, `intnorms.tex` l.200–219), the
contribution of the orbit of `σ` is a trace from `Eσ(L)` to `E`. We index these
orbits by the minimal polynomial over `E` of the image of a primitive element.
-/

namespace SectionConjecture.PartI

open IntermediateField

/-- Lemma 2.2 (draft §2, `intnorms.tex` l.201–217). To put the sum over all
`k`-embeddings of `L` into `Ω` in `S`, it suffices for each `ι : L →ₐ[k] M`
with `M/E` finite in `Ω` to sum over the `E`-embeddings of `M` and obtain
an element of `S`. -/
theorem sum_embeddings_mem {k L : Type*} (E : Type*) {Ω A : Type*}
    [Field k] [CharZero k] [Field L] [Field E] [Field Ω]
    [Algebra k L] [FiniteDimensional k L] [Algebra k E] [Algebra k Ω]
    [Algebra E Ω] [IsScalarTower k E Ω] [AddCommGroup A]
    (S : AddSubgroup A) (f : (L →ₐ[k] Ω) → A)
    (h : ∀ (M : IntermediateField E Ω) [FiniteDimensional E M] (ι : L →ₐ[k] M),
      (∑ τ : M →ₐ[E] Ω, f ((τ.restrictScalars k).comp ι)) ∈ S) :
    (∑ σ : L →ₐ[k] Ω, f σ) ∈ S := by
  classical
  let b := Field.powerBasisOfFiniteOfSeparable k L
  let q (σ : L →ₐ[k] Ω) := minpoly E (σ b.gen)
  rw [← Finset.sum_fiberwise_of_maps_to (fun _ ↦ Finset.mem_image_of_mem q) f]
  refine S.sum_mem fun g hg ↦ ?_
  obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hg
  -- Restrict σ to the field generated over E by the image of the generator.
  let M := E⟮σ b.gen⟯
  have hx : IsIntegral E (σ b.gen) := (b.isIntegral_gen.map σ).tower_top
  have : FiniteDimensional E M := adjoin.finiteDimensional hx
  have hM : (⊤ : Subalgebra k L) ≤ (M.toSubalgebra.restrictScalars k).comap σ := by
    rw [← b.adjoin_gen_eq_top]
    exact Algebra.adjoin_singleton_le (mem_adjoin_simple_self E (σ b.gen))
  let ι : L →ₐ[k] M := σ.codRestrict (M.toSubalgebra.restrictScalars k)
    fun _ ↦ hM Algebra.mem_top
  -- Composition with ι identifies the E-embeddings of M with this fiber.
  have hsum : (∑ τ : M →ₐ[E] Ω, f ((τ.restrictScalars k).comp ι)) =
      ∑ ρ : L →ₐ[k] Ω with q ρ = q σ, f ρ := by
    refine Finset.sum_bij (fun τ _ ↦ (τ.restrictScalars k).comp ι) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro τ _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (minpoly.algHom_eq τ τ.injective (ι b.gen)).trans (minpoly_gen E (σ b.gen))⟩
    · intro τ _ τ' _ heq
      exact (adjoin.powerBasis hx).algHom_ext (AlgHom.congr_fun heq b.gen)
    · intro ρ hρ
      have heq : minpoly E (σ b.gen) = minpoly E (ρ b.gen) :=
        (Finset.mem_filter.mp hρ).2.symm
      let e := minpoly.algEquiv hx.isAlgebraic heq
      refine ⟨E⟮ρ b.gen⟯.val.comp e.toAlgHom, Finset.mem_univ _, b.algHom_ext ?_⟩
      exact congrArg E⟮ρ b.gen⟯.val (minpoly.algEquiv_apply hx.isAlgebraic heq)
  rw [← hsum]
  exact h M ι

end SectionConjecture.PartI
