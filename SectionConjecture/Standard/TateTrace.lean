import SectionConjecture.Standard.ReductiveTrace
import SectionConjecture.Standard.SmallTateEnd
import SectionConjecture.Standard.LogBracket

/-!
# The trace criterion for scalar Tate logarithms
-/

namespace SectionConjecture.Standard

noncomputable section

open TauCeti LogBound.FixedField CompactRoots
open LinearMap (trace)

variable {F : Type} [Field F] [NumberField F] (A : SAV.AbVar F)
    (ℓ : ℕ) [Fact ℓ.Prime]

/-- The trace criterion for the small Galois subgroup gives the scalar in the
rational Tate-logarithm span. -/
theorem one_mem_tateLogSpan_of_trace
    (ht : let T := TateModule ℓ (A.Point (AlgebraicClosure F))
      let φ := Module.End.baseChangeHom ℤ_[ℓ] ℚ_[ℓ] T
      let ρ (γ : smallTateSubgroup A ℓ) :=
        linear A (AlgebraicClosure F) ℓ (A.map γ.val.toAlgHom)
      ∀ f : Module.End ℚ_[ℓ] (V A (AlgebraicClosure F) ℓ),
        (∀ γ, ρ γ * f = f * ρ γ) →
        (∀ (γ : smallTateSubgroup A ℓ) (L : Module.End ℤ_[ℓ] T),
          (∀ k : ℕ, Cong (ℓ ^ (2 * k + 1)) (1 + ℓ ^ k • L)
            (integralTateRep A ℓ γ.val ^ (ℓ ^ k))) → trace ℚ_[ℓ] _ (f * φ L) = 0) →
        trace ℚ_[ℓ] _ f = 0) :
    1 ∈ tateLogSpan A ℓ := by
  let T := TateModule ℓ (A.Point (AlgebraicClosure F))
  let H := smallTateSubgroup A ℓ
  let θ : H →* Module.End ℤ_[ℓ] T := (integralTateRep A ℓ).comp H.toSubgroup.subtype
  let φ := Module.End.baseChangeHom ℤ_[ℓ] ℚ_[ℓ] T
  let ρ (γ : H) := linear A (AlgebraicClosure F) ℓ (A.map γ.val.toAlgHom)
  obtain ⟨d, hd⟩ := AV.tate_card A (AlgebraicClosure F) ℓ
  have : Module.Free ℤ_[ℓ] T := TateModule.free_of_natCard hd
  have : Module.Finite ℤ_[ℓ] T := TateModule.finite_of_natCard hd
  have hθ (γ : H) : Cong (ℓ ^ 2) 1 (θ γ) := γ.property
  have hUnique (γ : H) : ∃! L : Module.End ℤ_[ℓ] T,
      ∀ k : ℕ, Cong (ℓ ^ (2 * k + 1)) (1 + ℓ ^ k • L) (θ γ ^ (ℓ ^ k)) :=
    existsUnique_log_limit (p := ℓ) (hθ γ)
  choose L hL using fun γ ↦ (hUnique γ).exists
  let μ : H → Module.End ℚ_[ℓ] (V A (AlgebraicClosure F) ℓ) := fun γ ↦ φ (L γ)
  have h_image : φ '' logLimits ℓ θ = Set.range μ := by
    ext z
    constructor
    · rintro ⟨Y, ⟨γ, _, hY⟩, rfl⟩
      exact ⟨γ, congrArg φ ((hUnique γ).unique (hL γ) hY)⟩
    · rintro ⟨γ, rfl⟩
      exact ⟨L γ, ⟨γ, hθ γ, hL γ⟩, rfl⟩
  have h_adjoin (γ : H) : Algebra.adjoin ℚ_[ℓ] {μ γ} = Algebra.adjoin ℚ_[ℓ] {ρ γ} :=
    adjoin_log_eq_adjoin φ (hθ γ) (hL γ)
  have h_br (γ δ : H) : LieTrace.br (μ γ) (μ δ) ∈ Submodule.span ℚ_[ℓ] (Set.range μ) := by
    rw [← h_image]
    exact mul_sub_mul_mem_logSpan θ φ ⟨γ, hθ γ, hL γ⟩ ⟨δ, hθ δ, hL δ⟩
  have h_one := LieTrace.one_mem_span_of_family ρ μ h_adjoin
    (isSemisimpleModule_smallTate A ℓ) h_br (fun f hf htr ↦ ht f hf fun γ Y hY ↦ by
      have e : Y = L γ := (hUnique γ).unique hY (hL γ)
      rw [e]
      exact htr γ)
  have hspan : Submodule.span ℚ_[ℓ] (Set.range μ) ≤ tateLogSpan A ℓ := by
    refine Submodule.span_le.mpr ?_
    rintro z ⟨γ, rfl⟩
    exact Submodule.subset_span ⟨L γ, ⟨γ.val, hθ γ, hL γ⟩, rfl⟩
  exact hspan h_one

end

end SectionConjecture.Standard
