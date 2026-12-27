import SectionConjecture.LogBound.LocalSplitting.Substitution
import SectionConjecture.LogBound.MovingGates.DisplacementPrice

/-!
# Testing a receiver substitution at a place over the stored field

Proof-InternalSpecialization §§1, 8. The scalar slope over a number field
is an infimum. Test the majorant at an extension with small slope. The
norms of every coefficient in the substitution and in the original
marking agree with those at the actual receiver embedding.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.LocalSplitting

open OAI.NumberTheory.Transcendence Arith VolumeComparison Puiseux
open PeriodBounds HodgeBounds CompositeHeights MarkedCharts MovingGates Specialize

theorem exists_place_below {K : Type} [Field K] [NumberField K] (φ : K →+* qbar)
    (r : Airy qbar) {v : Option Nat.Primes} (σ : qbar →+* completedAt v)
    {b : ℝ} (h : r.press φ (Emb.ofCompleted v (σ.comp φ)) < b) :
    ∃ τ : qbar →+* completedAt v, r (Emb.ofCompleted v τ) < b ∧
      ∀ x ∈ Set.range φ, ‖τ x‖ = ‖σ x‖ := by
  let w := Emb.ofCompleted v (σ.comp φ)
  have h' : sInf (r.fares φ w) < b := h
  obtain ⟨_, ⟨⟨u, e⟩, ⟨hu, he⟩, rfl⟩, hl⟩ :=
    exists_lt_of_csInf_lt (r.nonempty_fares φ w) h'
  change u = v at hu
  subst u
  let o : Emb qbar := ⟨v, e⟩
  refine ⟨o.cHom, ?_, ?_⟩
  · change r (Emb.ofCompleted o.base o.cHom) < b
    rw [Emb.ofCompleted_cHom]
    exact hl
  · rintro _ ⟨x, rfl⟩
    have hx : o.abv (φ x) = w.abv x := DFunLike.congr_fun he x
    rw [← Emb.norm_cHom, ← Emb.norm_cHom] at hx
    unfold w at hx
    rw [Emb.cHom_ofCompleted] at hx
    exact hx

/-- Passing back to the actual embedding requires agreement of coefficient
norms only on the original series and the moved substitution arguments. -/
theorem RunConv.of_coeff_norm {J I K : Type} [Field K] [Fintype J] [DecidableEq J]
    [Fintype I] {s : Subst J I K} {W : Type*} [NormedField W]
    {σ τ : K →+* W} {z : I → W} {f : Puiseux J K}
    (hU : ∀ j ∈ s.moved, ∀ a, ‖τ ((s.U j).coeff a)‖ = ‖σ ((s.U j).coeff a)‖)
    (hf : ∀ i, ‖τ (f.coeff i)‖ = ‖σ (f.coeff i)‖) (h : RunConv s τ z f) :
    RunConv s σ z f := by
  have ht (j) (hj : j ∈ s.moved) (a) :
      ‖term τ z (s.U j) a‖ = ‖term σ z (s.U j) a‖ := by
    rw [term, term, norm_mul, norm_mul, hU j hj a]
  have hm : majPt s τ z = majPt s σ z := by
    funext j
    by_cases hj : j ∈ s.moved
    · simpa only [majPt, ite_eq_left hj] using tsum_congr (ht j hj)
    · simp only [majPt, ite_eq_right hj]
  refine ⟨fun j hj => ⟨(h.U j hj).regular, (h.U j hj).summable.congr (ht j hj)⟩,
    h.reg, h.maj.congr ?_⟩
  intro i
  rw [hf i, hm]

end SectionConjecture.LogBound.LocalSplitting
