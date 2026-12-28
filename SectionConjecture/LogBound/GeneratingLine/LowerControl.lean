import SectionConjecture.LogBound.GeneratingLine.CollapseControl
import SectionConjecture.LogBound.GeneratingLine.TwoAxesTest
import SectionConjecture.LogBound.GeneratingLine.LowerAxes

/-!
# Returning the approximating loops and their domain

Choose the smaller tolerance before the formula. One point on the
zero section witnesses that the denominator stays nonzero along each
track, even when the specified compact range is empty.
-/

set_option autoImplicit false
noncomputable section
open Polynomial

namespace SectionConjecture.LogBound.SeedEstimates.GeneratingLine.TwoAxes

variable {ι F : Type} [Fintype ι] [Field F] [Algebra F ℂ]
    (z : ι → Bool) {c v : ι → F} (hv : ∀ i, z i = true → v i = 1)
    (P : Formula (center c) (jet z v))

theorem lower_open (p : MvPolynomial ι F)
    (b : ι → ℂ) (hb : ∀ i, z i = true → b i = 0) (w : ℂ) (hw : w ≠ 0) :
    (aeval w P.D ≠ 0 ∧ chartOpen left right (test z p) (P.atPoint (up z b) w)) ↔
      aeval w (lower z hv P).D ≠ 0 ∧
      (∀ i, z i = true → (lower z hv P).atPoint b w i ≠ 0) ∧
      MvPolynomial.aeval ((lower z hv P).atPoint b w) p ≠ 0 := by
  rw [test_open]
  constructor
  · rintro ⟨hd, hl, hr, h⟩
    have hD := (lower_D z hv P b hw).mpr ⟨hd, hl, hr⟩
    rw [lower_atPoint z hv P b hb hd hD]
    exact ⟨hD, h⟩
  · rintro ⟨hD, h⟩
    obtain ⟨hd, hl, hr⟩ := (lower_D z hv P b hw).mp hD
    rw [lower_atPoint z hv P b hb hd hD] at h
    exact ⟨hd, hl, hr, h⟩

variable {J : Type}
    (γ : J → Path (algebraMap F ℂ ∘ c) (algebraMap F ℂ ∘ c))
    {K : Set (ι → ℂ)} {δ ε : ℝ}

theorem lower_shadows {x : ι → ℂ}
    (hK : ∀ b ∈ K, ∀ i, z i = true → b i = 0)
    (close : ∀ j t (y : Bool ⊕ ι → ℂ), ‖y - track γ j t‖ < δ →
      (∀ a, y (.inl a) ≠ 0) ∧ ‖collapse z y - γ j t‖ < ε)
    (shadows : Shadows P (up z '' insert x K) (track γ) δ) :
    Shadows (lower z hv P) K γ ε := by
  intro j
  obtain ⟨w, u, h₀, h₁, bound⟩ := shadows j
  refine ⟨w, u, h₀, h₁, fun t => ?_⟩
  obtain ⟨hn, hd, near⟩ := bound t
  have hw := norm_pos_iff.mp (zero_lt_one.trans_le hn)
  have aux := (close j (u t) _ (near _ ⟨x, Set.mem_insert _ _, rfl⟩)).1
  have hD := (lower_D z hv P x hw).mpr ⟨hd, aux false, aux true⟩
  refine ⟨hn, hD, fun b hb => ?_⟩
  rw [lower_atPoint z hv P b (hK b hb) hd hD]
  exact (close j (u t) _ (near _ ⟨b, Set.mem_insert_of_mem _ hb, rfl⟩)).2

end SectionConjecture.LogBound.SeedEstimates.GeneratingLine.TwoAxes
