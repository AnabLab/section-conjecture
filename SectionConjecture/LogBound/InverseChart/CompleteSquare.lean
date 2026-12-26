import Mathlib.RingTheory.AdicCompletion.Completeness

/-!
# Lifting first-order coordinates

Trperiod 779–795. Keep both the constant and the linear term
when applying formal smoothness to the completed local ring.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.InverseChart

variable {R : Type} [CommRing R] (I : Ideal R)

/-- Squaring the ideal leaves the adic completion unchanged. -/
theorem complete_square [IsAdicComplete I R] : IsAdicComplete (I ^ 2) R where
  haus' x h := by
    apply IsHausdorff.haus' (I := I) x
    intro n
    refine SModEq.mono (Submodule.pow_smul_top_le I R (show n ≤ 2 * n by omega)) ?_
    rw [pow_mul]
    exact h n
  prec' f hf := by
    have h : ∀ {m n}, m ≤ n → f m ≡ f n [SMOD (I ^ m • ⊤ : Submodule R R)] := by
      intro m n hmn
      refine SModEq.mono (Submodule.pow_smul_top_le I R (show m ≤ 2 * m by omega)) ?_
      rw [pow_mul]
      exact hf hmn
    obtain ⟨L, hL⟩ := IsPrecomplete.prec' (I := I) f h
    refine ⟨L, fun n => (hf (show n ≤ 2 * n by omega)).trans ?_⟩
    rw [← pow_mul]
    exact hL (2 * n)

end SectionConjecture.LogBound.InverseChart
