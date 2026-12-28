import SectionConjecture.LogBound.SeedEstimates.FamilyFrames

/-!
# Rational matrices on a fixed finite numbering

The fixed ordinary coefficients have the same rational values when read
at ordinary indices after transfer. Their entry costs are limited.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates

open OAI.AlgebraicGeometry.ZilberPink Availability Nonstandard

variable {m n : ℕ}

private theorem rat_entry_star (g : Matrix (Fin m) (Fin n) ℚ) (i : Fin m) (j : Fin n) :
    ∀ᵂ M, ∀ A : ★(Matrix (Fin m) (Fin n) ℂ), ☆(A = g.map (algebraMap ℚ ℂ)) →
      ☆(A i j) = (g i j : ★ℂ) := by
  eventually M =>
  intro A hA
  have hn := ‡(intCast_star (g i j).num)
  have hd := ‡(natCast_star (g i j).den)
  rw [Rat.cast_def]
  transfer [hA, hn, hd]
  simp only [Int.cast_id, Nat.cast_id] at hn hd
  rw [hA, hn, hd]
  exact Rat.cast_def _

/-- The transferred complex matrix in the same fixed numbering is the
original rational matrix evaluated in the internal complex field. -/
theorem fin_rat_star (g : Matrix (Fin m) (Fin n) ℚ) :
    ∀ᵂ M, ∀ [IndexWorld M] (A : ★(Matrix (Fin m) (Fin n) ℂ)),
      ☆(A = g.map (algebraMap ℚ ℂ)) →
        (Matrix.of fun (i : Fin m) (j : Fin n) => ☆(A i j)) = g.map (Rat.castHom (★ℂ)) := by
  have h := Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => rat_entry_star g i j
  eventually M =>
  intro _ A hA
  exact Matrix.ext fun i j => ‡h i j A hA

end SectionConjecture.LogBound.SeedEstimates
