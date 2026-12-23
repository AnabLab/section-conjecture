import SectionConjecture.LogBound.Active.Size

/-!
# Realizing marker exponents on the binary grid

Section 14, length conventions. The two bounds on the moving frame
come from the two signs of the marker exponent.
-/

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds
open Nonstandard Grid PadCalculus ValuedLattice Availability
open FlagInterpolation hiding ht Maps

namespace SectionConjecture.LogBound.Active

noncomputable section

variable [M : World] [Arith M] [BandRules M]
variable {k : ★ ℝ}
variable {ι : Type} [DecidableEq ι] [Fintype ι]
variable {P : ℕ}

/-- The binary change of gauge and its exact inverse. -/
def dyadic (n : ι → ★ ℤ) : GL ι (★ ℝ) where
  val := Matrix.diagonal (fun i => (twoRaised (n i)).val)
  inv := Matrix.diagonal (fun i => (twoRaised (n i))⁻¹.val)
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal]
    simp
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal]
    simp

/-- The binary levels represent prescribed real marker exponents in
the quotient by infinitesimals. The same change of gauge works for
both flags, whatever their positions. -/
theorem place (hk : Huge k) {w : ι → ℝ} (hw : ∀ i, |w i| ≤ P) :
    ∃ n : ι → ★ ℤ, (∀ i, level (sLog k) (n i) = realEmbed (-w i)) ∧
      Both (Cost k P) (dyadic n) := by
  have : Giant k := ⟨hk⟩
  have h (i : ι) : ∃ n : ★ ℤ, level (sLog k) n = realEmbed (-w i) := by
    obtain ⟨z, hz⟩ := exists_level hk.log (realEmbed (-w i))
    rw [trim_of_limited (Limited.map_real realEmbed _), st_map_real] at hz
    exact ⟨z, hz⟩
  choose n hn using h
  refine ⟨n, hn, ?_, ?_⟩
  · apply MaxEntry.diagonal
    intro i
    apply (lg_cost hk (twoRaised (n i)).ne_zero _).mpr
    rw [← level_lg, hn]
    exact realEmbed.monotone' (abs_le'.mp (hw i)).2
  · apply MaxEntry.diagonal
    intro i
    apply (lg_cost hk (twoRaised (n i))⁻¹.ne_zero _).mpr
    rw [Units.val_inv_eq_inv_val, lg_inv, ← level_lg, hn, map_neg, neg_neg]
    exact realEmbed.monotone' (abs_le'.mp (hw i)).1

theorem assign (hk : Huge k) {w : ι → ℝ} (hw : ∀ i, |w i| ≤ P)
    {F G : Tape (★ ℂ) ι} (hF : Fits P F) (hG : Fits P G) :
    ∃ X : Case ι, X.F = F ∧ X.G = G ∧ Markers k X w ∧ X.Costs k P := by
  obtain ⟨n, hn, cost⟩ := place hk hw
  exact ⟨⟨F, G, dyadic n⟩, rfl, rfl, ⟨n, rfl, hn⟩, hF, hG, cost⟩

end

end SectionConjecture.LogBound.Active
