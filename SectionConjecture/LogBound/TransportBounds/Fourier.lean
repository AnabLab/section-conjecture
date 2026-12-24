import SectionConjecture.LogBound.IntegralFrames.Operator

/-!
# The projector and the degree bound

Section 23. The spectral sum at an odd place takes a
maximum. No factor depending on the number of labels or the
number of active monomials enters.
-/

namespace SectionConjecture.LogBound.TransportBounds

noncomputable section
open OAI.NumberTheory.Transcendence
open PadicSchanuel.LocalWeights PadicSchanuel.LocalWeights.UltrametricAbsoluteValue
open OAI.Analysis OAI.Analysis.Fourier
open Matrix LocalTaylor LocalFourier PowerSeries
open Schanuel.Presentation
open scoped Classical Kronecker
variable [UltrametricAbsoluteValue ℂ] {B : ℝ} {L J : Type}
    [Fintype L] [DecidableEq L] [Fintype J] [DecidableEq J]
    {N : ℕ} [NeZero N] {ζ : ℂ}
    (hN : ν (N : ℂ) = 1) (hζ : IsPrimitiveRoot ζ N)

omit [Fintype L] in
/-- Any permutation representation at this level has integral
matrix entries. -/
theorem perm (g : Equiv.Perm L) : EntrywiseNormBound (g.pmat ℂ) 1 := by
  refine ⟨zero_le_one, fun i j => ?_⟩
  rw [Equiv.pmat_apply]
  split <;> simp

omit [Fintype L] in
/-- A coefficient in the integral group algebra has the same
bound on the actual labels. -/
theorem integral {Γ : Type} [Group Γ] [Fintype Γ] {p : Γ →* Equiv.Perm L}
    {A : Matrix L L ℂ} (h : Coefficient p A) : EntrywiseNormBound A 1 := by
  obtain ⟨c, rfl, hc⟩ := h
  exact .sum_same _ zero_le_one fun g _ => ((perm (p g)).smul _).mono
    (by rw [mul_one]; exact hc g)

include hN hζ in
/-- The scalar estimate on frequency monomials passes unchanged
to the matrix at the given Taylor order. -/
theorem fourier (p : (J → ZMod N) → Equiv.Perm L) (w : J → ℂ⟦X⟧)
    (i : ℕ) (hb : 0 ≤ B)
    (hw : ∀ j : J → ZMod N, ν (coeff i (∏ k, w k ^ (j k).val)) ≤ B) :
    EntrywiseNormBound (atDegree i (characterMatrix ζ p w)) B := by
  rw [characterMatrix, map_sum]
  apply EntrywiseNormBound.sum_same _ hb
  intro j _
  rw [atDegree_smul]
  have h := integral (projector hN hζ (MonoidHom.id (Equiv.Perm L)) p j)
  exact (h.smul _).mono (by rw [mul_one]; exact hw j)

/-- Slope in the additive Taylor degree with a fixed offset. -/
def Rate (B : ℝ) (r : ℕ) (A : Matrix L L ℂ⟦X⟧) : Prop :=
  ∀ k, EntrywiseNormBound (atDegree k A) (B ^ (k + r))

omit [DecidableEq L] in
/-- Offsets add under convolution. The slope stays the same. -/
theorem Rate.mul {F G : Matrix L L ℂ⟦X⟧} {r t : ℕ}
    (hF : Rate B r F) (hG : Rate B t G) (hB : 0 ≤ B) : Rate B (r + t) (F * G) := by
  intro k
  rw [atDegree_mul]
  refine .sum_same _ (pow_nonneg hB _) fun j hj => ?_
  have h := Finset.mem_range.mp hj
  apply ((hF j).mul (hG (k - j))).mono
  rw [← pow_add, show j + r + (k - j + t) = k + (r + t) by omega]

end
end SectionConjecture.LogBound.TransportBounds
