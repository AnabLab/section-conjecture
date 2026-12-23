import OAI.Analysis.PermutationMatrix
import OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.MatrixNorm

/-!
# Integral group coefficients for normalized Taylor transport

Lemma 21.5 (`lem:fixD`) and [S], equations `eq:energy-gate` and
`eq:energy-reexpand` (lines 9238–9257). At one fixed index, X is
the full set of label strings, Γ acts by simultaneous translations
and shears, and Z is the mode register. The action need not be
faithful. All sums use Γ itself so their length is independent of
the number of modes.
-/

open Matrix

namespace SectionConjecture.LogBound.LocalTaylor

noncomputable section

open OAI.NumberTheory.Transcendence
open PadicSchanuel.LocalWeights PadicSchanuel.LocalWeights.UltrametricAbsoluteValue
open OAI.Analysis
open scoped Kronecker

variable {X Γ Z : Type} [DecidableEq X] [Group Γ] [Fintype Γ]

section

variable [UltrametricAbsoluteValue ℂ]

/-- A single Taylor coefficient in the integral group algebra,
represented on the strings. -/
def Coefficient (ρ : Γ →* Equiv.Perm X) (A : Matrix X X ℂ) : Prop :=
  ∃ c : Γ → ℂ, A = ∑ g, c g • (ρ g).pmat ℂ ∧ ∀ g, ν (c g) ≤ 1

/-- The expansion required in Lemma 21.4 (`lem:permfix`), using
one matrix on the modes for each element of the fixed group. -/
def Collected (ρ : Γ →* Equiv.Perm X) (A : Matrix (X × Z) (X × Z) ℂ) : Prop :=
  ∃ B : Γ → Matrix Z Z ℂ, A = ∑ g, (ρ g).pmat ℂ ⊗ₖ B g ∧
    ∀ g, EntrywiseNormBound (B g) 1

end

/-- Multiplication by a Taylor series modulo the variable to the
power n. The row is the output degree and the column the input degree. -/
def jet (n : ℕ) (F : ℕ → Matrix X X ℂ) : Matrix (X × Fin n) (X × Fin n) ℂ :=
  Matrix.of fun i j =>
    if j.2.val ≤ i.2.val then F (i.2.val - j.2.val) i.1 j.1 else 0

/-- The coefficient identity for the product of a frame and
its inverse through the last retained degree. -/
def InverseTo [Fintype X] (n : ℕ) (F G : ℕ → Matrix X X ℂ) : Prop :=
  ∀ r < n, ∑ i ∈ Finset.range (r + 1), F i * G (r - i) =
    if r = 0 then 1 else 0

/-- Send the coefficients of a polynomial of degree below n in
`(w-a)/a` to its coefficients in `(w-b)/b`. For i > j the natural
binomial coefficient vanishes. -/
def reexpand (n : ℕ) (a b : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => (j.val.choose i.val : ℂ) * ((b - a) / a) ^ (j.val - i.val) *
    (b / a) ^ i.val

variable [UltrametricAbsoluteValue ℂ]

/-- An integral operation on the modes is supported at the identity. -/
theorem Collected.modes (ρ : Γ →* Equiv.Perm X) {B : Matrix Z Z ℂ}
    (h : EntrywiseNormBound B 1) :
    Collected ρ ((1 : Matrix X X ℂ) ⊗ₖ B) := by
  classical
  refine ⟨fun g => if g = 1 then B else 0, ?_, fun g => ?_⟩
  · rw [Finset.sum_eq_single 1]
    · simp
    · intro g _ hg
      simp [hg]
    · simp
  · dsimp only
    split
    · exact h
    · exact EntrywiseNormBound.zero.mono zero_le_one

/-- Addendum Lemma 24(c) (`lem:integral`) on the transported valuation.
The endpoints 2 and 1 are both units at the receiving odd prime. -/
theorem reexpand_bound (n : ℕ) {a b : ℂ} (ha : ν a = 1) (hb : ν b = 1) :
    EntrywiseNormBound (reexpand n a b) 1 := by
  have h : ν (b - a) ≤ 1 := by
    rw [sub_eq_add_neg]
    exact (ultrametric b (-a)).trans (by rw [ν.map_neg, ha, hb, max_self])
  refine ⟨zero_le_one, fun i j => ?_⟩
  rw [reexpand, Matrix.of_apply, map_mul, map_mul, map_pow, map_pow, map_div₀, map_div₀,
    ha, hb, div_one, div_one, one_pow, mul_one]
  exact (mul_le_of_le_one_right (ν.nonneg _) (pow_le_one₀ (ν.nonneg _) h)).trans
    (ultrametric.apply_natCast_le_one (by simp) (map_one ν))

end
end SectionConjecture.LogBound.LocalTaylor
