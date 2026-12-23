import SectionConjecture.LogBound.Division.Formula

/-!
# Clearing a common denominator in polynomial substitution

For Lemma 12.2 every fixed list of polynomials is represented in
one more variable. The same exponent of the common denominator is
used across a list and is independent of the input polynomials that
will be substituted at later doubling steps.
-/

open MvPolynomial

namespace SectionConjecture.LogBound.Division

noncomputable section

namespace Clearing

variable {k : Type} [Field k] {σ τ : Type}

/-- The common denominator followed by all numerators. -/
def pack {A : Type} (b : A) (x : σ → A) : Option σ → A
  | none => b
  | some i => x i

/-- One form representing p after introduction of the denominator
variable. The identity even holds when b is a nonunit. -/
def Represents (p : MvPolynomial σ k) (m : ℕ) (f : MvPolynomial (Option σ) k) : Prop :=
  ∀ {A : Type} [CommRing A] [Algebra k A] (b : A) (x : σ → A),
    aeval (pack b (fun i => b * x i)) f = b ^ m * aeval x p

/-- Increase the exponent by multiplying by the missing power. -/
theorem Represents.raise {p : MvPolynomial σ k} {m M : ℕ}
    {f : MvPolynomial (Option σ) k} (hf : Represents p m f) (hm : m ≤ M) :
    Represents p M (X none ^ (M - m) * f) := by
  intro A _ _ b x
  rw [map_mul, map_pow, aeval_X, hf, ← mul_assoc]
  change b ^ (M - m) * b ^ m * _ = _
  rw [← pow_add, Nat.sub_add_cancel hm]

/-- Clear the denominator by induction through polynomial operations. -/
theorem exists_form (p : MvPolynomial σ k) : ∃ m f, Represents p m f := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, C a, ?_⟩
    intro A _ _ b x
    rw [aeval_C, aeval_C, pow_zero, one_mul]
  | add p q hp hq =>
    obtain ⟨m, f, hf⟩ := hp
    obtain ⟨n, g, hg⟩ := hq
    obtain ⟨F, hF⟩ : ∃ F, Represents p (max m n) F := ⟨_, hf.raise (le_max_left _ _)⟩
    obtain ⟨H, hH⟩ : ∃ H, Represents q (max m n) H := ⟨_, hg.raise (le_max_right _ _)⟩
    refine ⟨max m n, F + H, ?_⟩
    intro A _ _ b x
    rw [map_add, hF, hH, map_add, mul_add]
  | mul_X p j hp =>
    obtain ⟨m, f, hf⟩ := hp
    refine ⟨m + 1, f * X (some j), ?_⟩
    intro A _ _ b x
    rw [map_mul, hf, aeval_X, map_mul, aeval_X, pow_succ]
    change b ^ m * _ * (b * x j) = _
    ring

/-- A common choice of exponent for a fixed finite family. -/
structure Forms (p : τ → MvPolynomial σ k) where
  power : ℕ
  num : τ → MvPolynomial (Option σ) k
  spec : ∀ i, Represents (p i) power (num i)

theorem forms [Finite τ] (p : τ → MvPolynomial σ k) : Nonempty (Forms p) := by
  choose m f hf using fun i => exists_form (p i)
  obtain ⟨M, hM⟩ := Finite.exists_le m
  exact ⟨⟨M, fun i => X none ^ (M - m i) * f i, fun i => Represents.raise (hf i) (hM i)⟩⟩

end Clearing

end
end SectionConjecture.LogBound.Division
