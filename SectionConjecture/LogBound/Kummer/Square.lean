import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.RingTheory.PowerBasis
import Mathlib.RingTheory.Adjoin.Polynomial.Basic
import Mathlib.Tactic.NoncommRing

/-!
# Recovering a matrix from its square in Proposition 11.1 (`prop:kummer2`)

For h = 1 + 4X write h² − 1 = 8Y. The equation X = Y − 2X²
recovers X modulo any prescribed power of two. Cayley–Hamilton bounds
the necessary degree by the dimension of the representation. This gives
a fixed cost per squaring in (11.4) (`eq:matrix`).
-/

open Module Polynomial

namespace SectionConjecture.LogBound.Kummer.Square

noncomputable section

variable {R B : Type} [CommRing R] [Ring B] [Algebra R B]

/-- Congruent to the identity modulo four. -/
def Near (h : B) : Prop := ∃ X, h = 1 + (4 : ℕ) • X

lemma Near.mul {g h : B} (hg : Near g) (hh : Near h) : Near (g * h) := by
  obtain ⟨X, rfl⟩ := hg
  obtain ⟨Y, rfl⟩ := hh
  refine ⟨X + Y + (4 : ℕ) • (X * Y), ?_⟩
  simp only [nsmul_eq_mul, Nat.cast_ofNat]
  noncomm_ring

lemma Near.pow {h : B} (hh : Near h) (k : ℕ) : Near (h ^ k) := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih => rw [pow_succ]; exact ih.mul hh

lemma square_eq (X : B) :
    (1 + (4 : ℕ) • X) ^ 2 - 1 = (8 : ℕ) • (X + (2 : ℕ) • X ^ 2) := by
  simp only [nsmul_eq_mul, Nat.cast_ofNat]
  noncomm_ring

variable (R) in
theorem approximate (X : B) (n : ℕ) :
    ∃ W ∈ Algebra.adjoin R ({X + (2 : ℕ) • X ^ 2} : Set B),
      ∃ Z, X - W = (2 ^ n : ℕ) • Z := by
  let Y := X + (2 : ℕ) • X ^ 2
  let C := Algebra.adjoin R ({Y} : Set B)
  have hY : Y ∈ C := Algebra.subset_adjoin (Set.mem_singleton _)
  induction n with
  | zero => exact ⟨0, C.zero_mem, X, by simp⟩
  | succ n ih =>
    obtain ⟨W, hW, Z, he⟩ := ih
    refine ⟨Y - (2 : ℕ) • W ^ 2, C.sub_mem hY
      (C.toSubmodule.smul_of_tower_mem _ (C.pow_mem hW _)), -(X * Z + Z * W), ?_⟩
    have e : X ^ 2 - W ^ 2 = (2 ^ n : ℕ) • (X * Z + Z * W) := by
      rw [smul_add, ← mul_smul_comm, ← smul_mul_assoc, ← he]
      noncomm_ring
    calc
      _ = -((2 : ℕ) • (X ^ 2 - W ^ 2)) := by
        unfold Y
        rw [smul_sub]
        abel
      _ = _ := by rw [e, smul_neg, ← mul_smul, pow_succ']

variable {V : Type} [AddCommGroup V] [Module R V]
  [Module.Free R V] [Module.Finite R V] [Nontrivial R]

theorem powers {X W : Module.End R V} (hW : W ∈ Algebra.adjoin R ({X} : Set _)) :
    W ∈ Submodule.span R (Set.range fun i : Fin (finrank R V) => X ^ (i : ℕ)) := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hW
  obtain ⟨p, rfl⟩ := hW
  apply PowerBasis.mem_span_pow'.mpr
  refine ⟨p %ₘ X.charpoly, (degree_modByMonic_lt _ X.charpoly_monic).trans_le
    (by rw [← X.charpoly_natDegree]; exact degree_le_natDegree), ?_⟩
  change aeval X p = aeval X (p %ₘ X.charpoly)
  conv_lhs => rw [← modByMonic_add_div p X.charpoly]
  rw [map_add, map_mul, X.aeval_self_charpoly, zero_mul, add_zero]

end
end SectionConjecture.LogBound.Kummer.Square
