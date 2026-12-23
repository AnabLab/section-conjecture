import SectionConjecture.LogBound.RankTests.Cuts

/-!
# The cost of imposing the active jet equations

Lemma 17.1. At one step the output can land in any target
space. We use just the rank of its image on the current input
subspace. Graph coordinates and multiplication by a unit do not
affect this calculation.
-/

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence.PeriodBounds
open Nonstandard Grid ValuedLattice
open scoped Alphabet
open Filter Topology

namespace SectionConjecture.LogBound.RankTests

noncomputable section

open FlagInterpolation Module Finset

variable {K D : Type} [Field K] {R n m : ℕ}
variable {F G : Tape K D}

/-- An equation on the input columns, with its own target. -/
structure Equation (K D : Type) [Field K] where
  V : Type
  [add : AddCommGroup V]
  [space : Module K V]
  effect : (D → K) →ₗ[K] V

attribute [instance] Equation.add Equation.space

/-- The dimensions required of a test after cutting by jets.
An isomorphism of the measured step with the indicated kernel
suffices. No identification of the filtrations outside these
steps is needed. -/
structure Jets (F G : Tape K D) (R : ℕ) where
  order : Fin R → Equation K D
  outside : ∀ i : ℤ, i ≤ 0 ∨ (R : ℤ) < i → finrank K (F i) = finrank K (G i)
  inside : ∀ j : Fin R, finrank K (G (j.val + 1)) =
    finrank K (F (j.val + 1) ⊓ (order j).effect.ker : Submodule K (D → K))

namespace Jets

variable (s : Jets F G R)

/-- One active jet rank. -/
def rank (j : Fin R) : ℕ :=
  finrank K ((F (j.val + 1)).map (s.order j).effect)

/-- Total charge in units of the active length, before doubling. -/
def total : ℝ := ∑ j, (s.rank j : ℝ)

/-- The jet charge is exactly the lost height. -/
theorem loss [Fintype D] (hF : Fits n F) (hG : Fits m G) :
    (ht F : ℝ) - ht G = s.total := by
  rw [← Int.cast_sub, difference hF hG s.outside, Int.cast_sum]
  apply sum_congr rfl
  intro j _
  rw [s.inside, rank_loss, Int.cast_natCast]
  rfl

/-- An invertible change on the target preserves the rank of the
step. An injection on the image already suffices. -/
theorem post {V W : Type} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (L : Submodule K (D → K)) (f : (D → K) →ₗ[K] V) (g : V →ₗ[K] W)
    (hg : Function.Injective (g.domRestrict (L.map f))) :
    finrank K (L.map (g.comp f)) = finrank K (L.map f) := by
  rw [Submodule.map_comp, ← LinearMap.range_domRestrict]
  exact (LinearEquiv.ofInjective _ hg).finrank_eq.symm

/-- No active equation on the output kernel. This includes the case
of no jet orders at all. -/
def free (F : Tape K D) (R : ℕ) : Jets F F R where
  order _ := ⟨K, 0⟩
  outside _ _ := rfl
  inside i := by
    change _ = finrank K (F _ ⊓ LinearMap.ker (0 : (D → K) →ₗ[K] K) : Submodule K (D → K))
    rw [LinearMap.ker_zero, inf_top_eq]

/-- The unrestricted list keeps every height. -/
theorem total_free (F : Tape K D) (R : ℕ) : (free F R).total = 0 := by
  apply sum_eq_zero
  intro j _
  change ((finrank K ((F _).map (0 : (D → K) →ₗ[K] K)) : ℕ) : ℝ) = 0
  rw [Submodule.map_zero, finrank_bot, Nat.cast_zero]

end Jets

end
end SectionConjecture.LogBound.RankTests
