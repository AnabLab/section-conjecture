import SectionConjecture.LogBound.ScalarCopy.Morphism

/-!
# One choice of the scalar markers

Lemma 17.3 (`lem:inclusion`). The second case uses the
corresponding binary marker integers themselves. Its two flags
are induced before any agreement on polynomial coefficients.
-/

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence.PeriodBounds
open Nonstandard Grid ValuedLattice
open scoped Alphabet
open Filter Topology

namespace SectionConjecture.LogBound.ScalarCopy

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds Groups
open PadCalculus Availability Active

variable [M : World] [Arith M]
variable {k : ★ ℝ}
variable {I J : Type} [DecidableEq I] [Fintype I]
  [DecidableEq J] [Fintype J]
variable {L : Band} {X : Case J} {Y : Case (I ⊕ J)}
variable {w : J → ℝ} {v : I ⊕ J → ℝ}
variable {P : ℕ}

/-- Restrict both the diagonal gauge and its inverse to the
copied block. -/
theorem both {n : I ⊕ J → ★ ℤ} (h : Both (Cost k P) (dyadic n)) :
    Both (Cost k P) (dyadic (n ∘ Sum.inr)) := by
  have f := h.val.submatrix (@Sum.inr I J) Sum.inr
  have g := h.back.submatrix (@Sum.inr I J) Sum.inr
  change MaxEntry _ ((Matrix.diagonal (fun j => (twoRaised (n j)).val)).submatrix
    Sum.inr Sum.inr) at f
  change MaxEntry _ ((Matrix.diagonal (fun j => (twoRaised (n j))⁻¹.val)).submatrix
    Sum.inr Sum.inr) at g
  rw [Matrix.submatrix_diagonal _ _ Sum.inr_injective] at f g
  exact ⟨f, g⟩

/-- Keep exactly the marker integers of the corresponding coordinates. -/
def copy (Y : Case (I ⊕ J)) (n : I ⊕ J → ★ ℤ) : Case J where
  F := FlagInterpolation.pull (matInr I J _) Y.F
  G := FlagInterpolation.pull (matInr I J _) Y.G
  D := dyadic (n ∘ Sum.inr)

/-- Restrict an existing case instead of choosing any new exponents. -/
theorem sublist [BandRules M] (hy : Markers k Y v) (gy : Y.Costs k P) :
    ∃ X : Case J, Shared X Y ∧ Markers k X (v ∘ Sum.inr) ∧ X.Costs k P ∧
      X.D.val = Y.D.val.submatrix Sum.inr Sum.inr := by
  obtain ⟨n, hn, hw⟩ := hy
  have eq : Y.D = dyadic n := Units.ext hn
  have h := gy.gauge
  rw [eq] at h
  refine ⟨copy Y n, ⟨rfl, rfl⟩, ⟨n ∘ Sum.inr, rfl, fun j => hw (.inr j)⟩,
    ⟨gy.active.preimage minj_matInr, gy.dormant.preimage minj_matInr, both h⟩, ?_⟩
  rw [hn, Matrix.submatrix_diagonal _ _ Sum.inr_injective]
  rfl

/-- When the ambient flag is given by the jet rows, the induced
one consists of precisely the shorter list of those rows. -/
theorem Shared.active_eq {V : Type} [AddCommGroup V] [Module (★ ℂ) V]
    (s : Shared X Y) (e : Equations (★ ℂ) I J V) (he : Y.F = e.full) :
    X.F = e.copy := by
  rw [← s.active, he, e.induced]

/-- A split dormant factor restricts to the copied factor. -/
theorem Shared.dormant_eq (s : Shared X Y)
    (f : FlagInterpolation.Tape (★ ℂ) I) (g : FlagInterpolation.Tape (★ ℂ) J)
    (he : Y.G = FlagInterpolation.pairTape f g) : X.G = g := by
  rw [← s.dormant, he]
  funext i
  ext x
  change (matInr I J (★ ℂ)).mulVec x ∈ FlagInterpolation.pairSpace (f i) (g i) ↔ x ∈ g i
  rw [matInr_mulVec]
  change (0 ∈ f i ∧ x ∈ g i) ↔ x ∈ g i
  simp

end
end SectionConjecture.LogBound.ScalarCopy
