import SectionConjecture.LogBound.PlaneAnchor.CentralInclusion
import SectionConjecture.LogBound.PlaneAnchor.ProjectionInMarking
import SectionConjecture.LogBound.PlaneAnchor.SectionPanel

/-!
# Include the collapsed classes in the continued section marking

The section quotient uses the continued marking itself. Both extra
frame changes in the general central inclusion can therefore be taken
to be the identity. The calibrated Legendre line still contributes
the reciprocal scale in the de Rham map.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.LinkFrame.SectionPanel

open Matrix
open OAI.AlgebraicGeometry.ZilberPink Tangent
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open LimitFrame

local notation "φ" => algebraMap ℚ ℂ
local notation "ψ" => algebraMap ℚ ℚ_[2]

variable {S D : Hall} {n c : Type} [DecidableEq n] [Fintype n] [DecidableEq c] [Fintype c]
    {F : D.Mark → LinkFrame n} {C : Continuation F}
    {ι : Pass S D} {T : ArithmeticSystem 2 S n} {d : n → ℤ}
    {M : ∀ s, PlaneFiber C (ι.lift s) d}

/-- The period matrix of the section quotient is in the continued coordinates.
The constant collapse on these coordinates fixes both maps of the inclusion. -/
theorem inclusion (Z : SectionPanel C ι T M) (X : Panel 2 S c)
    (B : Matrix n c ℚ) (K : Matrix n c S.A) (scale : S.Aˣ)
    (inj : Function.Injective B.mulVec)
    (ar : ∀ s t r, (Z.Y.tr s t r).val * B.map ψ = B.map ψ * (X.tr s t r).val)
    (zero : C.N * B = 0)
    (leg : ∀ s, ∃ b : ℂ, C.V.val *ᵥ (S.eval s scale.val • ![-b, 1]) = fun i => (C.j i : ℂ))
    (hom : ∀ s, (X.fiber s).IsHom (M s).M (B.map φ))
    (period : ∀ s, (F (ι.lift s)).continued * K.map (S.eval s) = B.map φ * (X.P s).val) :
    ∃ u : X.Map Z.Y, u.Mono ∧ u.β = B ∧ u.dR = scale.inv • K := by
  have val (s : S.Mark) := C.value LimitColumns.projection_in_marking (ι.lift s)
  suffices ∃ u : X.Map Z.Y, u.Mono ∧ u.β = B ∧ u.dR = (1 : Matrix n n S.A) * (scale.inv • K)
    from by simpa only [Matrix.one_mul] using this
  refine LimitComparison.central_inclusion X Z.Y B K 1 scale inj ar ?_
  intro s
  obtain ⟨b, hb⟩ := leg s
  refine ⟨(M s).M, C.N.map φ, (F (ι.lift s)).continued, C.V, _, fun i => (C.k i : ℂ),
    (C.a : ℂ), b, B.map φ, 1, d, hb, C.square (ι.lift s), (M s).lower, (M s).flag,
    hom s, ?_, Matrix.one_mul _, period s, ?_, ?_, ?_⟩
  · rw [← Matrix.map_mul, zero, Matrix.map_zero _ (map_zero _)]
  · rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one, Matrix.one_mul,
      Z.period, val]
  · intro i
    rw [mulVecLin_one, Submodule.map_id, Z.weight, (M s).weight]
  · intro i
    rw [mulVecLin_one, Submodule.map_id, Z.flag, Z.period, val]

end SectionConjecture.LogBound.PlaneAnchor.LinkFrame.SectionPanel
