import SectionConjecture.LogBound.PlaneAnchor.FamilySection
import SectionConjecture.LogBound.PlaneAnchor.MarkedFactor
import SectionConjecture.LogBound.PlaneAnchor.SectionInclusion

/-!
# The central mono in the markings of the section rays

Use the projection already chosen by descent at each pushed ray.
The corrected plane collapse and the calibrated Legendre column
give its factorization over the original arithmetic markings.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.LinkFrame.Family

open Matrix CurveAnchor
open OAI.AlgebraicGeometry.ZilberPink Tangent FlagGeneration.CurveDetection Coefficients
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems

local notation "φ" => algebraMap ℚ ℂ
local notation "ψ" => algebraMap ℚ ℚ_[2]

variable [Current] {S D W U : Hall} {n c : Type} [DecidableEq n] [Fintype n]
    [DecidableEq c] [Fintype c] {E : Edge D.A U.A} {E₀ : Edge S.A W.A}
    {ι : Pass S D} {k : Pass W U} {X : Coeff U n} {L : Coeff U (Fin 2)}
    {F : D.Mark → LinkFrame n} (A : Family E X L F) (h : Strict E₀ E ι.toHom k)
    (R : Rays E₀ ((block X L).toArithmeticSystem.pull k) n)
    {C : Continuation F} {d : n → ℤ} {M : ∀ s, PlaneFiber C (ι.lift s) d}

/-- One arithmetic comparison on the section suffices. The projection of
each lift is precisely that of the descended quotient. -/
theorem central (Z : SectionPanel C ι R.system M)
    (hq : ∀ s, R.q s = (A.M (ι.lift s) (sectionRay h R.a s)).project.map ψ)
    (X₀ : Panel 2 S c) (B : Matrix n c ℚ) (K : Matrix n c S.A) (scale : S.Aˣ)
    (inj : Function.Injective B.mulVec) (zero : C.N * B = 0)
    (collapse : S.Mark → Matrix n c ℚ) (line : S.Mark → Fin 2 → ℚ)
    (hc : (A.sectionFrame h R collapse line).CollapseLaw X₀ (X.toArithmeticSystem.pull k))
    (hl : (A.sectionFrame h R collapse line).LineLaw (L.toArithmeticSystem.pull k))
    (hne : ∀ s, line s ≠ 0)
    (hb : ∀ s, (F (ι.lift s)).g.val *
      ((A.M (ι.lift s) (sectionRay h R.a s)).B.val * collapse s) = B)
    (hj : ∀ s, (A.M (ι.lift s) (sectionRay h R.a s)).C.val *ᵥ line s = (F (ι.lift s)).j)
    (leg : ∀ s, ∃ b : ℂ, C.V.val *ᵥ (S.eval s scale.val • ![-b, 1]) = fun i => (C.j i : ℂ))
    (hom : ∀ s, (X₀.fiber s).IsHom (M s).M (B.map φ))
    (period : ∀ s, (F (ι.lift s)).continued * K.map (S.eval s) = B.map φ * (X₀.P s).val) :
    ∃ u : X₀.Map Z.Y, u.Mono ∧ u.β = B ∧ u.dR = scale.inv • K := by
  refine Z.inclusion X₀ B K scale inj ?_ zero leg hom period
  refine (A.sectionFrame h R collapse line).inclusion_ar X₀ Z.Y _ _ hc hl
    (A.quotientLaw h R collapse line Z.system hq) hne B ?_
  intro s
  exact marked_factor (F (ι.lift s)) (A.M (ι.lift s) (sectionRay h R.a s)).B
    (A.M (ι.lift s) (sectionRay h R.a s)).C _ _ _ _ (C.logarithm _) (hb s) (hj s) zero

end SectionConjecture.LogBound.PlaneAnchor.LinkFrame.Family
