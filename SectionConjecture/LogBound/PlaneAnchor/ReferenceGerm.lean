import SectionConjecture.LogBound.PlaneAnchor.ReferenceFrames

/-!
# A single chart in the continued plane marking
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.LinkFrame

open Matrix CurveAnchor
open OAI.AlgebraicGeometry.ZilberPink Tangent FlagGeneration.CurveDetection Coefficients
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open scoped Matrix.Norms.Elementwise Kronecker

variable [Current] {S D W U : Hall} {n : Type} [DecidableEq n] [Fintype n]
    {E : Edge D.A U.A} {E₀ : Edge S.A W.A} {ι : Pass S D} {k : Pass W U}
    {X : Coeff U n} {L : Coeff U (Fin 2)} {F : D.Mark → LinkFrame n}

local notation "ψ" => algebraMap ℚ ℚ_[2]
local notation "φ" => algebraMap ℚ ℂ

open Filter Topology

variable {J : Hall} {V : Panel 2 J n}
    (T : ∀ x : D.Pt, MarkedStrip V (x, (0 : ℂ)) Prod.snd)

open Coefficients LegendreFamily LimitColumns

variable {K : IntermediateField ℚ ℂ} [FiniteDimensional ℚ K]
    {L' : Panel 2 (line K).H Ix} (A : Legendre.Frame L')
    (j k : Ix → ℚ) (a : ℚ) (hbasis : IsUnit (frame j k))
    (ha : a ≠ 0) (hfix : A.N *ᵥ j = 0) (hstep : A.N *ᵥ k = a • j)

/-- Constancy of rational rows against a single regular chart on a
neighbourhood in the marking space. -/
def GermLaw (D : Hall) (n : Type) [Fintype n] [DecidableEq n] : Prop :=
  ∀ U : D.Mark → GL n ℂ, Continuous (fun y => (U y).val) →
    ∀ (x : D.Mark) (V : D.Mark → Matrix n n ℂ),
    (∀ᶠ y in 𝓝 x, ContinuousAt V y ∧ ∃ g : GL n ℚ, V y = g.val.map φ * (U y).val) →
    ∃ g : GL n ℚ, ∀ᶠ y in 𝓝 x, (U y).val = g.val.map φ * V y

variable {g : D.Mark → GL n ℚ}
    (C : Continuation (frames T A j k a hbasis ha hfix hstep g))

include C in
omit [Current] in
/-- On the marking space, replace the pointwise regular terms by the
single expansion at the centre, with one constant rational correction. -/
theorem Nearby.germ (near : Nearby T) (law : GermLaw D n) (s : D.Mark) :
    ∃ B : GL n ℚ, ∀ᶠ u in 𝓝 s,
      (frames T A j k a hbasis ha hfix hstep g u).continued =
        B.val.map φ * (T (D.loc s)).U (D.loc u, 0) := by
  let p := fun u => (D.loc u, (0 : ℂ))
  have hp : Continuous p := D.loc.continuous.prodMk continuous_const
  let U := fun u => GeneralLinearGroup.map φ (g u) * (T (D.loc u)).unit.unit
  refine law U C.period s ((T (D.loc s)).U ∘ p) ?_
  filter_upwards [(hp.tendsto s).eventually (T (D.loc s)).regular,
    (D.loc.continuous.tendsto s).eventually (near (D.loc s))] with u hu h
  obtain ⟨B, hB, -⟩ := h
  refine ⟨hu.comp hp.continuousAt, B * (g u)⁻¹, ?_⟩
  change (T (D.loc s)).U (D.loc u, 0) = (B * (g u)⁻¹).val.map φ *
    ((g u).val.map φ * (T (D.loc u)).U (D.loc u, 0))
  rw [← Matrix.mul_assoc, ← Matrix.map_mul, ← Units.val_mul, inv_mul_cancel_right, hB]

end SectionConjecture.LogBound.PlaneAnchor.LinkFrame
