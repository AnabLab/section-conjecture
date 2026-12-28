import SectionConjecture.LogBound.SeedEstimates.LogPrimitive
import SectionConjecture.LogBound.PeriodFlags.ChartField
import SectionConjecture.LogBound.PeriodFlags.JetOrdinary
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.ComparisonDerivative

/-!
# The full boundary connection in the coordinates of the marked desk

The generic matrix identity determines the regular differential over the
whole desk. The coefficient field need only be algebraic over its fraction
field. No genericity of the return mark is used.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration
open PeriodFlags KaehlerDifferential

variable {K : IntermediateField ℚ ℂ} {D₀ : Desk K}

private theorem generic_etale (U : Desk K) :
    letI := U.val.toAlgebra
    Algebra.FormallyEtale U.A K := by
  letI := U.val.toAlgebra
  haveI : CharZero U.A := charZero_of_injective_ringHom (algebraMap ℚ U.A).injective
  let g : FractionRing U.A →+* K := IsFractionRing.lift U.inj
  letI := g.toAlgebra
  haveI : IsScalarTower U.A (FractionRing U.A) K :=
    IsScalarTower.of_algebraMap_eq fun x => (IsFractionRing.lift_algebraMap U.inj x).symm
  haveI : Algebra.IsAlgebraic U.A K := U.algebraic
  haveI : Algebra.IsAlgebraic (FractionRing U.A) K :=
    Algebra.IsAlgebraic.extendScalars (IsFractionRing.injective U.A (FractionRing U.A))
  haveI : Algebra.FormallyEtale U.A (FractionRing U.A) :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors U.A)
  haveI : Algebra.FormallyEtale (FractionRing U.A) K := .of_isSeparable _ _
  exact Algebra.FormallyEtale.comp U.A (FractionRing U.A) K

set_option maxHeartbeats 400000 in
theorem desk_forms_eq (U : Desk K) (α β : Ω[U.A⁄ℚ])
    (test : ∀ δ : _root_.Derivation ℚ K K, impulse U.val δ α = impulse U.val δ β) :
    α = β := by
  haveI : Algebra.FormallyEtale ℚ U.E := .of_isSeparable ..
  haveI : Algebra.FormallySmooth ℚ U.A := .comp ℚ U.E U.A
  letI := U.val.toAlgebra
  haveI : Algebra.FormallyEtale U.A K := generic_etale U
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff U.A _).mp
  intro l
  let d : _root_.Derivation ℚ U.A U.A := l.compDer (D ℚ U.A)
  let δ := ChartField.prolong (B := K) d
  have ext : (U.val.toSemilinearMap.comp l : Ω[U.A⁄ℚ] →ₛₗ[U.val] K) =
      impulse U.val δ := by
    apply LinearMap.ext_on_range (span_range_derivation ℚ U.A)
    intro x
    rw [impulse_D]
    exact (ChartField.prolong_apply (B := K) d x).symm
  apply U.inj
  rw [map_zero]
  change (U.val.toSemilinearMap.comp l) (α - β) = 0
  rw [ext, map_sub, test, sub_self]

variable {h d R : ℕ} {S : FlagData K h} {t : FrameData S d R} {H : Hall}

set_option maxHeartbeats 400000 in
theorem JetChart.logEntry_forms (c : JetChart t D₀) (r : Pass D₀ H)
    (X : Panel 2 H (Unit ⊕ Fin h))
    (row : ∀ δ, X.matrix (D₀.val.comp r.ψ) δ = boundaryConnection (S.dlog δ)) (j : Fin h) :
    forms r.ψ (X.conn (.inl ()) (.inr j)) =
      ∑ i, c.logEntry i j • D ℚ D₀.A (c.entry (.inl i)) := by
  apply desk_forms_eq D₀
  intro δ
  rw [Panel.impulse_comp, map_sum]
  have hit : impulse (D₀.val.comp r.ψ) δ (X.conn (.inl ()) (.inr j)) = S.dlog δ j :=
    congrArg (fun M => M (.inl ()) (.inr j)) (row δ)
  have hs : S.dlog δ j = S.dlog (∑ i, δ (S.y i) • S.δ i) j :=
    congrArg (fun e => S.dlog e j) (S.span δ)
  rw [hit, hs]
  simp only [map_sum, Finset.sum_apply, map_smul, Pi.smul_apply, LinearMap.map_smulₛₗ,
    impulse_D, c.logEntry_value, c.value, FrameData.val, smul_eq_mul, mul_comm]

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
