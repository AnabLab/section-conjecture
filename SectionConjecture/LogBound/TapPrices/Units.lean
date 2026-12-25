import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.Admissibility
import SectionConjecture.LogBound.ValuedCenter.Normalize

/-!
# Remove the choice of denominations

Section 16, [S, cloud-templates]. The price system can pay a
track with noncanonical field elements. Factor each such element
as a unit times the exponential of its actual log size. The unit
acts by the identity, even with no growth bound on the prices.
-/

namespace SectionConjecture.LogBound.TapPrices

noncomputable section
open Matrix
open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation
open PadicSchanuel.LocalWeights PadicSchanuel.LocalWeights.UltrametricAbsoluteValue
open PadicSchanuel.LatticeGeometry Schanuel.ShiftedLattice
open OAI.Analysis Filter
open scoped Classical ValuedScan
open ValuedCenter

variable [HasFullValueGroup] {ι : Type} {W : ValuedEnvironment ι}
    {d : Bulk ι} {X : Frame ι} [ValuedLatticeLaws]

/-- Integral scalars with integral inverses act trivially. -/
theorem unit (x : ValuedLattice W d X) (c : ι → ℂ)
    (hc : ∀ i, c i ≠ 0) (hv : ∀ i, ν (c i) = 1) :
    x.push X _ (fun i => Surj.csmul_one (hc i)) = x := by
  obtain ⟨p,rfl⟩ := x.exists_rep
  refine ValuedLattice.push_eq_of_inverse (N := fun i => (c i)⁻¹ • 1)
    (fun i => by simp [hc]) ?_ ?_
  · exact ValuedPresentation.Lit.lat_arrow (ValuedArrowLaws.laws.scalar p c
      (fun i => (hv i).le))
  · apply ValuedPresentation.Lit.lat_arrow
    apply ValuedArrowLaws.laws.scalar
    intro i
    simp [hv]

/-- Record the full scalar sequence before taking its volume. -/
theorem cash (x : ValuedLattice W d X) (c : ι → ℂ) (hc : ∀ i, c i ≠ 0) :
    x.push X _ (fun i => Surj.csmul_one (hc i)) =
      move x (fun i => W.t i * Real.log (ν (c i))) := by
  let b i := HasFullValueGroup.exp (Real.log (ν (c i)))
  have hb (i) : ν (b i) = ν (c i) := by
    unfold b
    rw [ HasFullValueGroup.ν_exp, Real.exp_log]
    exact ν.pos_iff.mpr (hc i)
  have hn (i) : b i ≠ 0 := by
    apply ν.pos_iff.mp
    rw [hb]
    exact ν.pos_iff.mpr (hc i)
  have hu (i) : ν (c i / b i) = 1 := by
    rw [map_div₀, hb, div_self (ν.pos_iff.mpr (hc i)).ne']
  rw [← unit (move x _) _ (fun i => div_ne_zero (hc i) (hn i)) hu]
  rw [move, ValuedLattice.push_push]
  apply ValuedLattice.push_congr
  refine .of_forall fun i => ?_
  rw [dilationₚ, mul_div_cancel_left₀ _ (W.t_pos i).ne', smul_mul, Matrix.one_mul,
    smul_smul, div_mul_cancel₀ _ (hn i)]

end
end SectionConjecture.LogBound.TapPrices
