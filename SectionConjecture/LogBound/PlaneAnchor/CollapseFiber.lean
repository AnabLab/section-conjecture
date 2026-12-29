import SectionConjecture.LogBound.PlaneAnchor.CollapseRegular
import SectionConjecture.LogBound.PlaneAnchor.CollapseHodge
import SectionConjecture.LogBound.PlaneAnchor.CollapseRank
import SectionConjecture.LogBound.PlaneAnchor.CentralSteps

/-!
# The continued plane fibre on the marked central cone

Apply the regular-adjoint test at each point of the section. The
graph is tested by restricting to the normalization in the actual
marking. The comparison matrix used here is the same one used in the
period identity of LinkFrame.Family.central.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.LinkFrame.Continuation

open Matrix AlgebraicGeometry LimitWeight Relative
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Groups GeometricFamilies
open Cell PeriodBounds.FlagInterpolation

local notation "φ" => algebraMap ℚ ℂ

variable {D H : Hall} {n : Type} [DecidableEq n] [Fintype n]
    {F : D.Mark → LinkFrame n} (C : Continuation F)

set_option maxHeartbeats 400000 in
/-- The two geometric tests on component restriction and regular
columns suffice for a morphism into the continued plane MHS. -/
theorem collapse_fiber (J : CentralCone H) (s : H.Mark) (u : D.Mark)
    (S : Finset n) (half : 2 * S.card = Fintype.card n)
    (B : Matrix n J.c ℚ) (K : Matrix n J.c H.A)
    (inj : Function.Injective (B.map φ).mulVecLin)
    (im : LinearMap.range (B.map φ).mulVecLin = LinearMap.ker (C.N.map φ).mulVecLin)
    (graph : (LinearMap.ker ((pullB (H.seat (H.loc s)) ℂ 1 (inCone J.g)).comp
      (betti (J.m.b s)))).map (B.map φ).mulVecLin = LinearMap.range (C.N.map φ).mulVecLin)
    (period : (F u).continued * K.map (H.eval s) = B.map φ * (J.C₀.P s).val)
    (regular : ∀ v, K.map (H.eval s) *ᵥ v ∈ std (regularDegrees S) 1 →
      (J.C₀.P s).val *ᵥ v ∈ (J.C₀.fiber s).F 1) :
    ∃ M : PlaneFiber C u (regularDegrees S), (J.C₀.fiber s).IsHom M.M (B.map φ) := by
  obtain ⟨wb, wt, ft, fb, hg⟩ := J.central_steps s
  rw [← hg] at graph
  have unit : IsUnit (F u).continued :=
    ((F u).g.isUnit.map (algebraMap ℚ ℂ).mapMatrix).mul (F u).U.isUnit
  obtain ⟨anti, first, last, dim⟩ := regular_flag S _ unit
  have bound := regular_preimage (J.C₀.fiber s) _ unit _ _ (J.C₀.P s) S period regular
  obtain ⟨cover, hol⟩ := regular_cover (J.C₀.fiber s) (graph_finrank (J.C₀.fiber s) wb wt ft) _ _ inj im graph _
    (by rw [dim, half]) bound
  obtain ⟨M, w, f, lower, hom⟩ := collapse_hodge (J.C₀.fiber s) wb wt ft fb _
    (isRationalPoint_matrix_iff_range.mpr ⟨C.N, rfl⟩) (C.square u) _
    (isRationalPoint_matrix_iff_range.mpr ⟨B, rfl⟩) inj im graph _ anti first last cover hol
  exact ⟨⟨M, w, f, lower⟩, hom⟩

end SectionConjecture.LogBound.PlaneAnchor.LinkFrame.Continuation
