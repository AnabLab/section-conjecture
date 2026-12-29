import SectionConjecture.LogBound.PlaneAnchor.ComponentReturn
import SectionConjecture.LogBound.PlaneAnchor.ComponentDimension

/-!
# The size of the component in the integral marking

For C2.5 and C2.16 of trperiod, Lemma `lem:gen`. Recover the rational
dimension from the supplied integral basis, independently of where
its loops avoid the nodes. This works also in component rank zero.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source

open AlgebraicGeometry Module Smoothing
open OAI.NumberTheory.Transcendence Betti PeriodBounds MarkedSystems GeometricFamilies

variable {H J : Hall} {s₀ : H.Mark} {S : PlaneSpread H.A (H.loc s₀).toRingHom}
    {d : ℕ} {W : S.Source d} (r : W.Restriction J) (x : J.Pt)

/-- Compare the integral basis used for the cut with a reference basis
indexed by the Betti rank of the normalization. -/
theorem component_basis_rank [Cell.HBFinite] [BettiMarkingLaws]
    {B : Type} [Fintype B] [DecidableEq B] {U : Set (r.I.C.pt (J.seat x))}
    (M : ComponentBasis B U) :
    finrank ℚ ((Cell.single r.I.C).HB (J.seat x) ℚ 1) = Fintype.card B := by
  obtain ⟨connected, dim⟩ := r.component_dimension x
  let n := finrank ℚ ((Cell.single r.I.C).HB (J.seat x) ℚ 1)
  obtain ⟨A, -⟩ := component_returns r x dim (B := Fin n) (Fintype.card_fin n).symm
  exact (Fintype.card_fin n).symm.trans
    ((finrank_eq_card_basis A.α).symm.trans (finrank_eq_card_basis M.α))

end SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source
