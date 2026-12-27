import SectionConjecture.LogBound.SeedEstimates.GeometricTree
import SectionConjecture.PartI.GenericRank
import OAI.NumberTheory.Transcendence.Shared.Rank

/-!
# Generic ranks of the prescribed de Rham arrows

For M3 of the Addendum, Proposition `prop:moving`. The period comparison
at one mark identifies the complex rank with that of the rational Betti
map. A nonzero minor at that mark remains nonzero under any injective
map of the coefficient ring into a field.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open OAI.AlgebraicGeometry.ZilberPink Availability
open OAI.NumberTheory.Transcendence Groups Matrix

variable {R K P : Type} [CommRing R] [Field K] {n m : FI} {φ : P → R →+* ℂ}
  {X : P → PointComparison n} {Y : P → PointComparison m}

private theorem Arrow.betti_le_rank (a : Arrow R n m) (p : P) (agree : a.agrees φ X Y)
    (ι : R →+* K) (hi : Function.Injective ι) : a.betti.rank ≤ (a.dr.map ι).rank := by
  have eq := congrArg Matrix.rank (agree p).P
  rw [rank_mul_eq_right_of_isUnit_det _ _ (Matrix.isUnits_det_units (Y p).P),
    rank_mul_eq_left_of_isUnit_det _ _ (Matrix.isUnits_det_units (X p).P),
    Matrix.rank_map] at eq
  exact eq.ge.trans (PartI.rank_map_le_rank_map a.dr ι hi (φ p))

/-- The quotient arrow of a map node has full row rank generically. -/
theorem Arrow.rank_map (a : Arrow R n m) (p : P) (agree : a.agrees φ X Y)
    (betti : Function.Surjective a.betti.mulVec)
    (ι : R →+* K) (hi : Function.Injective ι) :
    (a.dr.map ι).rank = Fintype.card m.α := by
  apply le_antisymm (rank_le_card_height _)
  refine le_trans ?_ (a.betti_le_rank p agree ι hi)
  have hr : LinearMap.range a.betti.mulVecLin = ⊤ := LinearMap.range_eq_top.mpr betti
  rw [Matrix.rank, hr, finrank_top, Module.finrank_pi]

/-- The transpose of the inclusion of a comap node has full row rank generically. -/
theorem Arrow.rank_comap (a : Arrow R n m) (p : P) (agree : a.agrees φ X Y)
    (betti : Function.Injective a.betti.mulVec)
    (ι : R →+* K) (hi : Function.Injective ι) :
    (a.dr.transpose.map ι).rank = Fintype.card n.α := by
  change (a.dr.map ι).transpose.rank = _
  rw [rank_transpose]
  apply le_antisymm (rank_le_card_width _)
  refine le_trans ?_ (a.betti_le_rank p agree ι hi)
  have hinj : Function.Injective a.betti.mulVecLin := betti
  rw [Matrix.rank, LinearMap.finrank_range_of_inj hinj, Module.finrank_pi]

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
