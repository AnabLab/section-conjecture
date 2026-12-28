import SectionConjecture.LogBound.SeedEstimates.CanonicalReadings
import SectionConjecture.LogBound.JointPlan.Centres.ScalarDegrees

/-!
# Uniform block degrees for the polynomial readings of a window

The active moving degrees are the numbered degrees of the analytic
frame. The dormant moving degrees are bounded by the Hodge range of
the window. Both scalar ranges depend only on the truncation order.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Bare.Window

open OAI.AlgebraicGeometry.ZilberPink Availability
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open FlagInterpolation JointPlan.Centres JointPlan.Centres.WireSide
open JointPlan.Centres.Restriction MarkedWires

variable {T P ι : Type} [CommRing T] [Tangent.Current] [Finite ι]
    {D : Bare T P ι} {d : Plan D.φ D.root.n D.root.shot D.root.flag}
    (win : D.Window d) {p : P} {I X O : FI} {h t R : ℕ}

local notation "Z₀" => systems D.root.n h t R I X O
local notation "Table" => WireSide.Matrices D.root.n I X O h t R

/-- Fixed before the return, the scalar data and the choice of bases. -/
def degreeBound (R : ℕ) : ℕ :=
  max (2 * R - 1) (max win.N (Finset.univ.sup fun j => (win.deg j).natAbs))

theorem degreeBound_scalar (R : ℕ) : 2 * R - 1 ≤ win.degreeBound R := le_max_left _ _

set_option maxHeartbeats 400000 in
/-- Any nomination of the same table reads the two original moving tapes.
This also applies when the table has been adapted to the row spaces. -/
theorem source_moving_fits {M : Table} (src : win.Source p M) (q : RawBlocks M) :
    Fits (win.degreeBound R) q.activeMoving ∧ Fits (win.degreeBound R) q.dormantMoving := by
  obtain ⟨hp, Q, g, hQ, hd, _, hg, _⟩ := src
  rw [q.eq (BlockBases.raw hQ)]
  change Fits (win.degreeBound R) Q.moving.tape ∧ Fits (win.degreeBound R) Q.dormantMoving.tape
  constructor
  · apply Q.moving.shows.fits_iff.mpr
    rw [hd]
    intro i
    have hm : (win.deg (win.order.symm i)).natAbs ≤ win.degreeBound R :=
      (Finset.le_sup (f := fun j => (win.deg j).natAbs) (Finset.mem_univ (win.order.symm i))).trans
        ((le_max_right _ _).trans (le_max_right _ _))
    simp only [Function.comp_apply]
    omega
  · have e : quiescent (D.root.shot p).H = (D.root.shot p).M.F := quiescent_mu _
    have hF := win.hodge p hp
    rw [← e, hg.read] at hF
    have hN : win.N ≤ win.degreeBound R := (le_max_left _ _).trans (le_max_right _ _)
    exact Q.dormantMoving.shows.fits_iff.mpr
      ((shows_framed g Q.dormantMoving.degree).fits_iff.mp (hF.mono hN))

set_option maxHeartbeats 400000 in
/-- Apply directly to the three conclusions of `DisplayColumns.polynomial_readings`. -/
theorem polynomial_degrees {band : CentralBand} {c : WireSide D.root.n h t R band}
    {H : Ranks.Hodge h t R} {A : HodgeData (Z₀).shape H} {arc : Bool}
    {b : Location A arc} {E : Extension b} {Q : BlockBases Z₀} {j : Fin R}
    (read : Q.Readings c E) (src : ∀ M, Q.Presents M → win.Source p M)
    (full : ∀ k D' i u x n o, scalarVector (W := D.root.n) D' i u x n o ∈ Q.scalar.tape k ↔
      polynomialShear E j (Param.mk 0 D' i u x n o) ∈ dormantBox E k) :
    Q.Degrees (win.degreeBound R) := by
  obtain ⟨ha, hd⟩ := win.source_moving_fits (src _ (Q.presents_matrices 0 0))
    (Q.raw_matrices 0 0)
  obtain ⟨hs, hg⟩ := BlockBases.scalar_degrees read full
  have le := win.degreeBound_scalar R
  exact ⟨Q.moving.shows.fits_iff.mp ha,
    Q.scalar.shows.fits_iff.mp ((Q.scalar.shows.fits_iff.mpr hs).mono le),
    Q.dormantMoving.shows.fits_iff.mp hd,
    Q.dormantScalar.shows.fits_iff.mp ((Q.dormantScalar.shows.fits_iff.mpr hg).mono le)⟩

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Bare.Window
