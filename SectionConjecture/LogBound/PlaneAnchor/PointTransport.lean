import OAI.NumberTheory.Transcendence.IteratedPeriods.Etale.AdicTransport
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Unit
import OAI.NumberTheory.Transcendence.Deep.Artin.EBOps

/-!
# Arithmetic transport of the point unit

The degree-zero Betti unit of the identity family is fixed by arbitrary étale transport.
This is the arithmetic point-panel identification of C2.17 in the plan on issue #2721,
as specified in issue #3423.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative

open CategoryTheory AlgebraicGeometry
open OAI.NumberTheory.Transcendence Cell Arch Deep IteratedPeriods IteratedPeriods.Etale

namespace PointTransport

/-- Pushing a lifted path only changes its endpoints by the canonical identifications. -/
lemma pushPath_heq {S T : Scheme.{0}} {u : T ⟶ S} {x y : S.GeomPt}
    (s : x.Lift u) (t : y.Lift u) (γ : EtPath s.up t.up) :
    HEq (s.pushPath t γ) ((EtSite.map u).sendPath γ) := by
  induction x, s using OverPoint.Lift.induction with | taut z =>
  induction y, t using OverPoint.Lift.induction with | taut w =>
  exact heq_of_eq (OverPoint.Lift.pushPath_taut γ)

/-- The global constant étale class of the identity family. -/
def globalUnit (S : Scheme.{0}) (N : ℕ) : (single (SFT.base S)).Het (ZMod N) 0 :=
  (singleEX (SFT.forget _) (ZMod N) 0 (SFT.base S)).symm (Et.constClass _ 1)

/-- The global constant class compares to the Betti unit at every complex point. -/
lemma EB_globalUnit [ArtinKit] {S : Scheme.{0}} (x : S.pt ℂ) (N : ℕ) :
    (single (SFT.base S)).EB x (ZMod N) 0 (globalUnit S N) = unitB x (ZMod N) 1 := by
  apply (singleB x (ZMod N) 0 (SFT.base S)).injective
  rw [← EB_singleEX, globalUnit, LinearEquiv.apply_symm_apply, singleB_unitB]
  exact Arch.EB_constClass _ _ _

/-- At each finite level the integral lifted unit comes from the global constant class. -/
lemma etLiftZ_unit [ArtinKit] {S : Scheme.{0}} (p : ℕ) [Fact p.Prime]
    {x : S.pt ℂ} (l : (single (SFT.base S)).Leg (toGeomPt x)) (j : ℕ) :
    etLiftZ p 0 l (unitB x ℤ 1) j =
      l.arrow.pullHet (ZMod (p ^ j)) 0 (globalUnit S (p ^ j)) := by
  apply (ArtinKit.EB l.cell (Sp.pt (RingHom.id ℂ)) (p ^ j) 0).injective
  change l.cell.EB _ _ _ (l.cell.BETZ _ p 0
    (l.arrow.pullB ℤ 0 (pt_idC x) (unitB x ℤ 1)) j) = _
  rw [EB_BETZ, cast_leg, castB_unitB, map_one,
    l.arrow.EB_pullHet _ 0 (pt_idC x), EB_globalUnit]

/-- Arbitrary étale paths carry the integral lifted point unit to the point unit. -/
lemma transportTower_unitZ [ArtinKit]
    {S : Scheme.{0}} (h : LisseCohomology (single (SFT.base S)))
    (p : ℕ) [Fact p.Prime] {x y : S.pt ℂ}
    (l : (single (SFT.base S)).Leg (toGeomPt x))
    (m : (single (SFT.base S)).Leg (toGeomPt y))
    (γ : EtPath (toGeomPt x) (toGeomPt y)) :
    (h.transportTower p 0 l m γ).lim (etLiftZ p 0 l (unitB x ℤ 1)) =
      etLiftZ p 0 m (unitB y ℤ 1) := by
  apply ATower.Lim.ext
  intro j
  rw [ATower.Hom.lim_apply, LisseCohomology.transportTower_f, etLiftZ_unit, etLiftZ_unit]
  let s : (toGeomPt x).Lift (𝟙 S) := ⟨x.hom, Category.comp_id _⟩
  let t : (toGeomPt y).Lift (𝟙 S) := ⟨y.hom, Category.comp_id _⟩
  have e : s.pushPath t γ = γ := by
    exact eq_of_heq ((pushPath_heq s t γ).trans
      ((Geom.sendPath_heq EtSite.map_id γ).trans (heq_of_eq (Geom.sendPath_id γ))))
  rw [← e]
  exact h.transportHet_pushPath (p ^ j) 0 l m (Along.isCart_id _) s t γ
    l.arrow (by simp) m.arrow (by simp) (globalUnit S (p ^ j))

end PointTransport

/-- The degree-zero unit of the point has trivial arithmetic transport.
Used to recognize the source of the graph unit as the actual Tate-zero panel. -/
theorem point_transport [ArtinKit]
    {S : Scheme.{0}} (h : LisseCohomology (single (SFT.base S)))
    (p : ℕ) [Fact p.Prime] {x y : S.pt ℂ}
    (l : (single (SFT.base S)).Leg (toGeomPt x))
    (m : (single (SFT.base S)).Leg (toGeomPt y))
    (γ : EtPath (toGeomPt x) (toGeomPt y)) :
    (h.transportTower p 0 l m γ).rat (l.arrow.etLift p 0 (pt_idC x) (unitB x ℚ 1)) =
      m.arrow.etLift p 0 (pt_idC y) (unitB y ℚ 1) := by
  have cast_unit (z : S.pt ℂ) :
      (single (SFT.base S)).castB z 0 ℤ ℚ (unitB z ℤ 1) = unitB z ℚ 1 := by
    rw [castB_unitB, map_one]
  rw [← cast_unit x, ← cast_unit y, cast_etLift, cast_etLift, ATower.Hom.rat_toRat,
    PointTransport.transportTower_unitZ h]

end SectionConjecture.LogBound.PlaneAnchor.Relative
