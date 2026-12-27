import SectionConjecture.LogBound.SeedEstimates.OrdinaryQuotient
import SectionConjecture.LogBound.SeedEstimates.DetectorHorizontal
import SectionConjecture.LogBound.SeedEstimates.PowerMaps
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection.DetectorData

/-!
# Quotient of an ordinary detector on its marked base

Step 5b of #2721, trperiod 1129–1155. Starting with the actual detector,
take the quotient by the image of the residue on one principal refinement.
Both arrows use the original detector coordinates, with the same matrices
for all returns and for the generic horizontal test.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Detector

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Transport Period FlagRealization Function

variable [Tangent.Current] {X : SystemData} {n : FI} {Y : HodgeEstimate n}
    {K : IntermediateField ℚ ℂ} {D : Desk K}

/-- The rational quotient, the ordinary arrows and the generic connection
on the same refinement. The plain target has zero logarithm. -/
structure QuotientData (w : DetectorData X Y) (f : Pass D X.X.H) where
  E : Desk K
  i : D ≤ E
  principal : (Desk.arrow i).Principal
  rank : ℕ
  Q : Panel 2 E (Fin rank)
  q : (((Y.c.panel.pull w.j).pull f).pull (Desk.arrow i)).Map Q
  g : Q.Map ((X.X.V.pull f).pull (Desk.arrow i))
  conn : Coeff K (Fin rank)
  epi : q.Epi
  factor_epi : g.Epi
  factor : g.comp q = (w.π.pull f).pull (Desk.arrow i)
  betti : Exact Y.c.N.mulVec q.β.mulVec
  quotient_map : (onOpen (onOpen (Tate.boundary Y w.j) f) (Desk.arrow i)).LogPanelMap
    (.plain Q) q.β q.dR
  factor_map : (LogPanel.plain Q).LogPanelMap
    (.plain ((X.X.V.pull f).pull (Desk.arrow i))) g.β g.dR
  surj : Surjective (q.dR.map E.val).mulVec
  exact_residue : Exact (((pulledResidue w.j Y.V).map f.ψ).map D.val).mulVec
    (q.dR.map E.val).mulVec
  deRham : g.dR.map E.val * q.dR.map E.val = (w.π.pull f).dR.map D.val
  horizontal : Horizontal (((Y.c.panel.pull w.j).pull f).matrix D.val) conn (q.dR.map E.val)
  factor_horizontal : Horizontal conn ((X.X.V.pull f).matrix D.val) (g.dR.map E.val)

variable {w : DetectorData X Y} {f : Pass D X.X.H}

/-- The two rational matrices compose to the original detector projection. -/
theorem QuotientData.betti_factor (r : QuotientData w f) : r.g.β * r.q.β = w.π.β := by
  rw [← Panel.Map.comp_β, r.factor]
  rfl

/-- Both arrows at each return, including the return of the original detector. -/
theorem QuotientData.agree (r : QuotientData w f) (p : EmbeddingReturn r.E) :
    (Y.shot (w.give ((p.pass (Desk.arrow r.i)).pass f))).Agree (p.shot r.Q)
      r.q.β (r.q.dR.map (r.E.eval p.y)) ∧
    (p.shot r.Q).Agree (((p.pass (Desk.arrow r.i)).pass f).shot X.X.V)
      r.g.β (r.g.dR.map (r.E.eval p.y)) := by
  constructor
  · unfold HodgeEstimate.shot DetectorData.give
    rw [EmbeddingReturn.pass_shot, EmbeddingReturn.pass_shot, EmbeddingReturn.pass_shot]
    exact r.quotient_map.agree p
  · rw [EmbeddingReturn.pass_shot, EmbeddingReturn.pass_shot]
    exact r.factor_map.agree p

/-- A geometric test already supplies the requisite epimorphism killing N. -/
theorem quotient_of_test (w : DetectorData X Y) (f : Pass D X.X.H)
    (sound : X.X.V.Sound) {m : ℕ}
    (test : letI := w.dec; HodgeTest m Y.G w.u w.t w.π) : Nonempty (QuotientData w f) := by
  let := w.dec
  let Z := onOpen (Tate.boundary Y w.j) f
  let C := (pulledResidue w.j Y.V).map f.ψ
  have spin : ResidueComparison Z C := by
    intro y
    rw [f.eval_matrix]
    exact residueComparison_of_boundary w.j Y.c (f.lift y)
  have stable := residue_isSub (Z := Tate.boundary Y w.j) (C := pulledResidue w.j Y.V)
    (T := Tate.twist (Tate.boundary Y w.j)) (Tate.residueMap Y w.j)
  obtain ⟨hc, hp⟩ := detector_horizontal w.j Y.c w.π sound f D.val
  obtain ⟨E, i, r, Q, q, g, G, p, sq, sg, e, b, lq, lg, s, ex, d, hq, hg⟩ :=
    ordinaryQuotient_on_desk (Z := Z) (C := C) (w.π.pull f) test.epi test.kills
      (stable.pull f) spin _ _ hc hp
  exact ⟨⟨E, i, p, r, Q, q, g, G, sq, sg, e, b, lq, lg, s, ex, d, hq, hg⟩⟩

/-- Apply to the selected bounded detector on any ordinary desk. -/
theorem detectorQuotient (w : DetectorData X Y) (f : Pass D X.X.H)
    (good : X.X.Good) {m d k : ℕ} {x : X.X.H.Mark}
    (h : w.SatisfiesBounds m d k x) : Nonempty (QuotientData w f) := by
  let := w.dec
  exact quotient_of_test w f good.sound h.boundedDetector.finds

end

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Detector
