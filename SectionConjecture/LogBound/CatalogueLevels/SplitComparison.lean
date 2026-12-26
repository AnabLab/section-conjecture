import SectionConjecture.LogBound.JointPlan.Centres.SplitLong
import SectionConjecture.LogBound.CatalogueLevels.ProductComparison

/-!
# Comparing the assembled paired points with the full physical readings

Apply the two representative results on the same measured layer.
One event works on both lists and on every retained good lift.
See trrank 293–360 and trwindow 92–122.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.JointPlan.Frame

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds
open Nonstandard Grid ValuedLattice Filter Topology
open Active Active.Stage Realization MeasuredFlags Centres ProbeReadings ProbeProducts
open scoped Alphabet

attribute [local instance] Frame.finite Lifts.finite Wires.mainA Wires.mainB Wires.arcA Wires.arcB
  MarkedWires.Family.first MarkedWires.Family.second

variable {V : Flags.Survey} {sch : V.Schedule} {Q : GridInputs.Input sch} {N : ℕ}
  {vr : Grid.Rates} {Z : MarkedWires.Systems} {h d : ℕ}

section

variable (f : Frame Z.shape h d) (G : GridInputs.Layer Q N vr)
  (P : ℕ) (u : ℕ → ℕ) (σ : ℕ → ℝ) (width ε : ℝ)
  (B : ∀ i, f.Γ i → LongBlocks Z)

/-- The common point on one lift before chart changes. -/
def splitCommon (i : ℕ) (x : f.Γ i) : f.CommonAt Q width ε i :=
  splitProduct f.common ((Z.shape.format width).levels ε) Q P G.sheet u σ i
    (f.mainFlags i x) (B i x)

/-- The arc point on the same lift before chart changes. -/
def splitArc (i : ℕ) (x : f.Γ i) : f.ArcAt Q width ε i :=
  splitProduct f.arc ((Z.shape.format width).levels ε) Q P G.sheet u σ i
    (f.arcFlags i x) (B i x)

end

namespace LayerDistances

variable {R t : ℕ} {width ε : ℝ} {σ : ℕ → ℝ} {b : Scales.Band}
    {f : Frame Z.shape h d} {u v : ℕ → ℕ}
    {G : GridInputs.Layer Q N vr} {D : f.LayerDistances Q G width ε σ t}

/-- The two ordinary arrays assembled from the raw blocks have the same
measured readings as the prescribed arrays up to any positive tolerance. -/
theorem OnPhysical.dist_splitProducts (hp : D.OnPhysical u v b R) (H : Ranks.Hodge h d R)
    (sq : ∀ i, u i = sch.scale i ^ 2) (hu : StrictMono u) (hv : StrictMono v)
    {P : ℕ} (hP : P + 1 ≤ N) (hr : f.Ranged P Q.Z.U)
    (B A : ∀ i, f.Γ i → LongBlocks Z)
    (hb : ∀ᶠ i in Q.Z.U.toFilter, ∀ x ∈ f.good i,
      (B i x).Reads (f.mainFlags i x) ∧ (A i x).Reads (f.arcFlags i x))
    {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ i in Q.Z.U.toFilter, ∀ x ∈ f.good i,
      dist (f.splitCommon G P u σ width ε B i x) (D.common i x) ≤
        δ * (ScaleCap.width * √(Real.log (Q.Z.K.height i))) ∧
      dist (f.splitArc G P u σ width ε A i x) (D.arc i x) ≤
        δ * (ScaleCap.width * √(Real.log (Q.Z.K.height i))) := by
  refine hp.dist_products H sq hu hv
    (f.splitCommon G P u σ width ε B) (f.splitArc G P u σ width ε A) ?_ ?_ hd
  · exact splitProduct_reps f.common width ε Q sq G hP f.good f.mainFlags B
      (hb.mono fun i hi x hx => (hi x hx).1)
      (hr.marker.mono fun i hi x hx j => (hi x hx j).1)
      (hr.flags.mono fun i hi x hx => ⟨(hi x hx).1, (hi x hx).2.1⟩) σ
  · exact splitProduct_reps f.arc width ε Q sq G hP f.good f.arcFlags A
      (hb.mono fun i hi x hx => (hi x hx).2)
      (hr.marker.mono fun i hi x hx j => (hi x hx j).2)
      (hr.flags.mono fun i hi x hx => ⟨(hi x hx).2.2.1, (hi x hx).2.2.2⟩) σ

end LayerDistances

end

end SectionConjecture.LogBound.JointPlan.Frame
