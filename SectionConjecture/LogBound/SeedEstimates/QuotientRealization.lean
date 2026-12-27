import SectionConjecture.LogBound.SeedEstimates.DetectorPeel
import SectionConjecture.LogBound.SeedEstimates.DetectorQuotient
import SectionConjecture.LogBound.SeedEstimates.RealizesOn
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.CommonSpread
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.Basic

/-!
# Ordinary Laurent realization on the detector quotient

For #2721 and #3672, trperiod 1129–1155, step 5b. Append the quotient
arrow directly to the three maps recovering the active detector. Its
logarithm may be nonzero. Only the quotient is used as a plain object.
Each slope may be chosen on its own pointed refinement of the quotient
desk. The generic quotient matrix is unchanged across these refinements.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Detector.QuotientData

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Transport Period FlagRealization Ordinary
open scoped LaurentSeries

variable [Tangent.Current] {K : IntermediateField ℚ ℂ}
    {X : SystemData} {n : FI} {Y : HodgeEstimate n} {w : DetectorData X Y}
    {D : Desk K} {f : Pass D X.X.H} (Q : QuotientData w f)

/-- Pass to the same detector on the refinement supporting the ray. -/
def rayPass {B : Desk K} (j : Q.E ≤ B) : Pass B X.X.H :=
  f.comp (Desk.arrow (Q.i.trans j))

/-- The Betti matrix is fixed. The de Rham matrix is pulled back from E. -/
def arrow {B : Desk K} (j : Q.E ≤ B) : Arrow B.A n (FI.of (Fin Q.rank)) :=
  ⟨Q.q.dR.map (Desk.arrow j).ψ, Q.q.β⟩

/-- Every return respects period, dyadic transport, Hodge structure
and logarithm, with the original logarithm at the recovered vertex. -/
theorem arrow_agrees {B : Desk K} (j : Q.E ≤ B) :
    (Q.arrow j).agrees (fun v : EmbeddingReturn B => B.eval v.y)
      (shot w (Q.rayPass j)) (fun v => v.shot (Q.Q.pull (Desk.arrow j))) := by
  intro v
  change (shot w (Q.rayPass j) v).Agree (v.shot (Q.Q.pull (Desk.arrow j)))
    Q.q.β ((Q.q.dR.map (Desk.arrow j).ψ).map (B.eval v.y))
  rw [← EmbeddingReturn.pass_shot, Pass.eval_matrix, rayPass, Desk.arrow_trans]
  exact (Q.agree (v.pass (Desk.arrow j))).1

variable {P : Desk K → Prop} {ok : Inputs P} (e : P Q.E)
    {m d k : ℕ} (i : Starts X)

/-- The one plain object used in the routed test, independent of the slope. -/
def obj (e : P Q.E) : Object P (Fin Q.rank) := ⟨⟨Q.E,e⟩,Q.Q⟩

/-- Use the actual pair and append one epimorphism on its desk. Taking
the image in a category of plain objects would require the recovered
detector to be plain even before taking the quotient. -/
theorem realizesOn (mono : i.Mono) (h : w.SatisfiesBounds m d k (f.lift D.zero))
    {V : Subtype P} (j : Q.E ≤ V.1) {c : V.1.A} (r : Ray w (Q.rayPass j) w.t c)
    (reg : r.Regular) (accepted : ok V r.input) :
    RealizesOn ok (Q.obj e) ((r.active K V.1.val).F.map (castL (Q.q.dR.map Q.E.val))) V := by
  let := w.dec
  have same : (Q.rayPass j).lift V.1.zero = f.lift D.zero := by
    change f.lift ((Desk.arrow (Q.i.trans j)).lift V.1.zero) = _
    rw [Desk.arrow_zero]
  have bounds : w.SatisfiesBounds m d k ((Q.rayPass j).lift V.1.zero) := same.symm ▸ h
  have test := bounds.boundedDetector.finds
  have a := actions (Q.rayPass j) test.epi test.kills mono
  obtain ⟨W,hw⟩ := r.strict a
  have root : WeightAt (shot w (Q.rayPass j)) W := hw.1
  have agree := Q.arrow_agrees j
  have good := (reg K V.1.val).1.good.map
    ((surjective_mulVec_map_iff _ (algebraMap K K⸨X⸩)).mpr Q.surj)
  refine ⟨good, j, _, (r.plan a).map (Q.arrow j) agree Q.epi,
    W.map Q.q.β, ?_, ⟨?_, W, hw, rfl⟩, ?_⟩
  · change (r.recovered i K V.1.val).map
      (castL ((Q.q.dR.map (Desk.arrow j).ψ).map V.1.val)) = _
    rw [Desk.val_matrix, r.recovered_eq V.1.val reg a bounds.boundedGauge.adapts
      test.epi mono (algebraMap K ℂ) V.1.zero V.1.embed_comp]
  · intro v p
    rw [ModuleFlag.scale_map, ModuleFlag.map, root v p]
    exact (agree v).M.triple.strictW_surj (shot w (Q.rayPass j) v).M.opposed
      (v.shot (Q.Q.pull (Desk.arrow j))).M.opposed
      ((surjective_mulVec_map_iff ..).mpr Q.epi) (-p)
  · intro s hs
    obtain rfl := List.mem_singleton.mp (show s ∈ [r.input] from hs)
    exact accepted

/-- The image of the actual active flag is realized on the fixed quotient. -/
theorem realizes (mono : i.Mono) (h : w.SatisfiesBounds m d k (f.lift D.zero))
    {V : Subtype P} (j : Q.E ≤ V.1) {c : V.1.A} (r : Ray w (Q.rayPass j) w.t c)
    (reg : r.Regular) (accepted : ok V r.input) :
    Realizes ok (Q.obj e) ((r.active K V.1.val).F.map (castL (Q.q.dR.map Q.E.val))) :=
  (Q.realizesOn e i mono h j r reg accepted).realizes

/-- The Laurent realizability conjunct of the tests for
`CompatibleOperator.routed`. The Griffiths condition is separate. -/
theorem laurent [IsDirectedOrder (Subtype P)] (M : Model ok)
    (mono : i.Mono) (h : w.SatisfiesBounds m d k (f.lift D.zero))
    (F : K → ModuleFlag K⸨X⸩ n)
    (rays : ∀ b : K, ∃ (V : Subtype P) (j : Q.E ≤ V.1) (c : V.1.A)
      (r : Ray w (Q.rayPass j) w.t c), V.1.val c = b ∧ r.Regular ∧ ok V r.input ∧
        F b = (r.active K V.1.val).F) :
    ∀ b, M.C.LR (M.obj (Q.obj e)) ((F b).map (castL (Q.q.dR.map Q.E.val))) := by
  intro b
  obtain ⟨V,j,c,r,_,reg,accepted,eq⟩ := rays b
  rw [eq, M.laurent]
  exact Q.realizes e i mono h j r reg accepted

end

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Detector.QuotientData
