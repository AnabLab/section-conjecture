import SectionConjecture.LogBound.TorusLevels.RetainedConnector
import SectionConjecture.LogBound.TorusSelection.ActualRegister
import SectionConjecture.LogBound.TorusCharts.PairedCentres

/-!
# The retained tape on the translated chart

Pair the full fibres before choosing the good indices and the arc samples.
The common endpoint is the one used by the retained connector. The rows
use the original retained place and the Lie slots of the site.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusLevels

noncomputable section

open SAV Filter Topology OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV SmallDivision Vertical Division Complexity Equations JetHeight
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open Projection.Geometry TorusSelection TorusCharts GenericData
attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Algebra.IsAlgebraic ℚ k] [Algebra k (PadicAlgCl p)]
    {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
    {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
    {b : c.Prepared o.I.u} {f : b.Fixed} {l : o.Charts f.π.toProjector}
    {e : Setup l} {r : Stages f e.exponent}
    {E : IntermediateField f.π.F ℂ_[p]} {s : l.Multiple} {D : s.Ring c}
    {H : D.ListOnOpen (fun a : e.Y => a.val) e.A.rate e.A.field e.A.exponent}
    {B : Disk l.T ℂ_[p]} {t : ℕ}
    {U₀ : ScalarOpen l.φ.W.family} {N : ℕ} {K L' : Type} [Field K] [Field L']
    [Algebra (MvPolynomial (Fin f.π.a) U₀.C.R) K] [Algebra K L']
    {B₀ : TorusCharts.Centre U₀ N K L'} {J I H₀ : Type} {paths : B₀.Paths J I H₀}
    {σ : k →+* ℂ} (chart : paths.OnCover l.sectionAtZero (fun a : e.Y => a.val) σ)

open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open MarkedDraws MarkedCentres PriceRows Scales
attribute [local instance] Packet.ground Packet.tower Minors.field Minors.number Minors.finite
attribute [local instance] TorusSamples.finite
open MeasureTheory VolumeComparison ReceiverCost
open scoped EmbeddingLaw
open Marking Vertical AGp.Mark JointPlan PeriodBoxes Sampling
attribute [local instance] Packet.positive probability

variable [NumberField f.π.F] [Algebra f.π.F ℂ]
attribute [local instance] Model.space Model.prob Model.aux Model.markov
open RowLaws PadicSchanuel.LocalWeights VolumeComparison.PriceSelection
attribute [local instance] Observation.space JointPlan.Source.finite
open RowAssembly PriceBounds CostedLists MarkedSelection
open RowExtension ThermalSamples MarkedCatalogue CatalogueLevels
attribute [local instance] retainedReferenceLaws

open MarkedAgreement MarkedTransfer MarkedLimits RowAssembly.Lists
open OAI.NumberTheory.Transcendence.Groups JointPlan.Centres TorusSamples
attribute [local instance] JointPlan.Centres.Place.field

variable {d : ℕ} {L : RationalRows.ListBound H ((actualPresentation chart).slots e.Y f.π.a)}
    {hv : (actualValues chart).Fits B} {O : ℕ → Opens D} {w : ∀ j, Working (O j)}
    {P : ∀ j, ListData r E B t d e.g.place e.pair L hv le_rfl (w j)}
    (q : Selected P) {ha : r.Affine} {z₀ : Construction.Regime}
    {sel : ℕ → ℕ → ℕ → ℕ}
    (u₀ : ((design ha q.costs z₀).plan.experiments sel).s.Schedule)
    (C : ∀ j, ∀ a : (retained u₀ j).pkt.Label, MarkedCentres.Centre (retained u₀ j).pkt a H)

set_option maxHeartbeats 400000 in
/-- Use the cover instances from `B₀.cover_properties chart.P`. The result
after `order` and `b₀` gives the row inputs of `CentralPlan.tape_tests`,
with the identity embedding of the equation generators. -/
theorem actual_tape_row
    [Module.Free (Localization.Away chart.P.d) (chart.P.Cover B₀.ring)]
    [Module.Finite (Localization.Away chart.P.d) (chart.P.Cover B₀.ring)]
    [Algebra.Etale (Localization.Away chart.P.d) (chart.P.Cover B₀.ring)]
    (graph : RationalJets.ExtendsChange) (smooth : H.Smooth) (M : FI) (R : ℕ)
    (lie : Fin (2 * f.π.a) ↪ e.Y ⊕ Fin f.π.a)
    (narrow : Narrows (fun j => (P j).frame))
    (hslots : TorusCharts.NonzeroEntries e.T (fun a : e.Y => a.val) hv s)
    (sample : ∀ j, (P (u₀.depth (j + 2))).ReservedAt (retained u₀ j) (C j)
      (thin u₀ j) (result u₀ j) ((Register.retained u₀ r.round).k j)) :
    let ν := retainedEmbedding q u₀ C
    let η := Function.Embedding.refl (Fin (2 * f.π.a))
    let ι := lie.trans (Function.Embedding.inr (α := e.Y))
    ∃ Q : LiftPairing (S := Localization.Away chart.P.d) (chart.P.Cover B₀.ring) k,
      Q.common = retainedArgument q u₀ C ∧ (∀ i, Q.arc i = chart.P.zeroPoint) ∧
      (∀ (S : Finset (Localization.Away chart.P.d)) {ε : ℝ}, 0 < ε →
        ∀ᶠ i in atTop, ∀ W : Set (Sol (algebraMap ℤ ℂ) (Localization.Away chart.P.d)),
          (∀ z : Sol (algebraMap ℤ ℂ) (Localization.Away chart.P.d),
            (∀ a ∈ S, dist (z a) (ν i (chart.P.zeroPoint a)) < ε) → z ∈ W) →
          ∃ path : C(unitInterval, W),
            (path 0).val.toRingHom = (ν i).comp chart.P.zeroPoint ∧
            (path 1).val.toRingHom = (ν i).comp (Q.common i)) ∧
      ∀ {good : ℕ → Prop}, (∀ i, good i → (P (u₀.depth (i + 2))).order = R) →
      ∀ b₀ : ∀ i, good i → Reserved.Sample (Reserved.select η ι),
        let row : ∀ i, good i → Reserved.Row (e.gateSystems M d R).shape
            (2 * f.π.a) R (LiftPairing.place ν i) :=
          retainedRow q u₀ C graph smooth M R η ι b₀
        (∀ i hi, (row i hi).chart.pointVariables = e.gatePoints) ∧
        (∀ i hi, (row i hi).chart.equationGenerators = e.gateGenerators) ∧
        (∀ i hi, (row i hi).chart.displacement = (b₀ i hi).delta) ∧
        (∀ i hi, (row i hi).chart.ReadOrdinary r.window.toBand ((Register.retained u₀ r.round).k i)) ∧
        (∀ᶠ i in atTop, ∀ hi j, (row i hi).chart.ordinary j ≠ 0) ∧
        ∀ i hi (x : Q.Γ i) j,
          Q.commonAt i (ν i) x (algebraMap (Localization.Away chart.P.d) (chart.P.Cover B₀.ring)
            (chart.P.values.coord (chartIndex (f := f) j)).val) =
          ν i ((row i hi).chart.ordinary ((row i hi).chart.torusAndLie (.inl j))) := by
  intro ν η ι
  obtain ⟨pair⟩ := exists_lift_pairing (S := Localization.Away chart.P.d)
    (E := chart.P.Cover B₀.ring) (retainedArgument q u₀ C) (fun _ => chart.P.zeroPoint)
  let Q : LiftPairing (S := Localization.Away chart.P.d) (chart.P.Cover B₀.ring) k :=
    ⟨retainedArgument q u₀ C, fun _ => chart.P.zeroPoint, pair⟩
  refine ⟨Q, rfl, fun _ => rfl, ?_, ?_⟩
  · intro S ε pos
    exact retained_connector q u₀ C narrow S pos
  intro good order b₀ row
  refine ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    retainedRow_read q u₀ C graph smooth M R η ι sample order b₀,
    retainedRow_nonzero q u₀ C graph smooth M R η ι hslots b₀, ?_⟩
  intro i hi x j
  exact (Q.commonAt i (ν i) x).commutes (chart.P.values.coord (chartIndex (f := f) j)).val

end
end SectionConjecture.LogBound.TorusLevels
