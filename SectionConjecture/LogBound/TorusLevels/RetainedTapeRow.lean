import SectionConjecture.LogBound.TorusLevels.RetainedConnector

/-!
# Pair the fibres before choosing the samples

The two lifts share the same fixed representative sets across every
later choice of the good indices. The connector ends on the base
of that very pairing. For the translated chart use the identity
on the reindexed coordinates and the chosen Lie slots.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusLevels

noncomputable section

open SAV Filter Topology OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV SmallDivision Vertical Division Complexity Equations JetHeight
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open Projection.Geometry
attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
  [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}
  {σ ρ : Type} {u : σ → l.T.R} {z : ρ → l.T.R} {T : Tower l.sectionAtZero u}
  {A : MarkedJets.Preparation T z} {H : D.ListOnOpen z A.rate A.field A.exponent}
  {B : Disk l.T ℂ_[p]} {t : ℕ}

open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open MarkedDraws
attribute [local instance] Packet.ground Packet.tower

open MarkedCentres PriceRows Scales TorusCharts
attribute [local instance] Minors.field Minors.number Minors.finite

variable {τ : Type} {V : TorusCharts.Values l.T τ} {F : V.Presentation u}
  {L : RationalRows.ListBound H (F.slots ρ f.π.a)} {hv : V.Fits B}
  [Finite σ] [Finite ρ] [Finite τ]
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

variable {d : ℕ} {Y : Roof qbar Set.univ}

open MarkedAgreement MarkedTransfer MarkedLimits
open RowAssembly.Lists

variable {place : Reverse.Place p} {pair : Pair p Y}
  {he : A.rate.exponent + A.exponent ≤ C₁}

variable {O : ℕ → Opens D} {w : ∀ j, Working (O j)}
  {P : ∀ j, ListData r E B t d place pair L hv he (w j)}

open OAI.NumberTheory.Transcendence.Groups JointPlan.Centres TorusSamples

variable (q : Selected P) {ha : r.Affine} {z₀ : Construction.Regime}
    {sel : ℕ → ℕ → ℕ → ℕ}
    (u₀ : ((design ha q.costs z₀).plan.experiments sel).s.Schedule)
    (C : ∀ j, ∀ a : (retained u₀ j).pkt.Label, Centre (retained u₀ j).pkt a H)

attribute [local instance] JointPlan.Centres.Place.field

set_option maxHeartbeats 400000 in
/-- Supply the path and ordinary row hypotheses of the paired tape
on any finite étale cover of the principal open. -/
theorem retained_tape_row [IsAlgClosed k] (E₀ : Type) [CommRing E₀]
    [Algebra (Localization.Away V.den) E₀] [Module.Free (Localization.Away V.den) E₀]
    [Module.Finite (Localization.Away V.den) E₀] [Algebra.Etale (Localization.Away V.den) E₀]
    (graph : RationalJets.ExtendsChange) (smooth : H.Smooth) (M : FI) (R : ℕ)
    (η : Fin (2 * f.π.a) ↪ τ) (ι : Fin (2 * f.π.a) ↪ Slots σ ρ f.π.a)
    (narrow : Narrows (fun j => (P j).frame))
    (hslots : TorusCharts.NonzeroEntries T z hv s)
    (sample : ∀ j, (P (u₀.depth (j + 2))).ReservedAt (retained u₀ j) (C j)
      (thin u₀ j) (result u₀ j) ((Register.retained u₀ r.round).k j)) :
    let ν := retainedEmbedding q u₀ C
    let origin := (Fractions.lift V.den l.T.origin (isUnit_iff_ne_zero.mpr V.regular)).toRingHom
    ∃ Q : LiftPairing (S := Localization.Away V.den) E₀ k,
      Q.common = retainedArgument q u₀ C ∧ (∀ i, Q.arc i = origin) ∧
      (∀ (S : Finset (Localization.Away V.den)) {ε : ℝ}, 0 < ε →
        ∀ᶠ i in atTop, ∀ W : Set (Sol (algebraMap ℤ ℂ) (Localization.Away V.den)),
          (∀ z : Sol (algebraMap ℤ ℂ) (Localization.Away V.den),
            (∀ a ∈ S, dist (z a) (ν i (origin a)) < ε) → z ∈ W) →
          ∃ path : C(unitInterval, W),
            (path 0).val.toRingHom = (ν i).comp origin ∧
            (path 1).val.toRingHom = (ν i).comp (Q.common i)) ∧
      ∀ {good : ℕ → Prop}, (∀ i, good i → (P (u₀.depth (i + 2))).order = R) →
      ∀ b₀ : ∀ i, good i → Reserved.Sample (Reserved.select η ι),
        let row := retainedRow q u₀ C graph smooth M R η ι b₀
        (∀ i hi, (row i hi).chart.pointVariables = Reserved.points (Slots σ ρ f.π.a) τ) ∧
        (∀ i hi, (row i hi).chart.equationGenerators = Reserved.generators (Slots σ ρ f.π.a) τ T.chart.count) ∧
        (∀ i hi, (row i hi).chart.displacement = (b₀ i hi).delta) ∧
        (∀ i hi, (row i hi).chart.ReadOrdinary r.window.toBand ((Register.retained u₀ r.round).k i)) ∧
        (∀ᶠ i in atTop, ∀ hi j, (row i hi).chart.ordinary j ≠ 0) ∧
        ∀ i hi (x : Q.Γ i) j,
          Q.commonAt i (ν i) x (algebraMap (Localization.Away V.den) E₀
            (V.coord (η j)).val) =
          ν i ((row i hi).chart.ordinary ((row i hi).chart.torusAndLie (.inl j))) := by
  intro ν origin
  obtain ⟨pair⟩ := exists_lift_pairing (S := Localization.Away V.den)
    (E := E₀) (retainedArgument q u₀ C) (fun _ => origin)
  let Q : LiftPairing (S := Localization.Away V.den) E₀ k :=
    ⟨retainedArgument q u₀ C, fun _ => origin, pair⟩
  refine ⟨Q, rfl, fun _ => rfl, ?_, ?_⟩
  · intro S ε pos
    exact retained_connector q u₀ C narrow S pos
  intro good order b₀ row
  refine ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    retainedRow_read q u₀ C graph smooth M R η ι sample order b₀,
    retainedRow_nonzero q u₀ C graph smooth M R η ι hslots b₀, ?_⟩
  intro i hi x j
  exact (Q.commonAt i (ν i) x).commutes (V.coord (η j)).val

end
end SectionConjecture.LogBound.TorusLevels
