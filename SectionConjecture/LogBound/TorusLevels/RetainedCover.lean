import SectionConjecture.LogBound.TorusLevels.RetainedPointUnits
import SectionConjecture.LogBound.JointPlan.Centres.LiftPairing

/-!
# The full cover at the retained algebraic argument and the arc origin

Keep the actual marked root, its embedding and its ordinary coordinates
when choosing the pair of representative sets over the principal chart.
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

variable (graph : RationalJets.ExtendsChange) (smooth : H.Smooth) (M : FI) (R : ℕ)
    (η : Fin (2 * f.π.a) ↪ τ) (ι : Fin (2 * f.π.a) ↪ Slots σ ρ f.π.a)
    {ok : ℕ → Prop}

attribute [local instance] JointPlan.Centres.Place.field


/-- The common point on the principal open before complex displacement. -/
def retainedArgument (j : ℕ) : Localization.Away V.den →+* k :=
  let a := ((retained u₀ j).basePoint (thin u₀ j) (result u₀ j)).2.1
  let g := (C j a).g
  let N := r.level (MarkedLimits.index u₀ j)
  (Fractions.lift V.den (g.q N) (TorusCharts.marked_unit hv g N)).toRingHom

/-- No extension of the place is made after the ordinary test. -/
def retainedEmbedding (j : ℕ) : k →+* ℂ := (retainedPlace q u₀ C j).embedding

set_option maxHeartbeats 400000 in
theorem retained_cover [IsAlgClosed k] (E₀ : Type) [CommRing E₀] [Nontrivial E₀]
    [Algebra (Localization.Away V.den) E₀] [Module.Free (Localization.Away V.den) E₀]
    [Module.Finite (Localization.Away V.den) E₀] [Algebra.Etale (Localization.Away V.den) E₀]
    (hslots : TorusCharts.NonzeroEntries T z hv s)
    (sample : ∀ j, (P (u₀.depth (j + 2))).ReservedAt (retained u₀ j) (C j)
      (thin u₀ j) (result u₀ j) ((Register.retained u₀ r.round).k j))
    (order : ∀ j, ok j → (P (u₀.depth (j + 2))).order = R)
    (U : ∀ j, ok j → Reserved.Sample (Reserved.select η ι)) :
    let ν := retainedEmbedding q u₀ C
    let row := retainedRow q u₀ C graph smooth M R η ι U
    let origin := (Fractions.lift V.den l.T.origin (isUnit_iff_ne_zero.mpr V.regular)).toRingHom
    ∃ Q : LiftPairing (S := Localization.Away V.den) E₀ k,
      Q.common = retainedArgument q u₀ C ∧ Q.arc = (fun _ => origin) ∧
      (∀ j, Nonempty (Q.Γ j)) ∧
      (∀ j, LiftPairing.place ν j = retainedPlace q u₀ C j) ∧
      (∀ j hj, (row j hj).chart.ReadOrdinary r.window.toBand ((Register.retained u₀ r.round).k j)) ∧
      (∀ᶠ j in atTop, ∀ hj i, (row j hj).chart.ordinary i ≠ 0) ∧
      ∀ j hj (x : Q.Γ j) i,
        let t := algebraMap (Localization.Away V.den) E₀ (V.coord (η i)).val
        Q.commonAt j (ν j) x t =
          ν j ((row j hj).chart.ordinary ((row j hj).chart.torusAndLie (.inl i))) ∧
        Q.arcAt j (ν j) x t = ν j (V.atOrigin (η i)) := by
  intro ν row origin
  obtain ⟨equiv⟩ := exists_lift_pairing (E := E₀) (retainedArgument q u₀ C) (fun _ => origin)
  let Q : LiftPairing (S := Localization.Away V.den) E₀ k :=
    ⟨retainedArgument q u₀ C, fun _ => origin, equiv⟩
  refine ⟨Q, rfl, rfl, fun j => LiftPairing.fibreNonempty (Q.common j), fun _ => rfl,
    retainedRow_read q u₀ C graph smooth M R η ι sample order U,
    retainedRow_nonzero q u₀ C graph smooth M R η ι hslots U, ?_⟩
  intro j hj x i t
  exact ⟨(Q.commonAt j (ν j) x).commutes (V.coord (η i)).val,
    (Q.arcAt j (ν j) x).commutes (V.coord (η i)).val⟩

end
end SectionConjecture.LogBound.TorusLevels
