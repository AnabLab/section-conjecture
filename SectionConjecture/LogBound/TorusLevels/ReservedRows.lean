import SectionConjecture.LogBound.JointPlan.Centres.BasisOutput
import SectionConjecture.LogBound.TorusExpansion.BranchSamples
import SectionConjecture.LogBound.JointPlan.Centres.RetainedLocations
import SectionConjecture.LogBound.JointPlan.Centres.FixedReference
import SectionConjecture.LogBound.TorusSamples.ReferenceRows
import SectionConjecture.LogBound.TorusLevels.RetainedReserved

/-!
# A common reference on the retained torus levels

Lemma 17.1 and trrank 7–38, 235–268. Keep the packet, centre and
embedding of the retained row. The ordinary chart and the displacement
series are shared at each good index. The rank comparisons work for
every lift in the given family of path markings.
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
local instance retainedReferenceLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds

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

/-- The complex place at the actual label of the retained outcome. -/
def retainedPlace (j : ℕ) : JointPlan.Centres.Place :=
  let b := ((retained u₀ j).basePoint (thin u₀ j) (result u₀ j)).2
  Place.ofEmbedding (b.2.1.comp (C j b.1).ext.toQ)

variable (graph : RationalJets.ExtendsChange) (smooth : H.Smooth) (M : FI) (R : ℕ)
    (η : Fin (2 * f.π.a) ↪ τ) (ι : Fin (2 * f.π.a) ↪ Slots σ ρ f.π.a)
    {ok : ℕ → Prop}

/-- The order and columns are fixed. At a given index the marking
may vary over the full fibre, with the same arc on every lift. -/
def retainedRow (U : ∀ j, ok j → Reserved.Sample (Reserved.select η ι)) (j : ℕ) (hj : ok j) :
    Reserved.Row (FactorialColumns.systems (Reserved.points (Slots σ ρ f.π.a) τ)
      (Reserved.generators (Slots σ ρ f.π.a) τ T.chart.count) M (2 * f.π.a) d R).shape
      (2 * f.π.a) R (retainedPlace q u₀ C j) :=
  let b := ((retained u₀ j).basePoint (thin u₀ j) (result u₀ j)).2
  let J := reservedChart L hv graph smooth (C j b.1) b.2.1 M d R η ι (U j hj).delta (U j hj).delta_zero
  { chart := J.withOutput _
    outputVariables := FactorialColumns.outputSpace (Reserved.points (Slots σ ρ f.π.a) τ)
    outputCoordinates := FactorialColumns.coordinates (Reserved.points (Slots σ ρ f.π.a) τ)
    outputColumns := Equiv.refl _ }

variable (sample : ∀ j, (P (u₀.depth (j + 2))).ReservedAt (retained u₀ j) (C j)
        (thin u₀ j) (result u₀ j) ((Register.retained u₀ r.round).k j))
    (order : ∀ j, ok j → (P (u₀.depth (j + 2))).order = R)
    (ultra : Ultrafilter ℕ) (hok : ∀ᶠ j in ultra.toFilter, ok j)

attribute [local instance] JointPlan.Centres.Place.field

theorem retainedRow_card (U : ∀ j, ok j → Reserved.Sample (Reserved.select η ι))
    (j : ℕ) (hj : ok j) :
    Nat.card (retainedRow q u₀ C graph smooth M R η ι U j hj).chart.pointVariables.α =
      Nat.card (Slots σ ρ f.π.a ⊕ τ) := by
  apply congrArg Nat.card
  rfl

include sample order in
theorem retainedRow_read (U : ∀ j, ok j → Reserved.Sample (Reserved.select η ι))
    (j : ℕ) (hj : ok j) :
    (retainedRow q u₀ C graph smooth M R η ι U j hj).chart.ReadOrdinary r.window.toBand
      ((Register.retained u₀ r.round).k j) := by
  have h := order j hj
  subst R
  exact (sample j).ordinary

/-- The arc branch at the marked time has already been shifted by the Lie value. -/
def retainedBranches (U : ∀ j, ok j → Reserved.Sample (Reserved.select η ι))
    (j : ℕ) (hj : ok j)
    (common : Fin (2 * f.π.a) → MvPowerSeries (Fin (2 * f.π.a)) ℂ)
    (inv : Bool → Matrix (Fin (2 * f.π.a)) (Fin (2 * f.π.a)) ℂ) :
    (retainedRow q u₀ C graph smooth M R η ι U j hj).chart.Branches where
  point := (U j hj).point
  log b := if b then (U j hj).log else common
  inverse := inv
  graph := (U j hj).graph

include sample order hok in
/-- The arithmetic time and the sampled time are independent. On each
retained row there is one displacement series and one shifted logarithm
for the whole fibre. The choice of common branch and of the two inverse
period matrices may be made after the representative has been selected. -/
theorem reserved_locations (hR : 0 < R) (Γ : ℕ → Type) (hΓ : ∀ j, ok j → Nonempty (Γ j))
    (path : ∀ j, ok j → Γ j → Reserved.Paths (2 * f.π.a))
    (U : ∀ j, ok j → Reserved.Sample (Reserved.select η ι)) :
    let row := retainedRow q u₀ C graph smooth M R η ι U
    let g := fun j hj x => (row j hj).mark (even_two_mul f.π.a) (path j hj x)
    ∃ i hi x, let b := g i hi x
      (b.initial d).omitted = 0 ∧
      ∀ᶠ j in ultra.toFilter, ∀ hj y,
        let z := g j hj y
        ∃ (r₀ : b.chart.SameRanks z.chart) (h : z.omitted d = b.omitted d),
          let A := b.data z d 0 0 0 0 0 r₀ h hR
          A.jets.atPlace (retainedPlace q u₀ C j) ∧
          OrdinaryAt r.window.toBand ((Register.retained u₀ r.round).k j) R
            A.jets.ordinary A.jets.ordinaryEquationColumn A.jets.embedding ∧
          ∀ {a : ℕ} {θ : ℂ}, 0 < a → θ ≠ 0 →
            ∀ (common : Fin (2 * f.π.a) → MvPowerSeries (Fin (2 * f.π.a)) ℂ)
              (inv : Bool → Matrix (Fin (2 * f.π.a)) (Fin (2 * f.π.a)) ℂ),
              let l := retainedBranches q u₀ C graph smooth M R η ι U j hj common inv
              l.Realized b z d r₀ h hR a θ (U j hj).time := by
  intro row g
  obtain ⟨i, hi, x, hz, ht⟩ := Reserved.Row.locations d (even_two_mul f.π.a) ultra hok
    row (Nat.card (Slots σ ρ f.π.a ⊕ τ)) (retainedRow_card q u₀ C graph smooth M R η ι U)
    hΓ path hR (retainedRow_read q u₀ C graph smooth M R η ι sample order U)
  refine ⟨i, hi, x, hz, ?_⟩
  filter_upwards [ht] with j h hj y
  obtain ⟨r₀, he, hp, hor, hl⟩ := h hj y
  refine ⟨r₀, he, hp, hor, ?_⟩
  intro a θ ha hθ common inv l
  exact hl ha hθ (U j hj).ne_zero l

end
end SectionConjecture.LogBound.TorusLevels
