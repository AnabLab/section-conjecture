import SectionConjecture.LogBound.TorusLevels.Point
import SectionConjecture.LogBound.TorusLevels.Fill

/-!
# Joint frame and receiver identities on a selected list

Lemmas 17.1 and 21.5. The torus entries at a retained
receiver are fixed by the ordinary marked tuple.
-/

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
  {α : Rate T.forms} {K : IntermediateField ℚ k} {e : ℕ}
  {A : MarkedJets.Preparation T z} {H : D.ListOnOpen z A.rate A.field A.exponent}
  {B : Disk l.T ℂ_[p]} {W : Set (D.S → ℂ_[p])} {t i : ℕ}
  {q : ℕ}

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
local instance : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {d : ℕ} {Y : Roof qbar Set.univ}


open MarkedAgreement MarkedTransfer MarkedLimits
open RowAssembly.Lists

variable {place : Reverse.Place p} {pair : Pair p Y}
  {he : A.rate.exponent + A.exponent ≤ C₁}
  {O : ℕ → Opens D} {w : ∀ j, Working (O j)}
  {P : ∀ j, ListData r E B t d place pair L hv he (w j)}

/-- A simultaneous choice from the full catalogues. -/
abbrev Selected (P : ∀ j, ListData r E B t d place pair L hv he (w j)) :=
  Selection r E B t d Y place (fun j => (P j).frame) (fun j => (P j).Verified)

variable (q : Selected P)

/-- Both thermal constraints of each catalogue persist. -/
theorem tested : Tested q.lists pair := fun i j h => (q.satisfies i j h).1

variable {U : Opens D} {u₀ : Working U}
  (b₀ : ListData r E B t d place pair L hv he u₀)
  (v : Level r E B t d Y b₀.frame.plan i)

/-- Use the same centres for all thinnings, outcomes and
representatives. The ordinary and extended frames hold with
the same accuracy and match the same two local tuples. -/
theorem same (X : MarkedAgreement.Plan s c A) (hi : X.Included E)
    (hk : Contains E L.ground.field) (hg : U.W ⊆ X.guard D)
    (h : b₀.Verified i v) :
    ∃ C : ∀ a : v.pkt.Label, Centre v.pkt a H,
      v.params = b₀.params i v.pkt ∧ b₀.Issued i v C ∧
      ∀ (sel : ℕ → ℕ) (o₀ : (v.stage.T.retain sel).experiment.Outcome),
        let v₀ := (v.basePoint sel o₀).2
        (∀ a s₀, r.window.admits a s₀ →
          let m := Real.exp (b₀.tolerance * (r.round.k i : ℝ) ^ s₀)
          OrdinarySamples.Frames (C v₀.1) b₀.order v₀.2.1 m ∧
          TorusSamples.Frames L hv (C v₀.1) b₀.order v₀.2.1 m) ∧
        ∀ ν j, AtIndex v sel o₀ ν j →
          AgreesAt v C sel o₀ ν j ∧ GraphAt L hv v C sel o₀ ν j := by
  obtain ⟨C, ⟨hp, hC, _, hg'⟩, _, hf⟩ := h.2
  refine ⟨C, hp, hC, fun sel o₀ => ⟨fun a s₀ ha =>
    ⟨hf sel o₀ a s₀ ha, hg' sel o₀ a s₀ ha⟩, ?_⟩⟩
  intro ν j hj
  have ht := agreesAt X v C sel o₀ ν hi hg hj
  exact ⟨ht, graphAt L hv _ C _ _ ν hk ht⟩

end
end SectionConjecture.LogBound.TorusLevels
