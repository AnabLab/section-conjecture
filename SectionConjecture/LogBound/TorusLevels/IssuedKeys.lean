import SectionConjecture.LogBound.TorusLevels.Squares
import SectionConjecture.LogBound.MarkedCatalogue.PrescribedKeys

/-!
# Identify the prescribed readings on the retained torus list

Theorem 19.1, §23.8 and Proof-PrescribedRows §§7, 9. A certificate of how the raw
program was made exposes its original marked table. On the retained sequence use
the centres of the graph test, the actual thinning and the actual outcome.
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
local instance issuedSpaceLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {d : ℕ} {Y : Roof qbar Set.univ}

open MarkedAgreement MarkedTransfer MarkedLimits
open RowAssembly.Lists

variable {place : Reverse.Place p} {pair : Pair p Y}
  {he : A.rate.exponent + A.exponent ≤ C₁}

namespace ListData

variable {U : Opens D} {u₀ : Working U} (b₀ : ListData r E B t d place pair L hv he u₀)

variable (i : ℕ) (ht : b₀.threshold ≤ i) (hw : Accurate r D b₀.watch i)
  (P : Packet r E D B U.W t i u₀.w.q) (C : ∀ a : P.Label, Centre P a H)

/-- The list at this packet and these centres is built from the indicated
prescription, including the original table and both price estimates. -/
structure Writing where
  rows : Prescribed u₀.w P d (b₀.params i P) Y b₀.capacity
  loss :
    let _ := place.valuation
    rows.LossReads place.phases (baseLevel (b₀.base i P C).level C b₀.order pair).cloud
  written :
    let _ := place.valuation
    ∃ h₁ h₂, b₀.program i ht hw P C =
      ⟨rows.series place.phases, rows.table place.phases _ loss, h₁, h₂⟩

variable {b₀ i ht hw P C}

/-- Exactly the level with the prescribed report positions, before any
selection or choice of a sample. -/
def Writing.level (g : b₀.Writing i ht hw P C) : Level r E B t d Y b₀.frame.plan i :=
  let _ := place.valuation
  let a := (baseLevel (b₀.base i P C).level C b₀.order pair).cloud
  ⟨P, b₀.params i P, augmented a (g.rows.series place.phases),
    (g.rows.table place.phases a g.loss).reports⟩

theorem Writing.level_eq (g : b₀.Writing i ht hw P C) :
    g.level = b₀.level i ht hw P C := by
  let _ := place.valuation
  obtain ⟨h₁, h₂, h⟩ := g.written
  unfold ListData.level bundle
  rw [h]
  rfl

variable (b₀) (v : Level r E B t d Y b₀.frame.plan i) (t₁ : ℕ → ℕ)
  (u₁ : (v.stage.T.retain t₁).experiment.Outcome)

/-- The prescriptions used for all of the actual packets and centres of this list. -/
abbrev Recipes := ∀ i ht hw p C, b₀.Writing i ht hw p C

/-- The two frame estimates and the receiver equations use the same centres. -/
def Matched (C : ∀ a : v.pkt.Label, Centre v.pkt a H) : Prop :=
  let v₀ := (v.basePoint t₁ u₁).2
  (∀ a s₀, r.window.admits a s₀ →
    let m := Real.exp (b₀.tolerance * (r.round.k i : ℝ) ^ s₀)
    OrdinarySamples.Frames (C v₀.1) b₀.order v₀.2.1 m ∧
    TorusSamples.Frames L hv (C v₀.1) b₀.order v₀.2.1 m) ∧
  ∀ ν j₀, AtIndex v t₁ u₁ ν j₀ →
    AgreesAt v C t₁ u₁ ν j₀ ∧ GraphAt L hv v C t₁ u₁ ν j₀

/-- Identification with the specified prescription at the centres witnessing the graph
equations. This remembers the choice of prescription even if the report map is not
injective. -/
def Recovered (g : b₀.Recipes) : Prop :=
  StrictMono t₁ ∧ (∀ᶠ l in u₁.cloud, IsSquare (t₁ (u₁.index l) + 1)) ∧
  ∃ C : ∀ a : v.pkt.Label, Centre v.pkt a H,
    (∃ ht hw, (g i ht hw v.pkt C).level = v) ∧ b₀.Matched v t₁ u₁ C

theorem recovered_of_verified (X : MarkedAgreement.Plan s c A) (hi : X.Included E)
    (hk : Contains E L.ground.field) (hg : U.W ⊆ X.guard D)
    (g : b₀.Recipes)
    (hv' : b₀.Verified i v) (ht₁ : StrictMono t₁)
    (hsq : ∀ᶠ l in u₁.cloud, IsSquare (t₁ (u₁.index l) + 1)) :
    b₀.Recovered v t₁ u₁ g := by
  obtain ⟨C, _, ⟨ht, hw, h⟩, hf⟩ := same b₀ v X hi hk hg hv'
  exact ⟨ht₁, hsq, C, ⟨ht, hw, (g i ht hw v.pkt C).level_eq.trans h⟩, hf t₁ u₁⟩

variable {b₀ v t₁ u₁}

/-- Eliminate issuance before taking any keys. In the remaining goal the outcomes
live on the augmented marked cloud and the reports reduce to `Prescribed.table`.
There is no transport of individual probe labels or observations. -/
theorem Recovered.induction {g : b₀.Recipes} (h : b₀.Recovered v t₁ u₁ g)
    (R : ∀ (v : Level r E B t d Y b₀.frame.plan i) (t₁ : ℕ → ℕ),
      (v.stage.T.retain t₁).experiment.Outcome → Prop)
    (step : ∀ ht hw p C,
      let v := (g i ht hw p C).level
      ∀ t₁ (u₁ : (v.stage.T.retain t₁).experiment.Outcome), StrictMono t₁ →
        (∀ᶠ l in u₁.cloud, IsSquare (t₁ (u₁.index l) + 1)) →
        b₀.Matched v t₁ u₁ C → R v t₁ u₁) :
    R v t₁ u₁ := by
  obtain ⟨ht₁, hsq, C, ⟨ht, hw, he⟩, hC⟩ := h
  have transfer (p : Packet r E D B U.W t i u₀.w.q) (C : ∀ a : p.Label, Centre p a H)
      (v : Level r E B t d Y b₀.frame.plan i) (he : (g i ht hw p C).level = v) :
      ∀ t₁ (u₁ : (v.stage.T.retain t₁).experiment.Outcome), StrictMono t₁ →
        (∀ᶠ l in u₁.cloud, IsSquare (t₁ (u₁.index l) + 1)) →
        b₀.Matched v t₁ u₁ (congrArg Level.pkt he ▸ C) → R v t₁ u₁ := by
    cases he
    exact step ht hw p C
  exact transfer v.pkt C v he t₁ u₁ ht₁ hsq hC

end ListData

variable {O : ℕ → Opens D} {w : ∀ j, Working (O j)}
  {P : ∀ j, ListData r E B t d place pair L hv he (w j)}

open Construction

/-- Recover the actual table on the retained list. The same centres give
the two frame estimates and the receiver equations on the original outcome.
After eliminating the level equality one can apply `Prescribed.Strikes.menu`
and `Prescribed.Strikes.blocks` at these very cloud indices. -/
theorem retained_issued (q : Selected P) {ha : r.Affine} {z₀ : Regime}
    {sel : ℕ → ℕ → ℕ → ℕ} (hs : (design ha q.costs z₀).plan.Selected sel)
    (o₀ : ((design ha q.costs z₀).plan.experiments sel).s.Schedule) (j : ℕ)
    (X : MarkedAgreement.Plan s c A) (hi : X.Included E)
    (hk : Contains E L.ground.field) (hg : ∀ n, (O n).W ⊆ X.guard D)
    (hP : ∀ n, (P n).Recipes) :
    (P (o₀.depth (j + 2))).Recovered (retained o₀ j) (thin o₀ j) (result o₀ j)
      (hP (o₀.depth (j + 2))) :=
  ListData.recovered_of_verified _ _ _ _ X hi hk (hg _) (hP _) (q.satisfies _ _ _)
    (hs _ _ (o₀.valid (j + 2))).1 (retained_isSquare q hs o₀ j)

end
end SectionConjecture.LogBound.TorusLevels
