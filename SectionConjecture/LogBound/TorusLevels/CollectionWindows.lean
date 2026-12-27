import SectionConjecture.LogBound.TorusLevels.BeltWitness

/-!
# The positive window on a collected arc

Use one sum of the actual roots and the common filled coordinates
in the order of the lead block. No moving-leaf representation of the
complete bank is needed.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound

noncomputable section

open OAI.NumberTheory.Transcendence
open PeriodBounds ExactCosts Arith VolumeComparison
open PadicSchanuel.LocalWeights Schanuel.Presentation
open scoped EmbeddingLaw OAI.Analysis.Harmonic
open Flags Flags.PhaseTests PeriodBoxes Sampling

namespace MarkedCatalogue

open SAV IntermediateField Filter Topology
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV Marking AffinePackets Fibres SmallDivision
open Counterexample.Coordinates.Prepared

attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}
  {B : Disk l.T ℂ_[p]} {W : Set (D.S → ℂ_[p])}
  {t i : ℕ}

open MeasureTheory OAI.NumberTheory.Transcendence
open PeriodBounds PeriodBounds.ExactCosts VolumeComparison Arith ReceiverCost
open scoped EmbeddingLaw
open MarkedDraws
attribute [local instance] Packet.ground Packet.tower

open Marking Vertical AGp.Mark JointPlan PeriodBoxes Sampling
attribute [local instance] Packet.positive

attribute [local instance] probability

variable [Algebra f.π.F ℂ]
  {U₀ : Set ((model f.π.A).pt (base f.π.F ℂ))}
  (w : Box f.π.A (2 * f.π.a) U₀)
  (P : Packet r E D B W t i w.q)
  (d : ℕ) (v : RowLaws.Parameters) (R : Roof qbar Set.univ)

attribute [local instance] Model.space Model.prob Model.aux Model.markov
open RowLaws PriceRows
attribute [local instance] Observation.space JointPlan.Source.finite

variable {n j : ℕ}

open TraceRows
open PadicSchanuel.LocalWeights VolumeComparison.PriceSelection CostedLists Volume
open Flags SignedSamples RowAssembly
attribute [local instance] MarkedRows.field MarkedRows.number MarkedRows.fintype

variable {w P d v R} [HasFullValueGroup]
  {z : v.Point p P.Label (Request (2 * f.π.a) d) n}
  {M H : ℕ} {q A : ℝ}

open PriceBounds MarkedRows
attribute [local instance] Suite.field Suite.number Suite.finite Suite.rows Suite.cols
  Suite.inhabited
variable {env : Envelope} {δ C : ℝ} {Q : Finset ℚ}

open Construction Planning OperandTests

open VolumeComparison.Puiseux FullRows
open scoped Classical

variable {h len N : ℕ}

variable (g : FiveData w P v R n j h q A)
    (ν : Request (2 * f.π.a) d) (hb : 3 ≤ n) (pool : Fountain p)
    (block : MarkedRows (P.two w) n j len q (v.ordinary + v.privateDim))
    (ρ : LocalSplitting.RootData p)
    (hw : v.weight g.u = (r.round.k i : ℝ) ^ g.α)
    (gates : block.LeadGates r.window.toBand g.σ g.rate g.count ⟨p, Fact.out⟩ Q C (z.1.1.2.2.2 ν))
    (cover : Hubs.RootCover p (v.ordinary + v.privateDim) N)
    (u : UnitGrid.Torus p N) (value : Fin len → ℝ)

variable {g ν hb pool block ρ hw gates cover u value}

open OAI.AlgebraicGeometry.ZilberPink Nonstandard Grid
open Flags DigitBlocks MarkedWires ShortTranslations ScalarCopy
open PolyAction PolynomialFrames PadicSchanuel
open TorusCovariance OrderedBounds EndpointFlags RegisterMatch
open MarkedWindows

variable [OperatorBounds] {κ : Region} {Z : Systems} {S : Polylogarithm.Shape}
    {I : Type} [Fintype I] [DecidableEq I] {d₀ : ℕ}
    {B₀ : RegisterMatch.Layout Z S I d₀} {ι : S.Q} {C₀ : B₀.shape.Code}
    {β : ChargeScale ℕ} {side : ℕ → Side}
    {price : ∀ l, NonarchimedeanPrice ℂ (β.t l)}
    {X : Type} [PseudoMetricSpace X] {P₁ : ℕ} [NeZero P₁]
    {n₁ n₂ m₀ d₁ h₁ : ℕ}
    (D₁ : OperandLetters.Design) {R₁ : ℝ} (hR : 0 < R₁) (δ₁ : ℝ)
    (rows : Fin m₀ → MarkedWindows.Row B₀ κ C₀ ι h₁ d₁ P₁ (β.envₚ side price) X)
    (program : ∀ a, (rows a).Program (D₁.pair.term R₁ false) (D₁.pair.term R₁ true))
    (order : Fin n₁ ≃ Fin m₀ × Fin P₁) (perm : Equiv.Perm (Fin n₁))
    (cal : ∀ a, (rows a).Calculation) (length : n₂ = n₁) (size : len = n₂)
    (dir : Bool) (l₁ : ℕ)

local notation "programs₀" =>
  (fun a => MarkedWindows.Row.Program.onGrid (MarkedWindows.Row.Program.untransfer (program a)) p δ₁)
local notation "actual₀" =>
  receiverObservation rows order perm LogBound.Test.H programs₀ cal length dir q l₁
local notation "charge₀" => (r.round.k i : ℝ) ^ (FiveData.α g) * VolumeComparison.tick n

set_option maxHeartbeats 400000 in
/-- Read the lead bank after placing the chosen root data on the first
summand and the shared coordinates of the padded hub on the second.
The two axis hypotheses are exactly the output of `FiveData.collected_axes`. -/
theorem FiveData.WitnessAxes.collected_windows {J : Type}
    (e : (ρ.A ⊕ J) ≃ block.L) (c : J ≃ (g.internal z.1.1.2.1).L)
    {axis : gates.Shared → (g.internal z.1.1.2.1).L} {ε C' : ℝ}
    (common : ∀ x : gates.Shared, ∃ i, e (.inr i) = x.1 ∧ c i = axis x)
    (ax : g.WitnessAxes ν block ρ gates
      ⟨fun a => e (.inl a), fun _ _ h => Sum.inl.inj (e.injective h)⟩ axis ε C')
    (belt :
      let F := (g.five d pool ν hb).internal.receiver z.1.1.2.1
      let y := fun l => F.x l *
        ReceiverRows.restrict (g.internal z.1.1.2.1).slot (cover.lower u) l ^ (F.wind l : ℕ)
      let tup := Sum.elim ρ.a (y ∘ c) ∘ e.symm
      ∀ c, PlusSlot D₁ hR p δ₁ rows program order perm .H cal length
        (Fin.cast size c) dir l₁ pool.deluge.lift (ρ.σ.comp block.ι) tup
        (Parameters.atCharge (decode _ (z.1.2.2 ν g.u)) (congrArg (· * VolumeComparison.tick n) hw))
        (block.rows c))
    (scored : ∀ c, let test := ((block.rows c).mark true q).test
      test.Scored (.frost .full) charge₀ 0 (pool.deluge.ι ∘ frostScalars p test.score charge₀)) :
    g.WitnessWindows (z := z) ν hb pool block ρ hw gates cover u
      (fun c => (actual₀).plus (Fin.cast size c)) := by
  let F := (g.five d pool ν hb).internal.receiver z.1.1.2.1
  let y := fun l => F.x l *
    ReceiverRows.restrict (g.internal z.1.1.2.1).slot (cover.lower u) l ^ (F.wind l : ℕ)
  let tup := Sum.elim ρ.a (y ∘ c) ∘ e.symm
  refine ax.belt_windows D₁ hR δ₁ rows program order perm cal length size dir l₁ tup ?_ ?_
    belt scored
  · intro a
    exact congrArg (Sum.elim ρ.a (y ∘ c)) (e.symm_apply_apply (.inl a))
  · intro x
    obtain ⟨i, hi, hc⟩ := common x
    change tup x.1 = y (axis x)
    rw [← hi, ← hc]
    exact congrArg (Sum.elim ρ.a (y ∘ c)) (e.symm_apply_apply (.inr i))

end MarkedCatalogue
end
end SectionConjecture.LogBound
