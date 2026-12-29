import SectionConjecture.LogBound.TorusLevels.RelativeEvidence
import SectionConjecture.LogBound.TorusLevels.InternalLists

/-!
# Receiver readings at the common tuple

Trsync 165–176 and trchoice 407–425. Both directions use the original
program and the same projection of the common tuple. On the four
ordinary tests the positive and negative prices come from the list.
At H the positive price reads the arc at its prescribed roots.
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
  {B : Disk l.T ℂ_[p]} {t i : ℕ}

open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open MarkedDraws
attribute [local instance] Packet.ground Packet.tower

open MarkedCentres PriceRows Scales TorusCharts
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
local instance sharedReceiverSpaceLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {d : ℕ} {Y : Roof qbar Set.univ}
open RowAssembly.Lists

open SignedSamples

namespace PricePlan

variable {U : Opens D} {w : Working U} (g : PricePlan r E B t w)
  (P : Packet r E D B U.W t i w.w.q)

namespace WindowPrograms

attribute [local instance] finite

variable {g P} (a : g.WindowPrograms P d Y)

open Volume

variable {j N : ℕ} {η : ℝ} [HasFullValueGroup] {pool : Fountain p}
  {cloud : Cloud w.w P d (g.params i P) Y N}

open Flags RecoveredTables Prescribed.Strikes

variable (φ : a.Matching pool cloud)

variable {a}
  {s₀ : a.rows.Strikes j η} {hr : a.rows.LossReads pool cloud}
  {sel : ℕ → ℕ}
  {u : ((augmented cloud (a.rows.series pool)).batch.stage.T.retain sel).experiment.Outcome}
  {j₀ c₀ : ℕ} {hsel : StrictMono sel} {hok : ∀ᶠ l in u.cloud, u.ok j l j₀}
  {hsq : ∀ᶠ l in u.cloud, IsSquare (sel (u.index l) + 1)}
  {hf : ∀ᶠ n in atTop, IsSquare (n + 1) → ∀ hn : a.rows.start j ≤ n,
    ∀ z, Success cloud (a.rows.series pool) j (n := n) z → s₀.Fits hr c₀ n hn}
  (e : (s₀.menu hr hsel hok hsq hf).Cell)

variable {L₀ : Request (2 * f.π.a) d → a.alts j → ℕ}
  (hp : ∀ ν y, 0 < L₀ ν y) (hL : ∀ᶠ l in u.cloud, a.len (sel (u.index l)) j = L₀)
  (ν : Request (2 * f.π.a) d) (k₀ : LogBound.Test)

open Schanuel Schanuel.Presentation Schanuel.Pairing
local instance sharedReceiverSound : Presentation.Sound := Presentation.Sound.holds
local instance sharedReceiverLaws : ValuedLatticeLaws :=
  PadicSchanuel.ValuedLatticeTheory.holds.sound

variable {G₀ : Hubs.Lists p (2 * f.π.a) d u.cloud (u.ok j)}
  {w₀ : ∀ i ν, UnitGrid.Torus p (G₀.dim i ν)}
  {A₁ : Type} {f₁ f₂ : Term A₁}

variable {ρ : ∀ ν y, Equiv.Perm (Fin (L₀ ν y))}
  (fixed : ∀ᶠ l in u.cloud, ∀ ho hn hf, ordersAt φ u j₀ L₀ l ho hn hf = ρ)

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] in
private theorem ordinaryTests (hk : k₀ ≠ .H) (dir : Bool)
    (y : (s₀.mesh ν k₀).mesh.Q → ℕ → Volume.Terms (L₀ ν (s₀.alt ν k₀)))
    (h : ∀ q v, Signed.Matched G₀ j₀ w₀ ν
      (fun l => (trial e ν k₀ L₀ dir q l).receiver.plus v) (fun l => (y q l).plus v)) :
    PositiveReadings e hp hL ν G₀ w₀ dir k₀ y := by
  cases k₀ <;> first | exact h | exact (hk rfl).elim

open OAI.AlgebraicGeometry.ZilberPink Nonstandard Grid
open Flags DigitBlocks MarkedWires ShortTranslations ScalarCopy
open PolyAction PolynomialFrames PadicSchanuel
open TorusCovariance OrderedBounds EndpointFlags RegisterMatch
open MarkedWindows

variable [OperatorBounds] {κ : Region} {Z : Systems} {S : Polylogarithm.Shape}
    {I : Type} [Fintype I] [DecidableEq I] {d₀ : ℕ}
    {B₀ : RegisterMatch.Layout Z S I d₀} {ι : S.Q} {C₀ : B₀.shape.Code}
    {β : ChargeScale ℕ} {ε : ℕ → Side}
    {price : ∀ l, NonarchimedeanPrice ℂ (β.t l)}
    {X : Type} [PseudoMetricSpace X] {P₁ P₂ : ℕ} [NeZero P₁] [NeZero P₂]
    {n m₀ d₁ h₁ : ℕ}
    (rows : Fin m₀ → MarkedWindows.Row B₀ κ C₀ ι h₁ d₁ P₁ (β.envₚ ε price) X)
    (order : Fin n ≃ Fin m₀ × Fin P₁) (perm : Equiv.Perm (Fin n))
    (A : ∀ t, (rows t).Program f₁ f₂) (c₁ : ∀ t, (rows t).Calculation)
    (len : L₀ ν (s₀.alt ν k₀) = n) (width : P₂ = P₁)
    (filter : u.cloud = β.U)
    (same : ∀ k, perm (Fin.cast len k) = Fin.cast len (ρ ν (s₀.alt ν k₀) k))

local notation "receivers₀" => alignLocal len width (relList rows order perm k₀ A c₁)
local notation "actual₀" => receiverObservation rows order perm k₀ A c₁ len

variable {widths : ℕ → Request (2 * f.π.a) d → ℕ} (hpos : ∀ l ν, 0 < widths l ν)
    (covers : ∀ j₀ l, u.ok j l j₀ → ∀ ν, LogBound.Test → a.alts j →
      Hubs.RootCover p ((g.params i P).ordinary + (g.params i P).privateDim) (widths l ν))
    (x₀ : ∀ l ν, UnitGrid.Torus p (widths l ν))

local notation "lists₀" => internalLists u widths hpos covers

include fixed same filter in
omit [CharZero k] [Algebra.IsAlgebraic ℚ k] in
set_option maxHeartbeats 400000 in
/-- Positive H specialization and the point evaluations on the
common expansion suffice on the whole issued receiver. -/
theorem covered_receiver
    (arc : k₀ = .H → ∀ dir, PositiveReadings e hp hL ν lists₀ x₀ dir k₀
      (fun q => actual₀ dir (((matchedCell e (a.padded φ)).pair ν k₀).Rp * q)))
    (ordinary : k₀ ≠ .H → ∀ dir q i, ReadsInternal covers x₀ e ν k₀ true dir q i
      (fun l => (actual₀ dir (((matchedCell e (a.padded φ)).pair ν k₀).Rp * q) l).plus i))
    (negative : ∀ dir q i, ReadsInternal covers x₀ e ν k₀ false dir q i
      (fun l => internalObservation rows A dir
        (((matchedCell e (a.padded φ)).pair ν k₀).Rp * q) l (order (Fin.cast len i)))) :
    ReceiverEvidence φ e hp hL ν k₀ lists₀ x₀ true (fun i => (receivers₀ i).forward) ∧
    ReceiverEvidence φ e hp hL ν k₀ lists₀ x₀ false (fun i => (receivers₀ i).backward) := by
  refine relative_evidence φ e hp hL ν k₀ fixed rows order perm A c₁ len width filter same ?_ ?_
  · intro dir
    by_cases hk : k₀ = .H
    · exact arc hk dir
    refine ordinaryTests e hp hL ν k₀ hk dir _ ?_
    exact fun q v => internal_match hpos covers x₀ e ν k₀ true dir q v _ hL
      (.inr hk) (ordinary hk dir q v)
  · exact fun dir q v => internal_match hpos covers x₀ e ν k₀ false dir q v _ hL
      (.inl rfl) (negative dir q v)

end WindowPrograms
end PricePlan
end
end SectionConjecture.LogBound.TorusLevels
