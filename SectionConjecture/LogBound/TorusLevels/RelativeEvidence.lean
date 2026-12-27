import SectionConjecture.LogBound.TorusLevels.TrialComparison
import SectionConjecture.LogBound.TorusLevels.CellPrices
import SectionConjecture.LogBound.MarkedWindows.ReceiverSamples

/-!
# The receiver order and the two physical observations

Trchoice 371–425. The order comes from the matching at a
successful sample, before the choice of a strike menu. At H
it cancels exactly the inverse order of the receiving list.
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
local instance physicalReceiverSpaceLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds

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
local instance physicalReceiverSound : Presentation.Sound := Presentation.Sound.holds
local instance physicalReceiverLaws : ValuedLatticeLaws :=
  PadicSchanuel.ValuedLatticeTheory.holds.sound

variable {G₀ : Hubs.Lists p (2 * f.π.a) d u.cloud (u.ok j)}
  {w₀ : ∀ i ν, UnitGrid.Torus p (G₀.dim i ν)}
  {A₁ A₂ : Type} {f₁ f₂ : Term A₁} {x₁ x₂ : Term A₂} {p₁ p₂ : ℝ}

variable {ρ : ∀ ν y, Equiv.Perm (Fin (L₀ ν y))}
  (fixed : ∀ᶠ l in u.cloud, ∀ ho hn hf, ordersAt φ u j₀ L₀ l ho hn hf = ρ)

include fixed hL in
omit [CharZero k] [Algebra.IsAlgebraic ℚ k] in
/-- The prescribed alignment of the raw negative values is the
matching fixed on the cloud, before the cell was selected. -/
theorem physicalOrder_fixed :
    ∀ᶠ l in u.cloud, ∀ ν k₀,
      physicalOrder φ e (L₀ := L₀) ν k₀ l =
        if k₀ = .H then ρ ν (s₀.alt ν k₀) else Equiv.refl _ := by
  filter_upwards [show ∀ᶠ l in u.cloud, l ∈ e.S from e.mem, hL, fixed] with l hl len ho ν k₀
  by_cases hk : k₀ = .H
  · have live : l ∈ e.S ∧ a.len (sel (u.index l)) j = L₀ ∧ k₀ = .H := ⟨hl, len, hk⟩
    rw [ite_eq_left hk, physicalOrder, dite_eq_left live]
    exact congrFun (congrFun (ho ((s₀.menu hr hsel hok hsq hf).ok l (e.live hl))
      (e.live hl).2.choose len) ν) (s₀.alt ν k₀)
  · rw [ite_eq_right hk]
    exact dite_eq_right fun h => hk h.2.2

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

include fixed same filter in
omit [CharZero k] [Algebra.IsAlgebraic ℚ k] in
set_option maxHeartbeats 400000 in
/-- On the original relative programs only the positive test and
the common internal reading remain to be checked. The negative
identity uses the same physical address in both orders. -/
theorem relative_evidence
    (pos : ∀ dir, PositiveReadings e hp hL ν G₀ w₀ dir k₀
      (fun q => actual₀ dir (((matchedCell e (a.padded φ)).pair ν k₀).Rp * q)))
    (neg : ∀ dir q i, Signed.Matched G₀ j₀ w₀ ν
      (fun l => (trial e ν k₀ L₀ dir q l).receiver.minus i)
      (fun l => internalObservation rows A dir
        (((matchedCell e (a.padded φ)).pair ν k₀).Rp * q) l (order (Fin.cast len i)))) :
    ReceiverEvidence φ e hp hL ν k₀ G₀ w₀ true (fun i => (receivers₀ i).forward) ∧
    ReceiverEvidence φ e hp hL ν k₀ G₀ w₀ false (fun i => (receivers₀ i).backward) := by
  have hm (dir : Bool) (q : (s₀.mesh ν k₀).mesh.Q) (i : Fin (L₀ ν (s₀.alt ν k₀))) :
      Signed.Matched G₀ j₀ w₀ ν
        (fun l => (trial e ν k₀ L₀ dir q l).receiver.minus i)
        (fun l => (actual₀ dir (((matchedCell e (a.padded φ)).pair ν k₀).Rp * q) l).minus
          (physicalOrder φ e (L₀ := L₀) ν k₀ l i)) := by
    filter_upwards [neg dir q i, physicalOrder_fixed φ e hL fixed] with l h hπ
    have he : physicalOrder φ e (L₀ := L₀) ν k₀ l i =
        if k₀ = .H then ρ ν (s₀.alt ν k₀) i else i := by
      rw [hπ ν k₀]
      by_cases hk : k₀ = .H <;> simp only [hk, ↓reduceIte, Equiv.refl_apply]
    rw [he, receiver_minus_at rows order perm k₀ A c₁ len dir _ l i _ same]
    exact h
  have samples (q : (s₀.mesh ν k₀).mesh.Q) :=
    receiver_samples rows order perm k₀ A c₁ len width filter
      (((matchedCell e (a.padded φ)).pair ν k₀).Rp * q)
  exact ⟨⟨_, fun q => (samples q).1, hm true, pos true⟩,
    ⟨_, fun q => (samples q).2, hm false, pos false⟩⟩

end WindowPrograms
end PricePlan
end
end SectionConjecture.LogBound.TorusLevels
