import SectionConjecture.LogBound.TorusLevels.CoveredReceiver

/-!
# Passing from matched physical readings to the internal observation

At fixed order, both directions of the actual negative observation evaluate the
common position. This uses the full strike including the receiver scale of the cell.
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
local instance physicalReadsSpaceLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds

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
  (hL : ∀ᶠ l in u.cloud, a.len (sel (u.index l)) j = L₀)
  (ν : Request (2 * f.π.a) d) (k₀ : LogBound.Test)

open Schanuel Schanuel.Presentation Schanuel.Pairing
local instance physicalReadsSound : Presentation.Sound := Presentation.Sound.holds
local instance physicalReadsLaws : ValuedLatticeLaws :=
  PadicSchanuel.ValuedLatticeTheory.holds.sound

variable
  {A₁ : Type} {f₁ f₂ : Term A₁}

variable {ρ : ∀ ν y, Equiv.Perm (Fin (L₀ ν y))}
  (fixed : ∀ᶠ l in u.cloud, ∀ ho hn hf, ordersAt φ u j₀ L₀ l ho hn hf = ρ)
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
    {X : Type} [PseudoMetricSpace X] {P₁ : ℕ} [NeZero P₁]
    {n m₀ d₁ h₁ : ℕ}
    (rows : Fin m₀ → MarkedWindows.Row B₀ κ C₀ ι h₁ d₁ P₁ (β.envₚ ε price) X)
    (order : Fin n ≃ Fin m₀ × Fin P₁) (perm : Equiv.Perm (Fin n))
    (A : ∀ t, (rows t).Program f₁ f₂) (c₁ : ∀ t, (rows t).Calculation)
    (len : L₀ ν (s₀.alt ν k₀) = n)
    (same : ∀ k, perm (Fin.cast len k) = Fin.cast len (ρ ν (s₀.alt ν k₀) k))

local notation "actual₀" => receiverObservation rows order perm k₀ A c₁ len

variable {widths : ℕ → Request (2 * f.π.a) d → ℕ}
    (covers : ∀ j₀ l, u.ok j l j₀ → ∀ ν, LogBound.Test → a.alts j →
      Hubs.RootCover p ((g.params i P).ordinary + (g.params i P).privateDim) (widths l ν))
    (x₀ : ∀ l ν, UnitGrid.Torus p (widths l ν))

include fixed same hL in
omit [CharZero k] [Algebra.IsAlgebraic ℚ k] in
set_option maxHeartbeats 400000 in
/-- In the form needed for the `negative` argument of `covered_receiver`. -/
theorem internal_of_physical
    (read : ∀ dir q v, ReadsInternal covers x₀ e ν k₀ false dir q v
      (fun l => (actual₀ dir (((matchedCell e (a.padded φ)).pair ν k₀).Rp * q) l).minus
        (physicalOrder φ e (L₀ := L₀) ν k₀ l v))) :
    ∀ dir q v, ReadsInternal covers x₀ e ν k₀ false dir q v
      (fun l => internalObservation rows A dir
        (((matchedCell e (a.padded φ)).pair ν k₀).Rp * q) l (order (Fin.cast len v))) := by
  intro dir q v
  filter_upwards [read dir q v, physicalOrder_fixed φ e hL fixed] with l h hπ hl hf ho
  have he : physicalOrder φ e (L₀ := L₀) ν k₀ l v =
      if k₀ = .H then ρ ν (s₀.alt ν k₀) v else v := by
    rw [hπ ν k₀]
    by_cases hk : k₀ = .H <;> simp only [hk, ↓reduceIte, Equiv.refl_apply]
  have hv := receiver_minus_at rows order perm k₀ A c₁ len dir
    (((matchedCell e (a.padded φ)).pair ν k₀).Rp * q) l v _ same
  rw [← he] at hv
  exact hv.symm.trans (h hl hf ho)

end WindowPrograms
end PricePlan
end
end SectionConjecture.LogBound.TorusLevels
