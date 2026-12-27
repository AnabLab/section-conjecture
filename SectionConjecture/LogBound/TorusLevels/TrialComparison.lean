import SectionConjecture.LogBound.TorusLevels.AlignedRows
import SectionConjecture.LogBound.TorusLevels.TrialFinite

/-!
# Matching the two sides of a physical trial

Trmean 239–253, trchoice 371–425 and Proof-PrescribedRows §§8–9.
Keep the receiver's actual valued samples on the original list.
Only at H is there a change of negative indices. It must be the
permutation of the issued comparison, for every strike.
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
local instance trialComparisonSpaceLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds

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
local instance trialComparisonSound : Presentation.Sound := Presentation.Sound.holds
local instance trialComparisonLaws : ValuedLatticeLaws :=
  PadicSchanuel.ValuedLatticeTheory.holds.sound

variable {G₀ : Hubs.Lists p (2 * f.π.a) d u.cloud (u.ok j)}
  {w₀ : ∀ i ν, UnitGrid.Torus p (G₀.dim i ν)}
  {A₁ A₂ : Type} {f₁ f₂ : Term A₁} {x₁ x₂ : Term A₂} {p₁ p₂ : ℝ}

/-- At a common test the positive side has the ordinary match.
At H the same list, copied in the issued order, reads at the
specified roots on all live samples. -/
def PositiveReadings (G₀ : Hubs.Lists p (2 * f.π.a) d u.cloud (u.ok j))
    (w₀ : ∀ i ν, UnitGrid.Torus p (G₀.dim i ν)) (dir : Bool) :
    ∀ b : LogBound.Test, ((s₀.mesh ν b).mesh.Q → ℕ → Volume.Terms (L₀ ν (s₀.alt ν b))) → Prop
  | .H, actual => ∃ δ C, g.env.Ready r.window.toBand (r.round.k i) δ ∧
      ∀ᶠ l in u.cloud, ∀ hl : l ∈ e.S, ∀ q : (s₀.mesh ν .H).mesh.Q,
        Prescribed.Strikes.Evaluated e ν dir hl q
          ((copies e hp hL ν .H).terms (actual q l)) (w₀ l ν) g.env.pivots C
  | b, actual => ∀ q i, Signed.Matched G₀ j₀ w₀ ν
      (fun l => (trial e ν b L₀ dir q l).receiver.plus i) (fun l => (actual q l).plus i)

/-- Values of the original receiving programs. At H the comparison
reads the actual negative values at the images of the common labels. -/
def ReceiverEvidence (G₀ : Hubs.Lists p (2 * f.π.a) d u.cloud (u.ok j))
    (w₀ : ∀ i ν, UnitGrid.Torus p (G₀.dim i ν)) (dir : Bool)
    (recv : Fin (L₀ ν (s₀.alt ν k₀)) → ValuedWindow.Reading f₁ f₂ p₁) : Prop :=
  ∃ actual : (s₀.mesh ν k₀).mesh.Q → ℕ → Volume.Terms (L₀ ν (s₀.alt ν k₀)),
    (∀ q : (s₀.mesh ν k₀).mesh.Q, ValuedWindow.Samples u.cloud recv
      (((matchedCell e (a.padded φ)).pair ν k₀).Rp * q) (actual q)) ∧
    (∀ q i, Signed.Matched G₀ j₀ w₀ ν
      (fun l => (trial e ν k₀ L₀ dir q l).receiver.minus i)
      (fun l => (actual q l).minus (physicalOrder φ e (L₀ := L₀) ν k₀ l i))) ∧
    PositiveReadings e hp hL ν G₀ w₀ dir k₀ actual

set_option maxHeartbeats 400000 in
omit [CharZero k] [Algebra.IsAlgebraic ℚ k] in
/-- Compare a direction on its original list, including the actual
internal bound from the budgets of this packet. -/
theorem trial_comparison [CompleteSpace SpreadDescent] (dir : Bool)
    (recv : Fin (L₀ ν (s₀.alt ν k₀)) → ValuedWindow.Reading f₁ f₂ p₁)
    (src : Fin (L₀ ν (s₀.alt ν k₀)) → WindowPrice.Reading x₁ x₂ p₂)
    (read : ReceiverEvidence φ e hp hL ν k₀ G₀ w₀ dir recv)
    (source : ∀ q : (s₀.mesh ν k₀).mesh.Q, WindowPrice.Samples u.cloud src
      (((matchedCell e (a.padded φ)).pair ν k₀).Rc * q)
      (fun l => (trial e ν k₀ L₀ dir q l).source))
    (infinite : ∀ q i, ValuedWindow.Limited u.cloud
      (fun l => (trial e ν k₀ L₀ dir q l).source.minus i)) :
    ∀ q : (s₀.mesh ν k₀).mesh.Q, Nonempty (ValuedWindow.Rows G₀ j₀ w₀ ν k₀
      (alignedTrial φ e ν k₀ L₀ dir q) recv src
      (((matchedCell e (a.padded φ)).pair ν k₀).Rp * q)
      (((matchedCell e (a.padded φ)).pair ν k₀).Rc * q)) := by
  obtain ⟨actual, receiver, negative, plus⟩ := read
  have bound := trial_finite e ν k₀ hL dir
  by_cases hk : k₀ = .H
  · subst k₀
    obtain ⟨δ, C, ready, roots⟩ := plus
    exact aligned_rows_H φ e hp hL ν dir recv src actual ready roots receiver source
      negative bound infinite
  have eq (l) : physicalOrder φ e (L₀ := L₀) ν k₀ l = Equiv.refl _ :=
    dite_eq_right fun h => hk h.2.2
  simp only [eq, Equiv.refl_apply] at negative
  refine aligned_rows_common φ e ν k₀ hk dir recv src actual receiver source ?_
    negative bound infinite
  cases k₀ <;> first | exact plus | contradiction

end WindowPrograms
end PricePlan
end
end SectionConjecture.LogBound.TorusLevels
