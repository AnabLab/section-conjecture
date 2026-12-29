import SectionConjecture.LogBound.TorusLevels.IssuedOrders

/-!
# Matched strikes and original prices

Trchoice 348–425. Use the keys of the issued table in both
directions. Keep the same cells while reading the original prices
and testing the source and receiver.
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
local instance strikeCheckLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {d : ℕ} {Y : Roof qbar Set.univ}

open SignedSamples Volume RecoveredTables

namespace PricePlan.WindowPrograms

attribute [local instance] finite

variable {U : Opens D} {w : Working U} {g : PricePlan r E B t w}
  {P : Packet r E D B U.W t i w.w.q} {a : g.WindowPrograms P d Y}
variable {j N : ℕ} {η : ℝ} [HasFullValueGroup] {pool : Fountain p}
  {cloud : Cloud w.w P d (g.params i P) Y N}
  {s₀ : a.rows.Strikes j η} {hr : a.rows.LossReads pool cloud}
  {sel : ℕ → ℕ}
  {u : ((augmented cloud (a.rows.series pool)).batch.stage.T.retain sel).experiment.Outcome}
  {j₀ c₀ : ℕ} {hsel : StrictMono sel} {hok : ∀ᶠ l in u.cloud, u.ok j l j₀}
  {hsq : ∀ᶠ l in u.cloud, IsSquare (sel (u.index l) + 1)}
  {hf : ∀ᶠ n in atTop, IsSquare (n + 1) → ∀ hn : a.rows.start j ≤ n,
    ∀ z, Success cloud (a.rows.series pool) j (n := n) z → s₀.Fits hr c₀ n hn}

variable {ψ : a.rows.Alignment pool cloud} {alt : Request (2 * f.π.a) d → a.alts j}

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] in
/-- The scales on the two sides of the very same pair. -/
theorem matched_scales {K : ℝ} (hk : (r.round.k i : ℝ) = K)
    (c : (s₀.matchedMenu hr ψ hsel hok hsq hf).Cell)
    (ν : Request (2 * f.π.a) d) (z : Test) :
    (c.pair ν z).Rp = signal K j ∧ (c.pair ν z).Rc = signal K j :=
  ⟨congrArg (fun x => signal x j) hk, congrArg (fun x => signal x j) hk⟩

set_option maxHeartbeats 400000 in
omit [CharZero k] [Algebra.IsAlgebraic ℚ k] in
/-- The physical comparison can be made on the original cell of
the matched menu. Its price holds even away from a preferred index. -/
theorem matched_windows
    {L₀ : Request (2 * f.π.a) d → a.alts j → ℕ} {K : ℝ}
    (hk : (r.round.k i : ℝ) = K)
    (hL : ∀ᶠ l in u.cloud, a.len (sel (u.index l)) j = L₀)
    (same : ∀ ν b, s₀.alt ν b = alt ν)
    (W : ∀ M : Menu ((a.rows.table pool cloud hr).matched
      (Prescribed.matching hr ψ)).reports sel u d j j₀ η, M.Cell → Prop)
    (live : ∀ c, W (s₀.matchedMenu hr ψ hsel hok hsq hf) c) :
    ∃ M : Menu ((a.rows.table pool cloud hr).matched
        (Prescribed.matching hr ψ)).reports sel u d j j₀ η,
      (∀ ν z, M.Rp ν z = signal K j) ∧
      ∀ c : M.Cell, c.n = (fun ν => WindowCopies.length (L₀ ν)) ∧
        (∀ l ∈ c.S, c.W = fun ν z => a.weight (sel (u.index l)) j ν (alt ν) z) ∧ W M c := by
  refine ⟨s₀.matchedMenu hr ψ hsel hok hsq hf, fun _ _ =>
    congrArg (fun x => signal x j) hk, fun c => ?_⟩
  have bill := matched_invoice (a := a) c hL same
  exact ⟨bill.1, bill.2, live c⟩

end PricePlan.WindowPrograms
end
end SectionConjecture.LogBound.TorusLevels
