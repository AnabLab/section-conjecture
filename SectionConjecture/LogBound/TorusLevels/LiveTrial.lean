import SectionConjecture.LogBound.TorusLevels.MatchedPhase

/-!
# Run the two phase tests before choosing a successful sample

Trchoice 348–425 and trsync 100–164. The chart table and any further
conditions on the cast precede both the successful replica and its phases.
Use exactly the table and calendars registered by this packet.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusLevels

noncomputable section

open SAV Filter OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV SmallDivision Counterexample.Coordinates.Prepared
attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c} {B : Disk l.T ℂ_[p]} {t i : ℕ}

open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open MarkedDraws MarkedCentres PriceRows Scales
attribute [local instance] Packet.ground Packet.tower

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
local instance liveTrialLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {d : ℕ} {Y : Roof qbar Set.univ}

open RowAssembly.Lists SignedSamples Schanuel Schanuel.Presentation Schanuel.Pairing

namespace PreparedPlan

variable {U : Opens D} {w : Working U} {z₀ : Construction.Regime}
    {a : PreparedPlan r E B t w z₀} {hi : a.plan.threshold ≤ i}
    {P : Packet r E D B U.W t i w.w.q} (v : a.Entries i hi P d Y)

open PricePlan PricePlan.WindowPrograms Volume Flags RecoveredTables Prescribed.Strikes
attribute [local instance] PricePlan.WindowPrograms.finite

variable {N : ℕ} {η : ℝ} [HasFullValueGroup] {pool : Fountain p}
  {cloud : Cloud w.w P d (a.plan.params i P) Y N}
  {hr : v.programs.rows.LossReads pool cloud} {sel : ℕ → ℕ}
  {u : ((augmented cloud (v.programs.rows.series pool)).batch.stage.T.retain
    sel).experiment.Outcome}
  (hsel : StrictMono sel) (hsq : ∀ᶠ l in u.cloud, IsSquare (sel (u.index l) + 1))

open Construction Flags Schanuel.ThermalPrice
open HodgeBounds HodgeBounds.DiagramBounds HodgeBounds.FourierGates BoundaryCosts
open Planning Realization ProductDisks PassiveWindows Plant.Readings MarkedWindows MeasuredFlags
open OAI.AlgebraicGeometry.ZilberPink
open scoped Grid Alphabet Classical

local instance : InterpolationSystem := recovery.sky
local instance : GlobalRecentering := GlobalRecentering.holds
attribute [local instance] Physical.mask_full BoundaryCosts.Sampling.full Arena.Facts.holds

local instance : Presentation.Sound := Presentation.Sound.holds
local instance : ValuedLatticeLaws := PadicSchanuel.ValuedLatticeTheory.holds.sound

variable
  (alt : Request (2 * f.π.a) d → a.plan.Active)
  (I : Request (2 * f.π.a) d → LogBound.Test → Type)
  (tails : ∀ ν z, I ν z → Decay) (hη : 0 < η) (herr : a.plan.error = η ^ 2 / 12)
  (ht : ∀ ν z t, (tails ν z t).start ≤ a.plan.cutoff ∧
    (tails ν z t).bound a.plan.cutoff ^ 2 ≤ 2 * a.plan.error)
  (ψ : v.programs.Matching pool cloud)
  {z : Construction.Regime} {θ : ∀ l, Thermal (VolumeComparison.tick (sel (u.index l)))}
  {depth : Request (2 * f.π.a) d → LogBound.Test → ℝ}
  {n : Request (2 * f.π.a) d → LogBound.Test → ℕ+}
  {Γ : ℕ → Type} [∀ l, Fintype (Γ l)] {κ : ℕ → ℕ} {i₀ : ℕ} {B₀ : ℝ}
  {X : Request (2 * f.π.a) d → LogBound.Test → Γ i₀ → ℝ}
  {sam : ThermalSamples.Sample (((κ i₀) ^ 2 : ℕ) : ℝ) u.cloud (sel ∘ u.index) θ}
  [sam.c.fuel.Policy] [Fact (FlagTests.FlagTemplateLaws sam.c.fuel.C)]
  {p₀ : Plant sam.c z (Book.accuracy (PassiveWindows.allowance η B₀ / 4 / 2)
    (5 * Request.count (2 * f.π.a) d)) (Γ i₀) n}

  (R : Plant.Readings sam p₀ depth X (allowance η B₀))
  (P₀ : ℕ → Flags.Presentation) (t₀ : ℝ)

variable (ok : ∀ m, Positions (w := z) (k := κ) (Γ := Γ)
        (n := n) (a := sam) (u := u) (e := depth) m alt (fun l => v.programs.len l m) → Prop)

set_option maxHeartbeats 400000 in
/-- A common choice of tests and simultaneous cast requirements for the actual
matched program. Keep the original mesh, tails and matching. -/
def Entries.LiveTrial : Prop :=
  ∃ (tests : ∀ ν j x y, {t : Physical.CentreTest (p₀.seed ν j x y) (allowance η B₀) (X ν j x) //
        t.y = R.target ν j x y})
    (extra : (fest p₀.I p₀.M).Cast → Prop), (∀ᶠ b in p₀.I.season.L, extra b) ∧
    ∀ᶠ m in atTop, u.success m → ∀ (s : Positions (w := z) (k := κ) (Γ := Γ)
        (n := n) (a := sam) (u := u) (e := depth) m alt (fun l => v.programs.len l m))
      (b₁ : Charts (p₀ := p₀) (m := m)), ok m s → extra b₁.cast →
      Prepared (R.usingTests tests) s b₁ →
        Entries.MatchedPhase v (hr := hr) hsel hsq alt I tails hη herr ht ψ R P₀ t₀ m s b₁

set_option maxHeartbeats 400000 in
/-- The comparison is read on the same signed table, in the original order. -/
theorem Entries.LiveTrial.windows
    (scale : (r.round.k i : ℝ) = (((κ i₀) ^ 2 : ℕ) : ℝ))
    (live : Entries.LiveTrial v (hr := hr) hsel hsq alt I tails hη herr ht ψ R P₀ t₀ ok) :
    WindowComparison (Γ := Γ) (i := i₀) (k := κ) (a := sam) (u := u) (alt := alt)
      (len := fun m l => v.programs.len l m) R (Reverse.Place.mk pool)
      ((v.programs.rows.table pool cloud hr).matched
        (Prescribed.matching hr (v.programs.padded ψ))).reports P₀ t₀
      (fun m l ν j => v.programs.weight l m ν (alt ν) j) ok := by
  obtain ⟨tests, extra, he, run⟩ := live
  exact Entries.matched_windows v hsel hsq alt I tails hη herr ht ψ R P₀ t₀
    scale tests extra he ok run

end PreparedPlan
end
end SectionConjecture.LogBound.TorusLevels
