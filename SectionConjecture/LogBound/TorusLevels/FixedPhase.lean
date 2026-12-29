import SectionConjecture.LogBound.TorusLevels.MatchedPhase
import SectionConjecture.LogBound.TorusLevels.CellPrices

/-!
# Fix all receiver orders before opening the issued menu

Trchoice 348–425. Use the single permutation selected along this
cloud at the successful phase for every strike and both directions.
The strike bound comes from the packet counts, before choosing a cell.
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
local instance : OriginalSpaceLaws := OriginalSpaceLaws.holds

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
  {u : ((augmented cloud (v.programs.rows.series pool)).batch.stage.T.retain sel).experiment.Outcome}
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

variable (m : ℕ) (s : Positions (w := z) (k := κ) (Γ := Γ)
        (n := n) (a := sam) (u := u) (e := depth) m alt (fun l => v.programs.len l m))
    (b₁ : Charts (p₀ := p₀) (m := m))
    (φ : ∀ c, Fin (count (Γ i₀) n c) →
      Physical.Phases (augmented cloud (v.programs.rows.series pool)).batch.stage.B.d)
    (receivers : Hubs.Lists p (2 * f.π.a) d u.cloud (u.ok m))

set_option maxHeartbeats 400000 in
/-- On these receivers only the original cell tests remain to be
checked, with the full keys and the common order of their live draws. -/
theorem Entries.fixed_phase
    (run :
      let strikes₀ := v.programs.strikes (j := m) (fun ν _ => alt ν) I tails hη herr ht
      ∀ j₀, (∀ c, Flags.rms ((groups R s b₁ φ c).read
            (Planning.angle (augmented cloud (v.programs.rows.series pool)).batch.stage.setup sel u j₀)) <
          allowance η B₀ / 4 / 2) →
      ∀ (hok : ∀ᶠ l in u.cloud, u.ok m l j₀)
        (ρ : ∀ ν y, Equiv.Perm (Fin (s.L ν y))),
      (∀ᶠ l in u.cloud, ∀ ho hn hf, ordersAt (j := m) ψ u j₀ s.L l ho hn hf = ρ) →
      ∀ (c₀ : ℕ) (hf : ∀ᶠ n in atTop, IsSquare (n + 1) → ∀ hn : v.programs.rows.start m ≤ n,
        ∀ obs, Success cloud (v.programs.rows.series pool) m (n := n) obs →
          strikes₀.Fits hr c₀ n hn),
        OriginalKeys (a := v.programs) strikes₀ hr (v.programs.padded ψ) hsel hok hsq hf alt →
        ∀ c : (strikes₀.matchedMenu hr (v.programs.padded ψ) hsel hok hsq hf).Cell,
          ∀ v₀, receivers.Chosen j₀ v₀ → ∀ ν,
            Nonempty (WindowReading (r := ((v.programs.rows.table pool cloud hr).matched
              (Prescribed.matching hr (v.programs.padded ψ))).reports) R s b₁ φ P₀ t₀ receivers v₀ ν (c.pair ν))) :
    Entries.MatchedPhase v (hr := hr) hsel hsq alt I tails hη herr ht ψ R P₀ t₀ m s b₁ := by
  obtain ⟨c₀, hf⟩ := PricePlan.packetCounts.menu_fits (j := m) (pool := pool)
    (cloud := cloud) (v.blocks.gates v.slices) (a.ready i hi) a.bound
    (v.blocks.prices v.slices v.depths) (fun ν _ => alt ν) I tails hη herr ht
  refine ⟨φ, receivers, fun j₀ small hok => ?_⟩
  obtain ⟨ρ, fixed⟩ := fixed_orders (j := m) ψ u j₀ s.L
  exact ⟨c₀, hf, run j₀ small hok ρ fixed c₀ hf⟩

end PreparedPlan
end
end SectionConjecture.LogBound.TorusLevels
