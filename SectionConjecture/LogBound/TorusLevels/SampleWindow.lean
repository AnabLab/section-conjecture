import SectionConjecture.LogBound.TorusLevels.GridWindow
import SectionConjecture.LogBound.TorusLevels.TrialComparison
import SectionConjecture.LogBound.TorusLevels.MatchedWindows
import SectionConjecture.LogBound.WindowPrice.HeatedLimit

/-!
# A full issued window from signed samples

Trchoice 371–425. Use the same marked source, matching, raw samples
and scale for both signs. The last gate may include a permutation of
the moving page. The heat bound is only required on the selected mesh.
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
local instance sampleWindowLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {d : ℕ} {Y : Roof qbar Set.univ}

open RowAssembly.Lists SignedSamples Schanuel Schanuel.Presentation Schanuel.Pairing

namespace PricePlan

variable {U : Opens D} {w : Working U} (g : PricePlan r E B t w)
  (P : Packet r E D B U.W t i w.w.q)

namespace WindowPrograms

open Volume Flags RecoveredTables Prescribed.Strikes
attribute [local instance] finite

variable {g P} {a : g.WindowPrograms P d Y}
  {j N : ℕ} {η : ℝ} [HasFullValueGroup] {pool : Fountain p}
  {cloud : Cloud w.w P d (g.params i P) Y N}
  {hr : a.rows.LossReads pool cloud} {sel : ℕ → ℕ}
  {u : ((augmented cloud (a.rows.series pool)).batch.stage.T.retain sel).experiment.Outcome}
  {j₀ c₀ : ℕ} {hsel : StrictMono sel} {hok : ∀ᶠ l in u.cloud, u.ok j l j₀}
  {hsq : ∀ᶠ l in u.cloud, IsSquare (sel (u.index l) + 1)}

open Construction Flags Schanuel.ThermalPrice
open HodgeBounds HodgeBounds.DiagramBounds HodgeBounds.FourierGates BoundaryCosts
open ProductDisks PassiveWindows Plant.Readings MarkedWindows MeasuredFlags
open OAI.AlgebraicGeometry.ZilberPink
open scoped Grid Alphabet Classical

local instance : InterpolationSystem := recovery.sky
local instance : GlobalRecentering := GlobalRecentering.holds
attribute [local instance] Physical.mask_full BoundaryCosts.Sampling.full Arena.Facts.holds

local instance : Presentation.Sound := Presentation.Sound.holds
local instance : ValuedLatticeLaws := PadicSchanuel.ValuedLatticeTheory.holds.sound

local notation "Req" => Request (2 * f.π.a) d

variable (alt : Request (2 * f.π.a) d → a.alts j)
  (I : Request (2 * f.π.a) d → LogBound.Test → Type)
  (tails : ∀ ν z, I ν z → Decay) (hη : 0 < η) (herr : g.error = η ^ 2 / 12)
  (ht : ∀ ν z t, (tails ν z t).start ≤ g.cutoff ∧
    (tails ν z t).bound g.cutoff ^ 2 ≤ 2 * g.error)
  {G₀ : Hubs.Lists p (2 * f.π.a) d u.cloud (u.ok j)}
  {w₀ : ∀ i ν, UnitGrid.Torus p (G₀.dim i ν)}
  {z : Construction.Regime} {θ : ∀ l, Thermal (VolumeComparison.tick (sel (u.index l)))}
  {depth : Request (2 * f.π.a) d → LogBound.Test → ℝ}
  {n : Request (2 * f.π.a) d → LogBound.Test → ℕ+}
  {Γ : ℕ → Type} [∀ l, Fintype (Γ l)] {κ : ℕ → ℕ} {i₀ : ℕ} {B₀ : ℝ}
  {X : Request (2 * f.π.a) d → LogBound.Test → Γ i₀ → ℝ}
  {sam : ThermalSamples.Sample (((κ i₀) ^ 2 : ℕ) : ℝ) u.cloud (sel ∘ u.index) θ}
  [sam.c.fuel.Policy] [Fact (FlagTests.FlagTemplateLaws sam.c.fuel.C)]
  {p₀ : Plant sam.c z (Book.accuracy (PassiveWindows.allowance η B₀ / 4 / 2)
    (5 * Request.count (2 * f.π.a) d)) (Γ i₀) n}

local notation "str₀" => a.strikes (fun ν _ => alt ν) I tails hη herr ht
local notation "lev₀" => (((κ i₀) ^ 2 : ℕ) : ℝ)

set_option maxHeartbeats 400000 in
/-- The source may depend on the marking and its prescribed terminal
action. The actual addresses and the invoice stay fixed in both orders. -/
theorem samples_window [CompleteSpace SpreadDescent]
    {hf : ∀ᶠ l in atTop, IsSquare (l + 1) → ∀ hn : a.rows.start j ≤ l,
      ∀ obs, Success cloud (a.rows.series pool) j (n := l) obs → (str₀).Fits hr c₀ l hn}
    (scale : (r.round.k i : ℝ) = lev₀)
    (R : Plant.Readings sam p₀ depth X (PassiveWindows.allowance η B₀))
    (S : Positions (w := z) (k := κ) (Γ := Γ) (n := n) (a := sam) (u := u)
      (e := depth) j alt (fun l => a.len l j))
    (b₁ : Charts (p₀ := p₀) (m := j))
    (φ : ∀ c, Fin (count (Γ i₀) n c) → Physical.Phases
      (augmented cloud (a.rows.series pool)).batch.stage.B.d)
    (ψ : a.Matching pool cloud)
    (cell : ((str₀).matchedMenu hr (a.padded ψ) hsel hok hsq hf).Cell)
    (ν : Req) (P₀ : ℕ → Flags.Presentation) (t₀ : ℝ)
    {α : LogBound.Test → Type} {f₁ f₂ : ∀ b, Term (α b)}
    (recv : ∀ b, Fin (S.L ν (alt ν)) →
      Reverse.Local (f₁ b) (f₂ b) ((sam.priceBoard (S.V (ν, b)) j).count : ℕ))
    (grids : ∀ b, ∃ op : Volume.Operands.{1} (S.L ν (alt ν)),
      ∃ t : MarkedSource (groups R S b₁ φ (ν, b)) j
        (Planning.angle (augmented cloud (a.rows.series pool)).batch.stage.setup sel u j₀)
        (X ν b) op (η / 2) (PassiveWindows.allowance η B₀),
        HEq t.lift (fun l => (entry (Γ i₀) n (ν, b) l).1) ∧
        HEq t.e (Equiv.refl (Fin (S.L ν (alt ν)))) ∧
        (∀ᶠ l in u.cloud,
          let W := (sam.priceBoard (S.V (ν, b)) j).board.P
          Output.Family.weight (f₁ b) (f₂ b) W = Output.Family.weight t.u t.v W ∧
          a.weight (sel (u.index l)) j ν (alt ν) b = Output.Family.weight (f₁ b) (f₂ b) W) ∧
        letI := t.nz
        let run := PassiveWindows.programs t.a t.e
        let raw := unmatchedCell (a := a) cell
        ReceiverEvidence ψ raw S.positive S.stable ν b G₀ w₀ true
          (fun i => (recv b i).forward) ∧
        ReceiverEvidence ψ raw S.positive S.stable ν b G₀ w₀ false
          (fun i => (recv b i).backward) ∧
        (∀ q : ((str₀).mesh ν b).mesh.Q,
          let strike := PeriodBounds.signal lev₀ j * (q : ℝ)
          WindowPrice.Samples u.cloud (fun f => (run f).forward) strike
            (fun l => (trial raw ν b S.L true q l).source) ∧
          WindowPrice.Samples u.cloud (fun f => (run f).backward) strike
            (fun l => (trial raw ν b S.L false q l).source) ∧
          ∃ D N A : ℝ, 8 * D + 2 ≤ N ∧ (t.u.size + t.v.size : ℝ) + 2 ≤ N ∧ 0 ≤ A ∧
            ∀ f, (run f).forward.HeatedAt sam.c.large j D N A strike ∧
              (run f).backward.HeatedAt sam.c.large j D N A strike) ∧
        ∃ i, ∀ k, ArchDecay.Covered (tails ν b i) (cell.pair ν b).Rc (run k).forward)
    (tailP : ∀ b, ∃ i, ∀ k, WireDecay.Covered (tails ν b i)
      (cell.pair ν b).Rp (recv b k).forward)
    (paid : ReceiverFields (fun b => ValuedWindow.operands (fun k => (recv b k).forward)
      (S.positive ν (alt ν)) (units (P.two w.w) 0 j).R_pos) η (fun b =>
      RaySizes.raw (κ i₀) ((κ i₀ : ℝ) / 2) t₀ (j + 4) *
        RaySizes.energy ((P₀ i₀).registers.reference b) (2 * ((P₀ i₀).s + 4)))) :
    Nonempty (WindowReading (r := ((a.rows.table pool cloud hr).matched
      (Prescribed.matching hr (a.padded ψ))).reports)
      R S b₁ φ P₀ t₀ G₀ w₀ ν (cell.pair ν)) := by
  refine grid_window (a := a) (j := j) (hr := hr) (hsel := hsel)
    (G₀ := G₀) (w₀ := w₀) (κ := κ) (i₀ := i₀) (Γ := Γ) (sam := sam)
    (hok := hok) (hsq := hsq) (hf := hf) alt I tails hη herr ht scale R S b₁ φ ψ cell ν P₀ t₀
    recv ?_ tailP paid
  intro b
  obtain ⟨op, t, lift, e, cost, east, west, samples, decay⟩ := grids b
  refine ⟨op, t, lift, e, cost, ?_, decay⟩
  let _ := t.nz
  let run := PassiveWindows.programs t.a t.e
  let raw := unmatchedCell (a := a) cell
  have sc := (matched_scales scale cell ν b).2
  intro q
  constructor
  · refine trial_comparison ψ raw S.positive S.stable ν b true _
      (fun i => (run i).forward) east ?_ ?_ q
    · intro r₁
      rw [show ((matchedCell raw (a.padded ψ)).pair ν b).Rc = _ from sc]
      exact (samples r₁).1
    · intro r₁
      obtain ⟨fwd, _, D, N, A, d, size, hA, heat⟩ := samples r₁
      exact WindowPrice.Samples.heated (z := trial raw ν b S.L true r₁) fwd
        (fun f => (heat f).1) d size hA
  · refine trial_comparison ψ raw S.positive S.stable ν b false _
      (fun i => (run i).backward) west ?_ ?_ q
    · intro r₁
      rw [show ((matchedCell raw (a.padded ψ)).pair ν b).Rc = _ from sc]
      exact (samples r₁).2.1
    · intro r₁
      obtain ⟨_, rev, D, N, A, d, size, hA, heat⟩ := samples r₁
      rw [add_comm (t.u.size : ℝ)] at size
      exact WindowPrice.Samples.heated (z := trial raw ν b S.L false r₁) rev
        (fun f => (heat f).2) d size hA

end WindowPrograms
end PricePlan
end
end SectionConjecture.LogBound.TorusLevels
