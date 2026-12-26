import SectionConjecture.LogBound.CatalogueLevels.PhysicalReplica
import SectionConjecture.LogBound.CatalogueLevels.ClearedCentres
import SectionConjecture.LogBound.TorusLevels.InstallAtSpeed
import SectionConjecture.LogBound.TorusLevels.PairedMode

/-!
# From physical replicas to installation at the fixed cap

Trsync 100–164 and 179–186, trchoice 396–405,
Proof-PrescribedRows §§5–9. The growing
dyadic mode depends on the retained index. At each such index, keep it
fixed over the replica tail. The physical comparison uses the original
products at their full readings on every lift.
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
local instance physicalAtSpeedLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {d : ℕ} {Y : Roof qbar Set.univ}

open MarkedAgreement MarkedTransfer MarkedLimits
open RowAssembly.Lists

variable {place : Reverse.Place p} {pair : Pair p Y}
  {he : A.rate.exponent + A.exponent ≤ C₁}

open Construction ProductDisks PassiveWindows
open OAI.AlgebraicGeometry.ZilberPink.Nonstandard

local instance physicalAtSpeedDigit : Digit := ⟨2, Nat.prime_two⟩
local instance physicalAtSpeedArena : Arena.Facts := Arena.Facts.holds

variable {O : ℕ → Opens D} {w : ∀ j, Working (O j)}

open JointInputs

namespace PriceSequence

variable (g : PriceSequence r E B t d place pair L hv he w)
  (q : Selected g.data) {ha : r.Affine} {z₀ : Regime} {sel : ℕ → ℕ → ℕ → ℕ}
  (u₀ : ((design ha q.costs z₀).plan.experiments sel).s.Schedule)
  (M : ∀ i, g.modesAt q u₀ i)
  {S : MarkedWires.Shape} {width δ : ℝ} {R₀ t₀ : ℕ}

attribute [local instance] JointPlan.Frame.finite JointPlan.Frame.metric

open JointPlan MeasuredFlags

variable {N l₀ : ℕ} (y : PhysicalLayer u₀ N l₀)

/-- Only the physical comparisons, before the full-population bound
and the passage to a common length for all five charts. -/
def PhysicalChecks (frame : JointPlan.Frame S (2 * f.π.a) d)
    (width : ℝ) (t₀ : ℕ) (δ : ℝ) (slope : ℕ → ℝ) : Prop :=
    let ε := r.window.lambda₀
    let cap := JointPlan.Frame.distanceCap S width ε t₀
    let size := (Register.retained u₀ r.round).k
    let w₀ := (Register.schedule u₀ r.round).scale
    let grid := ThermalSamples.input u₀ y.V y.free
    ∀ P : ℕ, P + 1 ≤ N → frame.Displayed w₀ size P y.L.toFilter →
      frame.common.Room w₀ size P y.L.toFilter → frame.arc.Room w₀ size P y.L.toFilter →
      ∀ L₀ : frame.LayerDistances grid y.g width ε slope t₀,
      L₀.common = frame.commonProduct y.g P size slope width ε →
      L₀.arc = frame.arcProduct y.g P size slope width ε →
      ProbeReadings.OrdinaryRays frame grid width ε t₀
        L₀.rayF L₀.rayE L₀.rayGraph L₀.rayV L₀.rayH →
      ∀ᶠ i in y.L.toFilter, (∀ a j, L₀.distance i a j ^ 2 ≤ cap ^ 2) →
        (∀ ν j a, |L₀.fullProbe i ν j a| ≤ cap) →
        ∀ᶠ m in atTop, (u₀.result (i + 2)).success m →
          PhysicalReplica (Γ := frame.Γ) place (retained u₀ i).reports (thin u₀ i) (result u₀ i) m
            (frame.presentation w₀ width ε) w₀ t₀ i (L₀.fullProbe i) (δ / 100) cap z₀

/-- The ordinary readings of the very table used for the comparisons
give the rank correction at exactly the prescribed tolerance. -/
theorem atSpeed_of_physical (hδ : 0 < δ)
    {slope : ℕ → ℝ} {frame : JointPlan.Frame S (2 * f.π.a) d}
    (hd : y.Displays frame width slope)
    (hu : ∀ i b, frame.law.weight i b = (Fintype.card (frame.Γ i) : ℝ)⁻¹)
    (centres : ∀ L₀ : frame.LayerDistances (ThermalSamples.input u₀ y.V y.free) y.g width
      r.window.lambda₀ slope t₀, L₀.HasCentres (Register.retained u₀ r.round).k
        (Register.retained u₀ r.round).depth r.window.toBand R₀)
    (late : g.PhysicalChecks q u₀ y frame width t₀ δ slope) :
    g.AtSpeed q u₀ y S width R₀ t₀ δ slope := by
  refine ⟨frame, hd, ?_⟩
  intro P hp hdisplay hc ha L₀ he hf ho
  refine ⟨centres L₀, ?_⟩
  filter_upwards [late P hp hdisplay hc ha L₀ he hf ho] with i hi hx hb
  filter_upwards [hi hx (fun ν => (hb ν).2)] with m hm hs
  exact (hm hs).native (div_pos hδ (by norm_num)) JointPlan.Frame.distanceCap_nonneg (hu i) hb

open JointPlan.Centres Groups MarkedWires

attribute [local instance] fibreFintype LiftPairing.fibreNonempty

/-- Choose the actual table before fixing the products. At the selected mode
it suffices to construct physical books on a table for which the original
block and its match with the chosen nomination are still available. -/
theorem atSpeed_of_cuts (nom : Nominates) (hδ : 0 < δ)
    {W I X O' : FI} {band : CentralBand}
    (common arc : WireSide W (2 * f.π.a) d R₀ band)
    {S₀ E₀ K₀ : Type} [CommRing S₀] [CommRing E₀] [Algebra S₀ E₀]
    [Field K₀] [IsAlgClosed K₀] [CharZero K₀] [Algebra.IsAlgebraic ℚ K₀]
    [Module.Free S₀ E₀] [Module.Finite S₀ E₀] [Algebra.Etale S₀ E₀] [Nontrivial E₀]
    (P : LiftPairing (S := S₀) E₀ K₀) (v : ℕ → K₀ →+* ℂ)
    (energy C : ℝ) (n : ℕ)
    {a₁ s₁ : ℝ} {ready : ℕ → ℚ → ℚ → ℕ → Prop}
    (qq : (Register.retained u₀ r.round).RetainedPair r.window.toBand y.L ready a₁ s₁)
    (hN : band.radius + 1 ≤ N)
    (hr : Module.finrank ℤ common.source.read.ker = Module.finrank ℤ arc.source.read.ker)
    (hd : 0 < d) (hR : d < R₀) (H₀ : Ranks.Hodge (2 * f.π.a) d R₀)
    (harc : ∀ i, (arc.polynomial ((Register.schedule u₀ r.round).scale i)).c = 0)
    (mc : ℕ → common.Cut) (ma : ℕ → arc.Cut) :
    let w₀ := (Register.schedule u₀ r.round).scale
    let size := (Register.retained u₀ r.round).k
    let slope := fun i => (qq.σ i : ℝ)
    let C' := Centres.Display.activeConstant C band.radius
    let n' := Centres.Display.dormantPower band.radius n
    let Block := LiftPairing.BlockInput common arc r.window.toBand energy v w₀ size slope C n H₀ I X O'
    ∀ keep : ∀ i, P.Γ i → Block i → Prop,
    (∀ᶠ i in y.L.toFilter, ∀ x, ∃ s : Block i, keep i x s ∧
      (mc i).Covers s.μ ∧ (ma i).Covers s.ν) →
    (∀ T₀ : ∀ i, P.Γ i → Option (LiftMatrices W I X O' (2 * f.π.a) d R₀),
      let F₀ := P.pairedFrame common arc v energy w₀ size slope C' n' T₀ (fun _ _ _ => 0)
      y.Displays F₀ band.width slope →
      (∀ᶠ i in y.L.toFilter, F₀.good i = Set.univ ∧ ∀ x, ∃ z, T₀ i x = some z ∧ z.H = H₀ ∧
        ∃ (s : Block i) (t : z.Nomination common arc r.window.toBand energy (w₀ i) (size i)),
          keep i x s ∧ s.Matches z t) →
      g.PhysicalChecks q u₀ y F₀ band.width t₀ δ slope) →
    g.AtSpeed q u₀ y (Centres.Restriction.systems W (2 * f.π.a) d R₀ I X O').shape
      band.width R₀ t₀ δ slope := by
  intro w₀ size slope C' n' Block keep hkeep hphysical
  obtain ⟨T₀, hdisp, htable, hcentres⟩ :=
    y.centres_of_cuts common arc P v energy C n qq nom hN hr hd hR H₀ harc mc ma keep hkeep
  exact g.atSpeed_of_physical q u₀ y hδ hdisp (fun _ _ => rfl) (hcentres t₀)
    (hphysical T₀ hdisp htable)

open Flags Realization RetainedTests CalibratedSides ChosenModes

variable (common arc : ℕ → ℚ → ℚ → ℕ → Prop)

/-- Select the mode and both usable lists before invoking the centre
and physical book calculation at that mode. No condition on a moving
mode has to be established before the pair is retained. -/
theorem installed_at_paired_speed (hδ : 0 < δ)
    {E₀ : Set ℝ} (hE : E₀.Countable) {A₀ : ℝ → Set ℝ} (hA : ∀ s, (A₀ s).Countable)
    (hc : ∀ a s : ℚ, r.window.admits a s → ∀ n ≥ 2, ∀ᶠ i in y.L.toFilter, common i a s n)
    (ha' : ∀ a s : ℚ, r.window.admits a s → ∀ n ≥ 2, ∀ᶠ i in y.L.toFilter, arc i a s n)
    (h : ∀ s ∈ Active.interval r.window.toBand, s ∉ E₀ →
      ∀ a ∈ Set.Ioo r.window.lower r.window.upper, a ∉ A₀ s →
      ∀ v : (Register.retained u₀ r.round).RetainedPair r.window.toBand y.L
        (fun i a s m => g.Listed q u₀ i a s m ∧ PairedReady common arc i a s m) a s,
        y.g.Readings (Register.retained u₀ r.round) r.window.toBand S (2 * f.π.a) d R₀ t₀
          width r.window.lambda₀ (fun i => (v.σ i : ℝ)) →
        ∃ (a₀ c₀ : ℝ) (ha₀ : 0 ≤ a₀) (R : y.budget.Radii c₀)
          (T : y.budget.ListAt a₀ c₀) (π : ℕ → Demand),
        let P := y.region ha₀ R T
        ∀ A : P.fields.E.calibration.Amplitudes,
        (∀ᶠ i in y.L.toFilter, g.PairedAt q u₀ M common arc i (v.α i) (v.σ i) (A.m i)) →
        (∀ᶠ i in y.L.toFilter,
          Calibration.Usable (r := Register.schedule u₀ r.round) P.fields.ok i (A.m i)) →
        (∀ᶠ i in y.L.toFilter,
          Calibration.Usable (r := Register.schedule u₀ r.round) (impose P π).fields.ok i (A.m i)) →
        Tendsto (fun i => Amplitude.dyadic (A.m i) * Real.log ((Register.retained u₀ r.round).k i))
          y.L.toFilter atTop →
        g.AtSpeed q u₀ y S width R₀ t₀ δ (fun i => (v.σ i : ℝ))) :
    g.Installed q u₀ M S width R₀ t₀ δ (JointPlan.Frame.distanceCap S width r.window.lambda₀ t₀) := by
  refine g.installed_at_speed q u₀ M hδ y (ready := PairedReady common arc) hE hA
    (paired_ready common arc (B := r.window.toBand) hc ha') ?_
  intro s hs hse a ha hae v slope hv _
  obtain ⟨a₀, c₀, ha₀, R, T, π, htest⟩ := h s hs hse a ha hae v hv
  obtain ⟨A, hp, hu, hi, ht⟩ := g.paired_mode q u₀ M y common arc v ha₀ R T π
  exact htest A hp hu hi ht

end PriceSequence
end
end SectionConjecture.LogBound.TorusLevels
