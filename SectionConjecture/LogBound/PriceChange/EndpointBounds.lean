import SectionConjecture.LogBound.TraceCharts.AllWindowBounds
import SectionConjecture.LogBound.TraceCharts.RawScores
import SectionConjecture.LogBound.PriceChange.EndpointBank

/-!
# One rate at every fibre of the collected cover

Trmean 217–268, 316–323. Use the registered score bound including the margin for the raw
strike. The moving page pays once per factor of the pile. Its full
belt adds no operator multiplier.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound

noncomputable section

open Filter OAI.Analysis.Harmonic OAI.NumberTheory.Transcendence
open PeriodBounds VolumeComparison Puiseux Groups
open Schanuel Presentation Circuit CAT Window
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost Construction JointPlan Flags
open HodgeBounds.DiagramBounds ProductDisks BoundaryCosts HodgeBounds
open FinitePanels Schanuel.Pairing FullRows LeafLinks LeafPlacement LeafTemplates
open BoundaryCosts.Physical LeafGates ArchOutput
open scoped Alphabet Classical

local instance endBoundsSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

namespace SeedEstimates.ArchSlice

open OAI.AlgebraicGeometry.ZilberPink
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice ShearCalibration AnnularComparison
open Schanuel.ThermalPrice PriceChange PriceBounds
open scoped Grid

attribute [local instance] mask_full Sampling.full

open OperandSheets CostedLists PriceRows MarkedCatalogue

variable {B : Type} [Fintype B] {ι : B → Type} [∀ z, Finite (ι z)]
    {k J α η' : ℝ} (v : Moving ι k J α) (η : ℝ) (s : Program k η' J α)

variable (n : ℕ) (M : Reg ℕ)
    {g N : ℕ} {Λ : Trace.Basis g} {U : Set (Trace.Space g)}
    (G : TraceCharts.GraphData g Λ U N) [NeZero N] [NeZero G.w] (d : ℕ → ℕ) [∀ i, NeZero (d i)]
    {R : Type} {m m' : Menu} (hm : v.prep.meal.menu = m) (hm' : s.prep.meal.menu = m')
    {t C ζ : ℝ} {r : R → List ℝ} (fit : Fits (Sum.elim (pairSites k m m') r) t)
    (F : SignalTerms.Tree R) (q : ℕ) (hc : 0 < C) (K : ℝ) (hz : 0 < ζ)
    (D : DigitLayout (v.page η n) M (scalarPage s n) (pairSites k m m') r)
    (hw : ((v.page η n).prod (M.prod (scalarPage s n))).Dyadic)
    (i : ℕ)

local notation "design₀" => pairDesign fit F q hc K hz
local notation "X₀" => v.page η n
local notation "Y₀" => scalarPage s n
local notation "time₀" => VolumeComparison.tick i

local notation "bank₀" => hBank v η s n M G.w d fit F q hc K hz D hw i

variable {A : Type} (p : A → HRead v) {Y : Type} [Fintype Y]
    (b : ∀ j, (p j).moving.Chart Y)

open OperandLetters PlacementMean

open InternalSheets TraceCharts Topology MovingGates SignedSamples Pivot TraceRows

variable (ξ : Bool ↪ Y)
local notation "entry₀" => hLetter v η s n M G.w d hm hm' fit F q hc K hz D hw i p b (fun _ => ξ)

local notation "temp₀" => rowTemplate v η s n M G.w d hm hm' fit F q hc K hz D hw i p b ξ
local notation "pages₀" => Reg.prod X₀ (M.prod Y₀)
local notation "leg₀" => FixedPorts.leg pages₀ G.w d t time₀ q i

variable {hk : 2 ≤ k} {j : ℕ} {cap strike : ℝ}
    (a₀ : A) (dir : Bool) (hU : IsOpen U)
    (hgen : Algebra.adjoin G.R (Set.range G.coord) = ⊤)
    (hρ : ∀ f, ∀ z ∈ U, AnalyticAt ℂ (fun z => G.ρ z f) z)
    (Z : (G.D →+* ℂ) → Fin G.w → Fin (G.w * d i) →
      Tags (counter k (melodies k η) n) i (v.p.inputsOf ι) ℂ)
    (hZ : ∀ (V : Set (Trace.Space g)), IsOpen V → V ⊆ U →
      ∀ Q : Trace.Space g → G.D →+* ℂ,
      (∀ z ∈ V, (∀ f, Q z (algebraMap G.R G.D f) = G.ρ z f) ∧
        ∀ f, AnalyticAt ℂ (fun w => Q w f) z) →
      ∀ w l y, Holo V fun z => (Z (Q z) w l y).val)

variable (p₀ : ℕ) {δ : ℝ}

local notation "level₀" => units hk i j
local notation "sig₀" => PeriodBounds.signal k j
local notation "terms₀" a => alignTerm p₀ δ (GatedTrees.Pair.term (OperandLetters.Design.pair design₀) sig₀ a)
local notation "radii₀" a => align p₀ δ (GatedTrees.Pair.radius (OperandLetters.Design.pair design₀) sig₀ a)

local notation "cover₀" => collectedCover (hk := hk) (j := j) (strike := strike) (p₀ := p₀) (δ := δ)
  v η s n M G d hm hm' fit F q hc K hz D hw i p b ξ a₀ dir hU hgen hρ Z hZ

private theorem pair_scores [Fact p₀.Prime] (hδ : 0 < δ)
    {A : Type} (P : GatedTrees.Pair A hc K ζ)
    (e : Level) (dir : Bool) {cap strike rate : ℝ}
    (hq : |strike| ≤ cap) (hpay : P.scoreBound + (cap + δ / e.R) ≤ rate) :
    let H := rate * e.R / e.lam
    let u := alignTerm p₀ δ (P.term e.R (!dir))
    let v := alignTerm p₀ δ (P.term e.R dir)
    let W := SignalTerms.scores 1 (-(e.R * strike)) (Branch.compile v)
    (∀ l, |(Stack.Window.labels (Branch.compile u) W l).2 / e.lam| ≤ H) ∧
      |align p₀ δ (P.radius e.R (!dir)) / e.lam| ≤ H ∧
        |(align p₀ δ (P.radius e.R dir) - e.R * strike) / e.lam| ≤ H := by
  have h := (P.row_format.choose_spec e.R e.R_pos (!dir)).2.2
  have h' := (P.row_format.choose_spec e.R e.R_pos dir).2.2
  have hle : e.R * P.scoreBound + δ ≤ e.R * (rate - cap) := by
    have hp : P.scoreBound + δ / e.R ≤ rate - cap := by linarith
    simpa only [mul_add, mul_div_cancel₀ _ e.R_pos.ne'] using
      mul_le_mul_of_nonneg_left hp e.R_pos.le
  refine raw_scores (alignTerm p₀ δ (P.term e.R (!dir))) (alignTerm p₀ δ (P.term e.R dir)) e
    (N := rate) (C₁ := align p₀ δ (P.radius e.R (!dir)))
    (C₂ := align p₀ δ (P.radius e.R dir)) ?_ ?_ ?_ ?_ hq le_rfl
  · exact fun l => (alignTerm_le (p := p₀) hδ (fun j => h (.inl (.inl j))) l).trans hle
  · exact fun l => (alignTerm_le (p := p₀) hδ (fun j => h' (.inl (.inl j))) l).trans hle
  · exact (align_le (p := p₀) hδ (h (.inr false))).trans hle
  · exact (align_le (p := p₀) hδ (h' (.inr false))).trans hle

set_option maxHeartbeats 400000 in
/-- The estimates are required on every graph lift and only on
the actual shots. Use the scalar of the reference occurrence in every window. -/
theorem collected_bounds [Fact p₀.Prime] (hδ : 0 < δ) (τ : qbar →+* ℂ) (z : Bool → ℂ)
    (hscalar : ∀ c, AbsoluteGate τ z (((entry₀) a₀ c).gS))
    (fallback : Fin G.w → Stack.Window (bank₀).bank (level₀).lam
      (Branch.compile (terms₀ (!dir)))
      (SignalTerms.scores 1 (-((level₀).R * strike)) (Branch.compile (terms₀ dir))))
    (ma sa rate : ℝ) (hn : 0 ≤ ma + sa) (hpay : ma + sa ≤ rate)
    (hq : |strike| ≤ cap) (hscore : (design₀).pair.scoreBound + (cap + δ / (level₀).R) ≤ rate)
    {A₀ B₀ : ℝ} (hA : 1 ≤ A₀)
    (hM : ∀ y ∈ U, ∀ δ : G.D →+* ℂ,
      (∀ f, δ (algebraMap G.R G.D f) = G.ρ y f) → ∀ w l j,
      Op (Z δ w l j).val A₀ ∧ Op (Z δ w l j)⁻¹.val A₀)
    (hS : ∀ c,
      let g := evalUnit τ z (((entry₀) a₀ c).gS) (hscalar c)
      Op g.val B₀ ∧ Op g⁻¹.val B₀)
    (hm'₀ : A₀ ^ factors v.prep.pile ≤ Real.exp (ma * (level₀).R / (level₀).lam))
    (hs'₀ : B₀ ≤ Real.exp (sa * (level₀).R / (level₀).lam)) :
    let F₀ := (cover₀) τ z hscalar fallback
    let H := rate * (level₀).R / (level₀).lam
    ∀ y ∈ U, ∀ f, F₀.π f = TraceRows.project Λ y → Bounds (F₀.W f) (Real.exp H) (Real.exp H) H := by
  have h := pair_scores hc K p₀ hδ (design₀).pair level₀ dir hq hscore
  refine G.leafCover_bounds (B := (bank₀).bank) (θ := (level₀).lam) (A := Branch.compile (terms₀ (!dir)))
    (D := SignalTerms.scores 1 (-((level₀).R * strike)) (Branch.compile (terms₀ dir))) ((temp₀) a₀)
    (fun δ w c _ _ => v.beltValue η n i hm c.1.1 (Z δ w))
    (fun _ c _ _ => evalUnit τ z (((entry₀) a₀ c.1).gS) (hscalar c.1))
    (fun w c => (bank₀).prep w (.inr c.1) c.2) leg₀
    (bank₀).present (bank₀).future (fun _ => radii₀ (!dir)) (fun _ => radii₀ dir)
    ((level₀).R * strike) fallback hU hgen hρ
    (fun V hV hVU Q hQ w c _ _ =>
      v.beltValue_holo η n i hm c.1.1 V (fun z => Z (Q z) w) (hZ V hV hVU Q hQ w))
    (G.windowEstimates _ _ _ _) level₀ (fun _ => ma) (fun _ => sa) rate
    (fun _ => hn) (fun _ => hpay) ?_
    (raw_wire (bank₀).bank leg₀ (FixedPorts.plain_leg pages₀ G.w d t time₀ q i)
      level₀ (hn.trans hpay)) h.1 (fun _ => h.2.1) (fun _ => h.2.2)
  intro y hy δ₁ hδ₁ w c l a
  have m₀ := v.beltValue_op η n i hm c.1.1 (Z δ₁ w) hA (hM y hy δ₁ hδ₁ w)
  exact ⟨⟨m₀.1.mono hm'₀, m₀.2.mono hm'₀⟩,
    ⟨(hS c.1).1.mono hs'₀, (hS c.1).2.mono hs'₀⟩⟩

end SeedEstimates.ArchSlice
end
end SectionConjecture.LogBound
