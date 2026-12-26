import SectionConjecture.LogBound.PriceChange.Interpose
import SectionConjecture.LogBound.PriceChange.Joint
import SectionConjecture.LogBound.PriceChange.PairedTerms
import SectionConjecture.LogBound.LeafLinks.Calibrated
import SectionConjecture.LogBound.LeafTemplates.PairDisplay

/-!
# Paired digit charts at the physical sample

Trwindow 209–221, trcal 449–478 and trmean 53–88. Take the two
inputs before applying their gates. Install the transport modes at
the origin in both operands and read the resulting joint points at
the companion prices.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange

noncomputable section

open Filter OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel
open Presentation Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Construction BoundaryCosts Schanuel.ThermalPrice
open SeedEstimates LeafLinks LeafPlacement LeafTemplates ArchProducts
open PriceBounds BoundaryCosts.Physical PeriodBounds.ExactCosts Arith
open SurfaceEnergy.JetCost ProductDisks
open scoped Alphabet Grid

local instance transportInputsSky : InterpolationSystem := recovery.sky

variable [OriginalSpaceLaws] {k η ε e : ℝ} {w : Regime}
    {U : Ultrafilter ℕ} {τ : ℕ → ℕ} {T : ∀ i, Thermal (VolumeComparison.tick (τ i))}
    {a : ThermalSamples.Sample k U τ T} [a.c.fuel.Policy]
    [laws : Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
    {I : a.c.fuel.SynchronizedShift a.c.fuel.A}

section Seeds

variable {s : Seeds I (melodies k η) w ε} (p : SamplingData (a := a) s e)
    {r n : ℕ} (cal : WindowCalendar w k e)
    {b : (fest I (melodies k η)).Cast} (hb : b.n = r + 3)
    (φ : Phases n) (disk : s.Disk b)
    {m m' : Menu} (hm : s.d.meal.menu = m) (hm' : s.d'.meal.menu = m')

local notation "mark" => SamplingData.sample p cal r b hb φ
local notation "chart₀" => Seeds.Realized.chart (mark) disk
local notation "src₁" => atSlot s.d'.meal (same s.d'.meal hm')
local notation "right₀" => fun j => LeafPlacement.before (RecoveryOrders.K (fest I s.M') b.n)
  a.c.pod.C ((src₁) j)

/-- Warmth of the scalar table only uses its mode schedule. -/
theorem transport_scalar_warm {η' : ℝ} (hη : s.M' = melodies k η') :
    (chart₀).Y.post.Warm := by
  change ((fest I s.M').table b.n (s.Y' × s.d'.W) s.d'.pile).post.Warm
  rw [hη]
  exact table_warm (c := a.c) I η' b.n _ _

local notation "X₀" => RecoveryOrders.table (fest I (melodies k η)) b.n (s.Y × s.d.W) s.d.pile
local notation "Y₀" => RecoveryOrders.table (fest I s.M') b.n (s.Y' × s.d'.W) s.d'.pile

variable (src : Slot (LeafPlacement.layout m) → LeafColumns.Source a.c.pod
      ((fest I (melodies k η)).table b.n (s.Y × s.d.W) s.d.pile))
    (hsrc : ∀ i, (src i).x = LeafPlacement.before ((fest I (melodies k η)).K b.n)
      a.c.pod.C (atSlot s.d.meal (same s.d.meal hm) i))
    (hscalar : ((p.sample cal r b hb φ).chart disk).Y.post.Warm)
    (M : Safe a.c.pod.C.mood) (hM : M.post.Warm)
    {R : Type} {u : R → List ℝ} {t C ζ : ℝ}
    (hf : Fits (Sum.elim (pairSites k m m') u) t)
    (F : SignalTerms.Tree R) (q : ℕ) (hc : 0 < C) (K : ℝ) (hz : 0 < ζ)
    {R₀ : Roof qbar Set.univ} (d : ThermalSamples.Companion R₀ a)

local notation "plan" => pairDesign hf F q hc K hz
local notation "joint" => Safe.post X₀ ◇ M.post ◇ Safe.post Y₀
local notation "send" => PriceChange.cell (W := a.c.pod.W) (p' := d.price) d.agree
local notation "insert₀" => interpose (W := a.c.pod.W)
  (X := Safe.post X₀) (Y := Safe.post Y₀) M.post

set_option maxHeartbeats 400000 in
include hsrc hscalar hM in
/-- One digit chart for each pair of actual preparation slots and
each supplied joint reference. Only the initial value of the moving
source is used. The scalar mode schedule may be arbitrary. -/
theorem transport_inputs (G : GHZ.System d.sample.c.pod.W)
    (y : R → Hall a.c.pod.C (X₀ ◇ Y₀))
    (hY : ∀ j, Displays (y j) (u j)) :
    ∃ (D : ∀ l, Fin ((plan).g l) → ThermalReg a.c.pod.W.thermalScale)
      (_cf : ∀ l j i, GHZ.Config (D l j i)) (π : ∀ l i, (joint) i ≃ ∀ j, D l j i),
      (∀ l j, (D l j).Warm) ∧
      ∀ l, send (Sum.elim
        (pairedStates (c := chart₀) (m := m) (m' := m') (Y := M.post ◇ (chart₀).Y.post)
          src (fun j => cellO a.c.pod.W M.post ⊠ ((right₀) j).toCell))
        (fun j => (insert₀) (y j).toCell) l) =
        run (MatrixIso.perm (X := row (D l)) (Y := joint) fun i => (π l i).symm)
          (templates G (D l) fun j => ((plan).θ l j : ℝ) * t) := by
  have hs (i : Slot (LeafPlacement.layout m)) (j : Slot (LeafPlacement.layout m')) :
      Displays ((src i).x ⊠ (right₀) j) (sites k m i ++ sites k m' j) := by
    rw [hsrc i]
    exact pair_display (fest I (melodies k η)) (fest I s.M') s.d s.d' b.n hm hm' i j
  exact interposed_columns (b := a.c.pod.b) (s := a.c.pod.s) (p := a.c.pod.p)
    (p' := d.price) (X := X₀) (Y := Y₀) (m := m) (m' := m')
    laws.out d.laws.out G d.step d.agree hf F q hc K hz M
    (sample_warm p cal r b hb φ disk) hM hscalar (fun i => (src i).x) (right₀) y hs hY

end Seeds

section Paired

variable [Arena.Facts] {J : ℝ} (v : Paired a I w η J ε e) (he : 0 < ε)
    (inner : ∀ β ≤ w.βmax, ∀ z : ℂ, ‖z‖ ≤ Real.exp (-w.C * k) → z ∈ specDom (k ^ β))
    {r n : ℕ} (cal : WindowCalendar w k e)
    {b : (fest I (melodies k η)).Cast} (hb : b.n = r + 3)
    (φ : Phases n) (disk : (v.seed he inner).Disk b)
    {m m' : Menu} (hm : v.moving.prep.meal.menu = m) (hm' : v.scalar.prep.meal.menu = m')

local notation "mark" => SamplingData.sample (Paired.sampling v he inner) cal r b hb φ
local notation "chart₀" => Seeds.Realized.chart (mark) disk
local notation "src₀" => calibratedSource v he inner b (same v.moving.prep.meal hm)
local notation "src₁" => atSlot v.scalar.prep.meal (same v.scalar.prep.meal hm')
local notation "right₀" => fun j => LeafPlacement.before
  (RecoveryOrders.K (fest I (melodies k v.η')) b.n) a.c.pod.C ((src₁) j)

variable (M : Safe a.c.pod.C.mood) (hM : M.post.Warm)
    {R : Type} {u : R → List ℝ} {t C ζ : ℝ}
    (hf : Fits (Sum.elim (pairSites k m m') u) t)
    (F : SignalTerms.Tree R) (q : ℕ) (hc : 0 < C) (K : ℝ) (hz : 0 < ζ)
    {R₀ : Roof qbar Set.univ} (d : ThermalSamples.Companion R₀ a)

local notation "plan" => pairDesign hf F q hc K hz
local notation "joint" => Safe.post (ProductDisks.Chart.X chart₀) ◇ M.post ◇
  Safe.post (ProductDisks.Chart.Y chart₀)
local notation "send" => PriceChange.cell (W := a.c.pod.W) (p' := d.price) d.agree
local notation "insert₀" => interpose (W := a.c.pod.W)
  (X := Safe.post (ProductDisks.Chart.X chart₀))
  (Y := Safe.post (ProductDisks.Chart.Y chart₀)) M.post

set_option maxHeartbeats 400000 in
include hM in
/-- On a paired preparation the calibrated source already has the
required initial value and both schedules supply warm tables. -/
theorem paired_transport_inputs (G : GHZ.System d.sample.c.pod.W)
    (y : R → Hall (chart₀).F.C ((chart₀).X ◇ (chart₀).Y))
    (hY : ∀ j, Displays (y j) (u j)) :
    ∃ (D : ∀ l, Fin ((plan).g l) → ThermalReg a.c.pod.W.thermalScale)
      (_cf : ∀ l j i, GHZ.Config (D l j i)) (π : ∀ l i, (joint) i ≃ ∀ j, D l j i),
      (∀ l j, (D l j).Warm) ∧
      ∀ l, send (Sum.elim
        (pairedStates (c := chart₀) (m := m) (m' := m') (Y := M.post ◇ (chart₀).Y.post)
          src₀ (fun j => cellO a.c.pod.W M.post ⊠ ((right₀) j).toCell))
        (fun j => (insert₀) (y j).toCell) l) =
        run (MatrixIso.perm (X := row (D l)) (Y := joint) fun i => (π l i).symm)
          (templates G (D l) fun j => ((plan).θ l j : ℝ) * t) := by
  exact transport_inputs (Paired.sampling v he inner) cal hb φ disk hm hm' src₀
    (fun _ => rfl) (transport_scalar_warm (Paired.sampling v he inner) cal hb φ disk
      (η' := v.η') rfl) M hM hf F q hc K hz d G y hY

end Paired

end
end SectionConjecture.LogBound.PriceChange
