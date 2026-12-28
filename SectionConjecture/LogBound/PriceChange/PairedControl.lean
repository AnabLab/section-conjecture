import SectionConjecture.LogBound.PriceChange.PairedTerms

/-!
# Control of the marked product terms

Trmean 53–88. The arithmetic estimate applies on the same two
active pages before the choice of the terminal transports.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange

noncomputable section

open Filter OAI.Analysis.Harmonic
open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit CAT Window
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost Construction JointPlan Flags
open VolumeComparison HodgeBounds.DiagramBounds
open ProductDisks BoundaryCosts HodgeBounds
open ArchProducts FinitePanels PassiveWindows Schanuel.Pairing
open scoped Alphabet Classical

local instance placedSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

open LeafLinks HodgeBounds LeafPlacement LeafTemplates

variable {P d : ℕ} [NeZero P] {w : Regime} {k : ℝ} {c : ProductDisks.Chart w k P d}
    {p : Factors c} {z : UnitAddTorus (Fin d)}
    {R : Type} {t C ζ : ℝ} {m m' : Menu} {r : R → List ℝ}
    (fit : Fits (Sum.elim (pairSites k m m') r) t)
    (F : SignalTerms.Tree R) (q : ℕ) (hc : 0 < C) (K : ℝ) (hz : 0 < ζ)
    (s : Slot (LeafPlacement.layout m) → LeafColumns.Source c.F c.X) (θ : Circle → Spin)
    (hp : p.x = LeafColumns.array (c := c) s θ z (tree (LeafPlacement.layout m)) p.t)
    {Q Y H : ThermalReg c.F.W.thermalScale} (b : Y ◇ H ⇝ (c.Y ◇ p.q.reg).post)
    (hd : p.t.reg.post = ampR (c.X.post ◇ Y) q ◇ Q)
    (h : Slot (LeafPlacement.layout m') → Y ⇝ Y) (a : Slot (LeafPlacement.layout m') → Cell c.F.W Y)
    (ha : p.a.toCell = run b (((tree (LeafPlacement.layout m')).value fun i => run (h i) (a i)) ⊠
      cellO c.F.W H))

local notation "X₁" => (c.X.post ◇ Y)
local notation "B₁" => pairDesign fit F q hc K hz
local notation "order₁" => pairLayout (W := c.F.W) (X := c.X.post) (Y := Y)
  (H := H) hd (trays (A := c.X) (R := c.Y) c.join p.t p.q) b
local notation "spare" => cellO c.F.W Q ⊠ cellO c.F.W H
local notation "g₁" => (pairedGates (c := c) s θ h z)
local notation "x₁" => (pairedStates (c := c) s a)

variable (y : R → Cell c.F.W (c.X.post ◇ Y))
    {p' : ∀ i, ThermalPrice.Thermal (c.F.W.t i)}
    (he : ∀ᶠ i in c.F.W.U, c.F.W.price i = p' i) (G : GHZ.System (modify c.F.W p'))
    (hw : (c.X.post ◇ Y).Warm)
    (D : ∀ l, Fin ((pairDesign fit F q hc K hz).g l) → ThermalReg c.F.W.thermalScale)
    (cf : ∀ l j i, GHZ.Config (D l j i)) (π : ∀ l i, (c.X.post ◇ Y) i ≃ ∀ j, D l j i)
    {S : ℝ} (hS : 0 < S)

local notation "A₁" => physicalCode (c := c) (B₁) g₁ he G hw D cf π t hS

/-- Both pointwise estimates on the terms of the two actual preparations.
The same ports, shears and copies can now be used to evaluate the letters
at the issued prices. -/
theorem paired_control (hD : ∀ l j, (D l j).Warm)
    (ht : (X₁).rate * t ^ 2 ≤ (S * C) ^ 2)
    (hpre : ∀ l, cell he (Sum.elim x₁ y l) =
      run (MatrixIso.perm (X := row (D l)) (Y := X₁) fun i => (π l i).symm)
        (templates G (D l) fun j => ((B₁).θ l j : ℝ) * t))
    (hv : ∀ i, ArchDecay.Within (physicalCopies (c := c) (B₁) g₁ D cf π i) (S * K))
    (T : Bool → X₁ ◇ ampR X₁ q ⇝ X₁ ◇ ampR X₁ q)
    (U : X₁ ◇ ampR X₁ q ⇝ X₁ ◇ ampR X₁ q)
    {β : ℝ} (hβ : ζ + C / √(2 ^ q) ≤ β) :
    controlled (B₁) S β (pairedTerms fit F q hc K hz s θ hp b hd h a ha y (A₁) T U) :=
  controlled_physical (p := p) (B₁) g₁ x₁ y (order₁) (spare)
    (paired_array fit F q hc K hz s θ hp b hd h a ha)
    he G hw D cf π t hS hD fit.1.le ht hpre hv T U hβ

end
end SectionConjecture.LogBound.PriceChange
