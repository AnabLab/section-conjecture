import SectionConjecture.LogBound.PriceChange.PhysicalTerms
import SectionConjecture.LogBound.PriceChange.Estimate

/-!
# Both terms of one physical instruction

Trmean 53–88. The copied gates here are the ones used for the
arithmetic row, with the same permutations and fixed clipping base.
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

local instance codeSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

variable {P d : ℕ} [NeZero P] {w : Regime} {k : ℝ} {c : ProductDisks.Chart w k P d}
    {p : Factors c} (B : OperandLetters.Design) {X Z : ThermalReg c.F.W.thermalScale}
    (g : B.I → beltP P c.w.m ◇ X ⇝ beltP P c.w.m ◇ X)
    (x : B.I → Cell c.F.W X) (y : B.J → Cell c.F.W X)

local notation "X₀" => (X ◇ ampR X B.q)

variable (j : (X ◇ ampR X B.q) ◇ Z ⇝ ((c.X ◇ c.Y) ◇ (c.join.tray p.t p.q).reg).post)
    (b : Cell c.F.W Z)
    (hf : transfer (width c) p.program.x.toCell = augment j b (array (c := c) B g x))
    {p' : ∀ i, ThermalPrice.Thermal (c.F.W.t i)}
    (he : ∀ᶠ i in c.F.W.U, c.F.W.price i = p' i) (G : GHZ.System (modify c.F.W p'))
    (hw : X.Warm) (D : ∀ l, Fin (B.g l) → ThermalReg c.F.W.thermalScale)
    (cf : ∀ l j i, GHZ.Config (D l j i)) (π : ∀ l i, X i ≃ ∀ j, D l j i)
    (τ : ℝ) {R : ℝ} (hR : 0 < R)

/-- The actual copied letters, using the conjugates of the moving
gates and the identity on every reference leaf. -/
def physicalCopies : B.α → beltP P c.w.m ◇ X₀ ⇝ beltP P c.w.m ◇ X₀ :=
  B.copies idG (templatesGate (gates (c := c) B g) (fun l => shearGate (π l) (cf l)) B.q)

/-- Compile both terms on the original board at the chosen temperature. -/
def physicalCode :
    ScanReading.Compiled c.F.W (beltP P c.w.m ◇ X₀)
      (B.pair.term R false) (B.pair.term R true) :=
  GatedTrees.archCode (G := pullProduct he (both G hw 0 τ B.q)) B.pair hR
    (physicalCopies (c := c) B g D cf π) (B.copies_o idG _)

/-- The clipping estimate and the placement estimate on the two
physical terms. The two terminal transports are still arbitrary. -/
theorem controlled_physical (hD : ∀ l j, (D l j).Warm) (hτ : 0 ≤ τ)
    (ht : X.rate * τ ^ 2 ≤ (R * B.C) ^ 2)
    (hpre : ∀ l, cell he (Sum.elim x y l) =
      run (MatrixIso.perm (X := row (D l)) (Y := X) fun i => (π l i).symm)
        (templates G (D l) fun j => (B.θ l j : ℝ) * τ))
    (hv : ∀ i, ArchDecay.Within (physicalCopies (c := c) B g D cf π i) (R * B.K))
    (T : Bool → X₀ ⇝ X₀) (r : X₀ ⇝ X₀)
    {β : ℝ} (hβ : B.ζ + B.C / √(2 ^ B.q) ≤ β) :
    controlled B R β (physicalTerms (p := p) B g x y j b hf
      (physicalCode (c := c) B g he G hw D cf π τ hR) T r) := by
  refine controlled_of_model (p := p) B g x y j b hf _ T r fun e => ?_
  exact (arch_error he G hw B D hD cf π hτ hR ht (gates (c := c) B g)
    hv (Sum.elim x y) hpre e).trans (estimate_le B hR ht hβ)

end
end SectionConjecture.LogBound.PriceChange
