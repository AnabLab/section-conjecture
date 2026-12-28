import SectionConjecture.LogBound.PriceChange.OrdinaryReading
import SectionConjecture.LogBound.PriceChange.ArrayGroup

/-!
# Pairs that read the issued programs

Trchoice 348–425 and trsync 100–131 (#3672, comment 8144291432). The sample's array at a
retained index is built once, before the replica label. Each of its pairs is the issued pair
of the original occurrence at that slot, read at the sample's embedding `σ'` and at the branch
`ℓ'` of its request and test. The branch takes the image under `σ'` of the issued algebraic
generator `ζ₀`. The moving wires keep every arithmetic field (`Moving.reread`). The scalar
program changes only its embedding.

* `Paired.ReadsIssued`: one pair reads the issued programs `p₀`, `s₀`.
* `MarkedArray.ReadsIssued`: every pair of an array reads the programs of its entry.
* `MarkedArray.ReadsIssued.pairAt`: the same, at the joint reading order of `pairAt`.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice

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

local instance issuedReadSky : InterpolationSystem := recovery.sky
attribute [local instance] WindowErrors.Arch.nonzero

open LeafLinks HodgeBounds LeafPlacement LeafTemplates
open BoundaryCosts.Physical
open OAI.AlgebraicGeometry.ZilberPink
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Schanuel.ThermalPrice PriceChange PriceBounds PeriodBounds.ExactCosts Arith
open Flags.PhaseTests ScalarSteps
open scoped Grid

local instance issuedReadRecentering : GlobalRecentering := GlobalRecentering.holds
attribute [local instance] mask_full Sampling.full Arena.Facts.holds

variable {e : ℝ} {w : Regime} {U : Ultrafilter ℕ} {τ : ℕ → ℕ} {k η J ε G : ℝ} {M : ℕ}
  {T : ∀ i, Thermal (VolumeComparison.tick (τ i))}
  {a : ThermalSamples.Sample k U τ T} [a.c.fuel.Policy]
  [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
  {B : Type} [Fintype B] {ι : B → Type} [∀ z, Finite (ι z)]
  {I : a.c.fuel.SynchronizedShift a.c.fuel.A}

/-- **The pair reads the issued programs** `p₀` and `s₀` at the branch `ℓ'` and the
embedding `σ'`. The branch has the issued ramification index, and its root is `σ' ζ₀`. The
moving family is `p₀` with every wire read at `ℓ'` and `σ'` (new depths and phases only). The
scalar program is `s₀` with the embedding `σ'`; its branch and its field embedding are kept. -/
def Paired.ReadsIssued (v : Paired a ι I w η J ε e G M) (p₀ : Moving ι k J ε) {η₀ : ℝ}
    (s₀ : Program k η₀ J ε) (ζ₀ : qbar) (ℓ' : PrescribedBranch ℂ) (σ' : qbar →+* ℂ) : Prop :=
  ℓ'.ζ = σ' ζ₀ ∧
  ∃ (hd : ℓ'.d = p₀.ℓ.d) (W : ∀ j, (p₀.r j).A → ℝ)
    (hW : ∀ j b, W j ((p₀.r j).axis b) = ℓ'.S b) (phase : ∀ j, (p₀.r j).A → Circle),
    v.moving = (p₀.reread ℓ' σ' hd W hW phase).moving ∧
    v.η' = η₀ ∧ HEq v.scalar ((p₀.reread ℓ' σ' hd W hW phase).scalar s₀)

variable {Z : Type} {A : Z → Type} [∀ z, Fintype (A z)] {κ : ∀ z, A z → Type}
  [∀ z b, Finite (κ z b)] {h d : ℕ} {Γ : Type} [Fintype Γ] {m : Request h d → Test → ℕ+}
  {α : ℝ} {E : Request h d → Test → ℝ} {N : Z → ℕ}
  {entry : ∀ ν j, Γ → Fin (m ν j) → Z}

/-- **Every pair of the array reads the issued programs of its entry.** The programs are
indexed by the rich tag `x : Z` of the original occurrence, so the tag determines the
ticket, the wires, the substitutions and the resets. There is one embedding `σ'` for the
whole array, and one branch `ℓ' ν j` for each request and test. -/
def MarkedArray.ReadsIssued (V : MarkedArray a κ w η J α E G N entry)
    (p₀ : ∀ x, Moving (κ x) k J α) (η₀ : Z → ℝ) (s₀ : ∀ x, Program k (η₀ x) J α)
    (ζ₀ : Z → qbar) (ℓ' : Request h d → Test → PrescribedBranch ℂ) (σ' : qbar →+* ℂ) : Prop :=
  ∀ ν j (g : Γ) (b : Fin (m ν j)),
    (V.paired ν j g b).ReadsIssued (p₀ (entry ν j g b)) (s₀ (entry ν j g b))
      (ζ₀ (entry ν j g b)) (ℓ' ν j) σ'

open Plant.Readings (count)

/-- The pair at the joint reading order reads the issued programs of its entry. -/
theorem MarkedArray.ReadsIssued.pairAt {V : MarkedArray a κ w η J α E G N entry}
    {p₀ : ∀ x, Moving (κ x) k J α} {η₀ : Z → ℝ} {s₀ : ∀ x, Program k (η₀ x) J α}
    {ζ₀ : Z → qbar} {ℓ' : Request h d → Test → PrescribedBranch ℂ} {σ' : qbar →+* ℂ}
    (hV : V.ReadsIssued p₀ η₀ s₀ ζ₀ ℓ' σ') (c : Request h d × Test) (j : Fin (count Γ m c)) :
    let x := entry c.1 c.2 (Plant.Readings.entry Γ m c j).1 (Plant.Readings.entry Γ m c j).2
    (V.pairAt c j).ReadsIssued (p₀ x) (s₀ x) (ζ₀ x) (ℓ' c.1 c.2) σ' :=
  hV _ _ _ _

end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice
