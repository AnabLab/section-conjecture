import SectionConjecture.LogBound.PriceChange.BeltObservation

/-!
# The observed reading of an issued ordinary occurrence

Trchoice 348–425 and trmean 190–253. The ordinary entries are fixed at
issue. At a successful label each moving family is read at the current
branch and embedding. Only the archimedean depths and phases of the wires
and of the chart change. The route, markings, substitution, inks, orders,
shears and wire coordinates are the issued ones. Hence the observed and
the issued occurrence have the same units and the same price
(`HRead.SameUnits`), which is the input of `ResetEntry.banks_atObservation`.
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
open scoped Alphabet Classical OAI.Analysis.Harmonic

local instance ordinaryReadingSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

namespace SeedEstimates.ArchSlice

open OAI.AlgebraicGeometry.ZilberPink
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open ShearCalibration AnnularComparison
open Schanuel.ThermalPrice PriceChange PriceBounds
open scoped Grid

attribute [local instance] mask_full Sampling.full

open OperandSheets CostedLists PriceRows MarkedCatalogue

namespace Wire

variable {L : TensorBand} {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}

/-- Read an issued wire at another branch and embedding (trchoice 348–425).
The branch keeps the ramification index, so the orders of both axes are
unchanged. The depths and the phases are replaced; every arithmetic field
of the wire is the issued one. -/
def reread (p : Wire L ℓ σ) (ℓ' : PrescribedBranch ℂ) (σ' : qbar →+* ℂ)
    (hd : ℓ'.d = ℓ.d) (W : p.A → ℝ) (hW : ∀ b, W (p.axis b) = ℓ'.S b)
    (phase : p.A → Circle) : Wire L ℓ' σ' where
  S := p.S
  U := p.U
  M := p.M
  r := p.r
  fit := p.fit
  laws := p.laws
  γ := p.γ
  A := p.A
  s := p.s
  w := p.w
  v := p.v
  e := p.e
  lit := p.lit
  fits := p.fits
  js := p.js
  axis := p.axis
  sample := p.sample
  cusp := p.cusp
  orders b := by
    rw [p.orders b]
    cases b
    · simp only [PrescribedBranch.e, hd]
    · rfl
  W := W
  scale := hW
  phase := phase
  C := p.C
  ρ := p.ρ
  shear := p.shear

end Wire

namespace Moving

variable {B : Type} [Fintype B] {ι : B → Type} [∀ z, Finite (ι z)] {k J α : ℝ}

/-- Read every wire of an issued moving family at the branch `ℓ'` and the
embedding `σ'`, with new depths and phases (trchoice 348–425). -/
def reread (v : Moving ι k J α) (ℓ' : PrescribedBranch ℂ) (σ' : qbar →+* ℂ)
    (hd : ℓ'.d = v.ℓ.d) (W : ∀ j, (v.r j).A → ℝ)
    (hW : ∀ j b, W j ((v.r j).axis b) = ℓ'.S b) (phase : ∀ j, (v.r j).A → Circle) :
    HRead v :=
  ⟨ℓ', σ', fun j => (v.r j).reread ℓ' σ' hd (W j) (hW j) (phase j)⟩

variable {v : Moving ι k J α} {ℓ' : PrescribedBranch ℂ} {σ' : qbar →+* ℂ}
    {hd : ℓ'.d = v.ℓ.d} {W : ∀ j, (v.r j).A → ℝ}
    {hW : ∀ j b, W j ((v.r j).axis b) = ℓ'.S b} {phase : ∀ j, (v.r j).A → Circle}
    {Y : Type}

/-- The issued chart at the new depths and phases. The wire coordinates,
both axes and the orders are the issued ones. -/
def Chart.reread (q : v.Chart Y) (S : Y → ℝ) (ψ : Y → Circle)
    (hS : ∀ j, S ∘ q.wire j = W j)
    (hψ : ∀ j x, x ∉ Set.range (v.r j).axis → ψ (q.wire j x) = phase j x) :
    (v.reread ℓ' σ' hd W hW phase).moving.Chart Y where
  wire := q.wire
  axis := q.axis
  e := q.e
  S := S
  phase := ψ
  active := q.active
  orders := q.orders
  depths := hS
  passive := hψ

variable {L : Type} [Field L] [NumberField L] {m : Menu} (hm : v.prep.meal.menu = m)
    (η : ℝ) (n i : ℕ) (φ : L →+* qbar) (e : Y → ℕ+)

/-- **The observed ordinary occurrence has the issued units.** Reading the
issued family at another branch and embedding, on the issued chart with new
depths and phases, keeps the axes, orders, routes, input fields, price and
every moving unit (trmean 190–253). -/
theorem reread_same_units (q : v.Chart Y) (S : Y → ℝ) (ψ : Y → Circle)
    (hS : ∀ j, S ∘ q.wire j = W j)
    (hψ : ∀ j x, x ∉ Set.range (v.r j).axis → ψ (q.wire j x) = phase j x) :
    HRead.SameUnits hm η n i φ e
      ⟨v.reread ℓ' σ' hd W hW phase, q.reread S ψ hS hψ⟩ ⟨⟨v.ℓ, v.σ, v.r⟩, q⟩ :=
  ⟨rfl, rfl, rfl, fun _ => Iff.rfl, rfl, fun _ => rfl⟩

end Moving

end SeedEstimates.ArchSlice
end
end SectionConjecture.LogBound
