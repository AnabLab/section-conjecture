import SectionConjecture.LogBound.BoundaryCosts.MovingPlant
import SectionConjecture.LogBound.CatalogueLevels.JointReading

/-!
# The linked array on the ordinary products

Use the moving seed at its exact lift and marking before any private
angles or sampling schedules are chosen. The H entry uses the arc
product and the four other entries use the common product.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound

open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Presentation Circuit CAT
open HodgeBounds HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Filter Construction BoundaryCosts JointPlan Realization PassiveWindows ProductDisks
open Schanuel.ThermalPrice
open OAI.AlgebraicGeometry.ZilberPink.Grid SurfaceEnergy.JetCost
open scoped OAI.AlgebraicGeometry.ZilberPink.Grid Alphabet

local instance : InterpolationSystem := recovery.sky
local instance : GlobalRecentering := GlobalRecentering.holds
local instance : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance : Arena.Facts := Arena.Facts.holds

open SeedEstimates.ArchSlice

namespace Plant.Linked

variable {k η J α ε H : ℝ} {w : Regime} {U : Ultrafilter ℕ} {τ : ℕ → ℕ}
  {T : ∀ i, Thermal (VolumeComparison.tick (τ i))}
  {a : ThermalSamples.Sample k U τ T} [a.c.fuel.Policy]
  [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
  {h d : ℕ} {Γ : Type} {m : Request h d → Test → ℕ+}
  {e : Request h d → Test → ℝ}
  {Z W : Type} [AddCommGroup Z] [AddCommGroup W]
  {A : Type} {B : A → Type} [∀ j, Fintype (B j)]
  {ι : ∀ j, B j → Type} [∀ j t, Finite (ι j t)] {M : A → ℕ}
  {entry : ∀ ν j, Γ → Fin (m ν j) → A}
  (common : Γ → a.c.fuel.A Z) (arc : Γ → a.c.fuel.A W)
  (v : MarkedArray a ι w η J α e H M entry)
  (ha : 0 < α)
  (inner : ∀ β ≤ w.βmax, ∀ z : ℂ, ‖z‖ ≤ Real.exp (-w.C * k) → z ∈ specDom (k ^ β))
  (links : ∀ ν j x (b : Fin (m ν j)),
    let s := (v.paired ν j x b).seed ha inner
    if j = .H then Link s (arc x) ε else Link s (common x) ε)

/-- Take the sampling certificate of the complex slice at the linked entry. -/
def ofMoving : Linked a w α ε m e common arc :=
  ⟨v.issue ha inner, fun ν j x b => ⟨links ν j x b, v.samples ha inner ν j x b⟩⟩

/-- Both the issued plant and the comparison endpoints are unchanged. -/
theorem ofMoving_eq :
    let p := ofMoving common arc v ha inner links
    p.1 = v.issue ha inner ∧ ∀ ν j x b, (p.2 ν j x b).1 = links ν j x b :=
  ⟨rfl, fun _ _ _ _ => rfl⟩

end Plant.Linked
end SectionConjecture.LogBound
