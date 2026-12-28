import SectionConjecture.LogBound.PriceChange.MovingBudget
import SectionConjecture.LogBound.PriceChange.GroupBudget

/-!
# Moving wires on one prescribed chart

Trsync 33–49 and trchoice 6–23. Each wire retains an embedding of its
own coordinates. Distinct wires may read the same ordinary slot, as for
the common perturbation. The pole allowance is unchanged because the
only poles are on the shared cusp.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice

noncomputable section

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Filter
open Presentation CAT Circuit VolumeComparison HodgeBounds Puiseux
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Construction BoundaryCosts Schanuel.ThermalPrice
open FullRows LeafPlacement LeafGates MovingGates PriceChange.GroupBudget
open scoped Grid Alphabet Classical

local instance movingChartSky : InterpolationSystem := recovery.sky

variable {F : Type} [Field F] [NumberField F]
    {B : Type} [Fintype B] {ι : B → Type} [∀ j, Finite (ι j)]
    {k J ε : ℝ} {Y : Type}

namespace Moving

/-- Shared sampling and cusp axes, and the fixed ordinary readings
of the wires. Only the coordinates of a single wire must be distinct. -/
structure Chart (v : Moving ι k J ε) (Y : Type) where
  wire : ∀ j, (v.r j).A ↪ Y
  axis : Bool ↪ Y
  e : Y → ℕ+
  S : Y → ℝ
  phase : Y → Circle
  active : ∀ j b, wire j ((v.r j).axis b) = axis b
  orders : ∀ j, e ∘ wire j = (v.r j).e
  depths : ∀ j, S ∘ wire j = (v.r j).W
  passive : ∀ j x, x ∉ Set.range (v.r j).axis → phase (wire j x) = (v.r j).phase x

namespace Chart

variable {v : Moving ι k J ε} (q : v.Chart Y)

/-- Only the angles read by this family matter. Other slots of the
same physical bank may carry additional independent phases. -/
theorem read_wire (θ : Spin) (y : Y → Circle)
    (ha : ∀ b, y (q.axis b) = θ b)
    (hp : ∀ j x, x ∉ Set.range (v.r j).axis → y (q.wire j x) = q.phase (q.wire j x))
    (j : B × Fin v.N) :
    Puiseux.tint q.e q.S y ∘ q.wire j = (v.r j).palette θ := by
  funext x
  have he : q.e (q.wire j x) = (v.r j).e x := congrFun (q.orders j) x
  have hs : q.S (q.wire j x) = (v.r j).W x := congrFun (q.depths j) x
  by_cases h : x ∈ Set.range (v.r j).axis
  · obtain ⟨b, rfl⟩ := h
    rw [q.active] at he hs
    rw [(v.r j).active]
    simp only [Function.comp_apply, Puiseux.tint, rad, he, hs, q.active, ha,
      (v.r j).scale, (v.r j).orders]
  · have hx (b : Bool) : x ≠ (v.r j).axis b := fun h' => h ⟨b, h'.symm⟩
    simp only [Function.comp_apply, Wire.palette, Puiseux.tint, rad, he, hs,
      hp j x h, q.passive j x h, Function.update_of_ne (hx false), Function.update_of_ne (hx true)]

/-- Supply the two active arguments and retain the ordinary chart. -/
def port (θ : Spin) : Port Y qbar .arch :=
  Port.tinted v.σ q.e q.S (Function.update
    (Function.update q.phase (q.axis true) (θ true)) (q.axis false) (θ false))

theorem port_σ (θ : Spin) : (q.port θ).σ = v.σ := rfl

theorem port_wire (θ : Spin) (j : B × Fin v.N) :
    (q.port θ).z ∘ q.wire j = (v.r j).palette θ := by
  have h : q.axis true ≠ q.axis false := q.axis.injective.ne (by decide)
  refine q.read_wire θ _ ?_ ?_ j
  · intro b
    cases b <;> simp [h]
  · intro t x hx
    have h' (b : Bool) : q.wire t x ≠ q.axis b :=
      fun e => hx ⟨b, (q.wire t).injective ((q.active t b).trans e.symm)⟩
    simp [h']

variable (s : ∀ j, GrowthBudget F (v.r j).e) (d : Pile)

def renamed (j : B × Fin v.N) : GrowthBudget F q.e :=
  (s j).rename (q.wire j) q.e

/-- Charge each leaf by the maximum individual allowance times the
number of factors. Variables may be shared between different factors. -/
def budget : GrowthBudget F q.e :=
  (Finset.univ.sup (q.renamed s)).dilate (factors d)

theorem budget_axis (h : ∀ j y, y ≠ (v.r j).axis false → (s j).m y = 0) :
    ∀ y, y ≠ q.axis false → (q.budget s d).m y = 0 := by
  intro y hy
  have h₀ := sup_one_axis (q.renamed s) (q.axis false)
    (fun j => rename_one_axis (s j) (q.wire j) q.e (q.active j false) (h j)) Finset.univ y hy
  rw [budget, GrowthBudget.dilate_m, h₀, mul_zero]

end Chart
end Moving

end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice
