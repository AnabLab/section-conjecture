import SectionConjecture.LogBound.TraceCharts.MovingPrism
import SectionConjecture.LogBound.PriceChange.ArithmeticMoving
import SectionConjecture.LogBound.LeafGates.Reading

/-!
# The sampled ray in every wire of a moving chart

Trmean 217–250. Each wire sees the restriction of the same ordinary
displacement and the same rotation. Distinct wires may share positions.
Read the two matrices of each shot before collecting the page.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound

noncomputable section

open Filter Topology OAI.NumberTheory.Transcendence PeriodBounds
open VolumeComparison Puiseux Groups HodgeBounds FourierGates
open Schanuel.Window MovingGates FullRows LeafGates TraceCharts
open scoped Classical

namespace TraceCharts

variable {I Y X : Type} [Fintype I] [Fintype Y] [Fintype X] [DecidableEq X]
    (ψ : I ↪ Y) (d : Axes I) (D : Axes Y)

/-- The two active axes of a wire, in the order used by the chart. -/
def beltAxes (a : Bool ↪ I) : Axes I where
  cusp := a false
  sigma := a true
  ne := a.injective.ne (by decide)

/-- The phase and the restriction commute with the ordinary displacement. -/
theorem ray_wire (hs : ψ d.sigma = D.sigma) (hc : ψ d.cusp = D.cusp)
    (w : Y → ℂ) (z : ℂ) {N : ℕ} (l : Fin N) :
    ordinaryRay D (FourierPump.read D.sigma D.cusp 1 w l (0 : Fin 1)) z ∘ ψ =
      ordinaryRay d (FourierPump.read D.sigma D.cusp 1 w l (0 : Fin 1) ∘ ψ) z := by
  funext j
  have h : ψ j ∈ D.free ↔ j ∈ d.free := by
    rw [D.mem_free, d.mem_free, ← hs, ← hc, Ne, Ne, Ne, Ne,
      ψ.injective.eq_iff, ψ.injective.eq_iff]
  simp only [Function.comp_apply, ordinaryRay, h]

/-- Read a renamed wire and its inverse at the displaced point. -/
theorem ray_wire_reads (hs : ψ d.sigma = D.sigma) (hc : ψ d.cusp = D.cusp)
    (τ : qbar →+* ℂ) (w : Y → ℂ) (z : ℂ) {N : ℕ} (l : Fin N)
    (g : Air I qbar X) (M : (Matrix X X ℂ)ˣ)
    (hg : let y := ordinaryRay d (FourierPump.read D.sigma D.cusp 1 w l (0 : Fin 1) ∘ ψ) z
          ∃ h : AbsoluteGate τ y g, M = evalUnit τ y g h) :
    Reads ⟨τ, ordinaryRay D (FourierPump.read D.sigma D.cusp 1 w l (0 : Fin 1)) z⟩
      (renameGate ψ g) M.val M.inv := by
  rw [← ray_wire ψ d D hs hc w z l] at hg
  obtain ⟨h, rfl⟩ := hg
  have ha := h.rename ψ
  refine ⟨ha.1, ha.2, ?_, ?_⟩
  · change evalM τ _ (renameGate ψ g).val = _
    rw [renameGate_val, evalM_rename]
    rfl
  · change evalM τ _ ((renameGate ψ g)⁻¹).val = _
    rw [renameGate_inv_val, evalM_rename]
    rfl

end TraceCharts

namespace SeedEstimates.ArchSlice.Moving

open OAI.AlgebraicGeometry.ZilberPink Schanuel Presentation Circuit
open HodgeBounds.DiagramBounds Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Construction BoundaryCosts Schanuel.ThermalPrice LeafPlacement
open scoped Grid Alphabet

local instance rayShotSky : InterpolationSystem := recovery.sky

variable {B : Type} [Fintype B] {ι : B → Type} [∀ j, Finite (ι j)]
  {k J ε : ℝ} {Y : Type} [Fintype Y] (v : Moving ι k J ε)
  (η : ℝ) (q : v.Chart Y) (n i : ℕ)

local notation "K₀" => counter k (melodies k η) n
local notation "d₀" => beltAxes q.axis

/-- A single germ suffices for the actual readings of every tag and rotation. -/
theorem chartTags_ray (τ : qbar →+* ℂ) (w : Y → ℂ) {N : ℕ}
    (M : ℂ → Fin N → Tags K₀ i (v.p.inputsOf ι) ℂ)
    (hr : ∀ (j : B × Fin v.N) (l : Fin N), ∀ᶠ z : ℂ in 𝓝 0,
      let y := ordinaryRay (beltAxes (v.r j).axis)
        (FourierPump.read (q.axis true) (q.axis false) 1 w l (0 : Fin 1) ∘ q.wire j) z
      let g := (v.r j).full (TensorBand.span n) i (TensorBand.tone k η n i)
      ∃ h : AbsoluteGate τ y g, M z l j = evalUnit τ y g h) :
    ∀ᶠ z : ℂ in 𝓝 0, ∀ (l : Fin N) (j : B × Fin v.N),
      Reads ⟨τ, ordinaryRay (d₀)
        (FourierPump.read (q.axis true) (q.axis false) 1 w l (0 : Fin 1)) z⟩
        (v.chartTags η q.wire n i j) (M z l j).val (M z l j).inv := by
  refine Filter.eventually_all.mpr fun l => Filter.eventually_all.mpr fun j => ?_
  filter_upwards [hr j l] with z hz
  exact ray_wire_reads (q.wire j) (beltAxes (v.r j).axis) (d₀)
    (q.active j true) (q.active j false) τ w z l _ _ hz

end SeedEstimates.ArchSlice.Moving
end
end SectionConjecture.LogBound
