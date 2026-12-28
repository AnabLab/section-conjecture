import SectionConjecture.LogBound.PriceChange.BeltShot
import SectionConjecture.LogBound.LeafGates.CollectHolo
import SectionConjecture.LogBound.LeafGates.CollectOp
import SectionConjecture.LogBound.LeafGates.CollectReads

/-!
# The moving part of one arithmetic page on the joint graph

Trmean 217–250 and trmark 468–482. Use the same collected array of
shots at each sample for the ray and for the bounds on the graph.
The bound depends on the number of factors of a page. The Fourier
change does not add a factor for the number of samples.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.Moving

noncomputable section

open Filter Topology OAI.NumberTheory.Transcendence PeriodBounds
open VolumeComparison Puiseux Groups HodgeBounds FourierGates
open Schanuel.Window MovingGates FullRows LeafGates TraceCharts InternalSheets
open OAI.AlgebraicGeometry.ZilberPink Schanuel Presentation Circuit
open HodgeBounds.DiagramBounds Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Construction BoundaryCosts Schanuel.ThermalPrice LeafPlacement
open scoped Classical Grid Alphabet

local instance beltPageSky : InterpolationSystem := recovery.sky

variable {B : Type} [Fintype B] {ι : B → Type} [∀ j, Finite (ι j)]
  {k J ε : ℝ} {Y : Type} [Fintype Y] (v : Moving ι k J ε)
  (η : ℝ) (q : v.Chart Y) (n i : ℕ)
  {m : Menu} (hm : v.prep.meal.menu = m) (l : Slot (layout m))
  {N : ℕ}

local notation "K₀" => counter k (melodies k η) n
local notation "d₀" => beltAxes q.axis
local notation "entry₀" => atSlot v.prep.meal (LeafTemplates.same v.prep.meal hm) l

/-- Rotate the moving plate, keeping its register order and all slots. -/
def beltValue (M : Fin N → Tags K₀ i (v.p.inputsOf ι) ℂ) :=
  prismUnit fun j (_ : Fin 1) => collect K₀ i (M j) (entry₀)

/-- The same samples vary holomorphically over each lifted chart. -/
theorem beltValue_holo {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (U : Set E)
    (M : E → Fin N → Tags K₀ i (v.p.inputsOf ι) ℂ)
    (hM : ∀ j a, Holo U fun z => (M z j a).val) :
    Holo U fun z => (v.beltValue η n i hm l (M z)).val :=
  holo_prism (M := fun z j (_ : Fin 1) => (collect K₀ i (M z j) (entry₀)).val)
    fun j _ => holo_collect K₀ i (fun z => M z j) (entry₀) (hM j)

/-- The same bound on every sheet in both operator directions. -/
theorem beltValue_op (M : Fin N → Tags K₀ i (v.p.inputsOf ι) ℂ)
    {C : ℝ} (hC : 1 ≤ C) (hM : ∀ j a, Op (M j a).val C ∧ Op (M j a)⁻¹.val C) :
    let G := v.beltValue η n i hm l M
    Op G.val (C ^ factors v.prep.pile) ∧ Op G⁻¹.val (C ^ factors v.prep.pile) := by
  have hn : 0 ≤ C := zero_le_one.trans hC
  refine ⟨op_prism (pow_nonneg hn _) fun j _ =>
    op_collect K₀ i (M j) (entry₀) hC fun a => (hM j a).1, ?_⟩
  apply op_prism (pow_nonneg hn _)
  intro j b
  change Op (collect K₀ i (M j) (entry₀))⁻¹.val _
  rw [← collect_inv]
  exact op_collect K₀ i _ (entry₀) hC fun a => (hM j a).2

/-- Assemble the moving germ on the actual alphabet and the same
full-frequency page that enters the unprepared point. -/
theorem beltValue_ray [NeZero N] (τ : qbar →+* ℂ) (w : Y → ℂ)
    (M : ℂ → Fin N → Tags K₀ i (v.p.inputsOf ι) ℂ)
    (hr : ∀ (j : B × Fin v.N) (a : Fin N), ∀ᶠ z : ℂ in 𝓝 0,
      let y := ordinaryRay (beltAxes (v.r j).axis)
        (FourierPump.read (q.axis true) (q.axis false) 1 w a (0 : Fin 1) ∘ q.wire j) z
      let g := (v.r j).full (TensorBand.span n) i (TensorBand.tone k η n i)
      ∃ h : AbsoluteGate τ y g, M z a j = evalUnit τ y g h)
    (ω : ℂ) (a b : Fin 1) :
    ∀ᶠ z : ℂ in 𝓝 0,
      let u := upU (RingHom.id qbar) (FourierPump.pumpU (q.axis true) (q.axis false) 1 N 1
        IsPrimitiveRoot.one (v.chartUnits η q n i hm l))
      let y := ordinaryRay (d₀) (FourierPump.read (q.axis true) (q.axis false) ω w a b) z
      ∃ h : AbsoluteGate τ y u,
        v.beltValue η n i hm l (M z) = evalUnit τ y u h := by
  refine moving_prism_ray (q.axis true) (q.axis false) τ (RingHom.id qbar) w (d₀)
    (v.chartUnits η q n i hm l) (q.axis.injective.ne (by decide))
    (fun z j => collect K₀ i (M z j) (entry₀)) ?_ ω a b
  intro j
  filter_upwards [v.chartTags_ray η q n i τ w M hr] with z hz
  have h := collect_reads_at _ _ _ _ _ (entry₀) (hz j)
  exact ⟨⟨h.abs, h.abs_inv⟩, Units.ext h.mat.symm⟩

end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Moving
