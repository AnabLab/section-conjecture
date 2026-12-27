import SectionConjecture.LogBound.LeafColumns.Realized
import SectionConjecture.LogBound.LeafTemplates.Menu

/-!
# The stationary arithmetic scalar on the joint array

Trwindow 135–161 and 209–221. Use the scalar meal on the sampled
private angle, with all tray slots at the origin. Its image in the
stock is the scalar of the very same physical chart. On the finite
register its value is the scalar slot tree at the collected gates.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange

noncomputable section

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Filter
open Presentation CAT Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Construction BoundaryCosts Schanuel.ThermalPrice
open SeedEstimates PriceBounds FinitePanels BoundaryCosts.Physical
open SurfaceEnergy.JetCost JointPlan Flags ProductDisks LeafPlacement LeafTemplates
open scoped Alphabet

local instance scalarSky : InterpolationSystem := recovery.sky

section Gates

variable [Digit] [OperatorBounds] {ι : Type} {P : SeedTable} {X : Type}
    [PeriodBounds.Alphabet X] {q : Pile} {L : Type} [Field L] {K : ArithmeticPlans ι}
    {F : Pod ι} {ℓ : PrescribedBranch L} {σ : L →+* ℂ}
    {g : K.GateEvaluation P (Fleet Bool L)}
    (hr : LeafGates.Rates K F ℓ σ g) (θ : Spin)

/-- Use the constant private phase on the whole cloud. -/
def scalarGate (x : SeedLeaf P X q) :
    ((K.table X q).safe F.C.mood).post ⇝ ((K.table X q).safe F.C.mood).post :=
  ((LeafColumns.tracks hr x).gate (fun _ => θ)).toDoor

/-- Both matrices of the scalar gate are read from the collected unit
on one common event for all private angles. -/
theorem scalarGate_reads (x : SeedLeaf P X q) :
    ∀ᶠ i in F.b.U, ∀ u : Spin,
      LeafGates.Reads (ℓ.port σ u) (LeafGates.collect K i (fun j => g j i) x)
        ((scalarGate hr u x).mat i) ((scalarGate hr u x).back i) :=
  LeafGates.collect_reads hr x

/-- Read each original input at its own gate before evaluating the chords. -/
theorem meal_cell (a : SeedTree P X q) {m : Menu} (h : a.menu = m) :
    (K.dine F.C (LeafGates.play K F ℓ σ g θ) a).toCell =
      (tree (layout m)).value fun j =>
        run (scalarGate hr θ (atSlot a (same a h) j))
          (before K F.C (atSlot a (same a h) j)).toCell := by
  refine (install a K (LeafGates.play K F ℓ σ g θ) (same a h)
    Zone.toCell Zone.isometry_toCell).symm.trans ?_
  apply congrArg (tree (layout m)).value
  funext j
  rw [scalarGate, ← Zone.toCell_run, LeafColumns.Tracks.run_gate]
  rfl

/-- Padding the meal leaves all scalar tray slots at the origin. -/
theorem meal_cell_padded (a : SeedTree P X q) {m : Menu} (h : a.menu = m)
    (Z : Safe F.C.mood) :
    (K.dine F.C (LeafGates.play K F ℓ σ g θ) a ⊠ hallO F.C Z).toCell =
      ((tree (layout m)).value fun j =>
        run (scalarGate hr θ (atSlot a (same a h) j))
          (before K F.C (atSlot a (same a h) j)).toCell) ⊠ cellO F.W Z.post := by
  rw [Zone.toCell_pack, Zone.toCell_hallO, meal_cell hr θ a h]

end Gates

open scoped Grid
attribute [local instance] mask_full Sampling.full

variable [OriginalSpaceLaws] {k η J ε e : ℝ} {w : Regime}
    {U : Ultrafilter ℕ} {τ : ℕ → ℕ} {T : ∀ i, Thermal (VolumeComparison.tick (τ i))}
    {a : ThermalSamples.Sample k U τ T} [a.c.fuel.Policy]
    [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
    {I : a.c.fuel.SynchronizedShift a.c.fuel.A}

/-- The rating needed to build the scalar gates follows from the
calibration of that program alone. -/
theorem scalar_rates [Arena.Facts] (v : SeedEstimates.Program k η J ε)
    {song : Spin → BlockStates v.ι v.R a.c.fuel.A}
    (h : v.Calibration (retained a) I song) (n : ℕ) :
    LeafGates.Rates ((fest I (melodies k η)).K n) a.c.pod v.ℓ v.place (v.gates n) := by
  intro j
  exact ⟨_, (v.mesh.signalAt (retained a) h.field j).rates n⟩

variable {M : ℕ → Reg ℕ} {s : Seeds I M w ε}
    (p : SamplingData (a := a) s e) (v : WindowCalendar w k e)
    {r n : ℕ} {b : (fest I M).Cast} (hb : b.n = r + 3) (φ : Phases n)
    (z : UnitAddTorus (Fin n))

local notation "mark" => SamplingData.sample p v r b hb φ
local notation "Kₛ" => RecoveryOrders.K (fest I s.M') b.n
local notation "θₛ" => angles φ.u' φ.j' (z, φ.θ)

/-- The arithmetic operand at this phase, padded on any scalar tray. -/
def scalarPoint (q : (mark).v.v.Tray) : Hall (mark).v.F.C ((mark).v.Y ◇ q.reg) :=
  (Kₛ).dine a.c.pod.C (act s.ℓ' s.σ' s.g' I θₛ b.n) s.d'.meal ⊠ hallO a.c.pod.C q.reg

/-- This choice incurs no scalar approximation error in the stock. -/
theorem scalar_place (q : (mark).v.v.Tray) :
    (mark).v.v.place q (scalarPoint p v hb φ z q) = (mark).v.scalar z := by
  rw [(mark).scalar z, Aface_eq]
  exact Whole.place_pack_o a.c.pod.C (mark).v.r.l q _

variable (D : s.Disk b) (f : Factors ((p.sample v r b hb φ).chart D))
    (ha : f.a = scalarPoint p v hb φ z f.q)

include ha in
theorem scalar_cost :
    dist (((mark).chart D).v.place f.q f.a) (((mark).chart D).scalar z) = 0 := by
  rw [ha]
  exact dist_eq_zero.mpr (scalar_place p v hb φ z f.q)

include ha in
/-- The scalar premise of `pair_columns` for the actual joint array. -/
theorem scalar_columns (hr : LeafGates.Rates Kₛ a.c.pod s.ℓ' s.σ' (s.g' b.n))
    {m : Menu} (h : s.d'.meal.menu = m) :
    f.a.toCell = ((tree (layout m)).value fun j =>
      run (scalarGate hr θₛ (atSlot s.d'.meal (same s.d'.meal h) j))
        (before Kₛ a.c.pod.C (atSlot s.d'.meal (same s.d'.meal h) j)).toCell) ⊠
      cellO a.c.pod.W f.q.reg.post := by
  rw [ha]
  exact meal_cell_padded hr θₛ s.d'.meal h f.q.reg

end
end SectionConjecture.LogBound.PriceChange
