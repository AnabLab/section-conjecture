import SectionConjecture.LogBound.PriceChange.ScalarBudget

/-!
# Private scalar entries before choosing a thermal sample

Trchoice §23.1 and trwindow 209–221. For a fixed Tate program
the two mesh coefficient covers suffice to store the scalar
entries at the arithmetic cutback. A later calibration can
increase the pole allowance while keeping the same entries.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds Schanuel Presentation Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates Puiseux
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Construction BoundaryCosts BoundaryCosts.Physical Schanuel.ThermalPrice
open FullRows LeafPlacement LeafGates
open scoped Grid Alphabet Classical

local instance arithmeticScalarSky : InterpolationSystem := recovery.sky

variable {k η J ε : ℝ} {F : Type} [Field F] [NumberField F]

namespace Program

variable (v : Program k η J ε) (φ : F →+* qbar) (n i : ℕ)

local notation "K₀" => counter k (melodies k η) n
local notation "D₀" => TensorBand.tone k η n i

/-- The arithmetic scalar input to a paired unit at the indicated slot. -/
def chartUnits {m : Menu} (hm : v.prep.meal.menu = m) (l : Slot (layout m)) :
    Air Bool v.K ((K₀).table (v.Y × v.prep.W) v.prep.pile i) :=
  collect K₀ i (P := v.p.inputsOf v.ι) (fun j => v.gates n j i)
    (atSlot v.prep.meal (LeafTemplates.same v.prep.meal hm) l)

/-- Keep the pole multiplier explicit so the arithmetic and calibrated
allowances can be compared on this same program. -/
def scalarBudget (M : ℕ) : GrowthBudget F (CompositeHeights.mesh v.P.e) :=
  (CuspBudget.wire φ v.P v.o v.d M D₀).dilate (factors v.prep.pile)

theorem scalarBudget_mono : Monotone (v.scalarBudget φ n i) := by
  intro M M' h
  apply GrowthBudget.dilate_mono _ le_rfl
  exact ⟨MovingGates.pin_mono _ _ (Nat.add_le_add_right (Nat.mul_le_mul_right _ h) _),
    le_rfl, le_rfl⟩

variable (r : ∀ z, CuspPath.Family v.P v.o v.d (band v.ι v.p z))
    (hr : v.mesh = tateMesh r) (own : ↑v.o.2.1 ⊆ Set.range v.φ)
    (cover : ↑v.o.2.1 ⊆ Set.range φ)

include hr own cover in
/-- Store the private scalar at its cutback in every slot of the meal.
The program field descends each gate and the common field pays for it. -/
theorem scalar_stored {m : Menu} (hm : v.prep.meal.menu = m) :
    ∀ l, Stored φ (v.scalarBudget φ n i (v.P.cutback v.d))
      (upU v.φ (v.chartUnits n i hm l)) := by
  let g := fun j => upU v.φ (v.gates n j i)
  let s := CuspBudget.wire φ v.P v.o v.d (v.P.cutback v.d) D₀
  have hs (j) : Stored φ s (g j) := by
    refine CuspBudget.stored φ cover le_rfl ((v.mesh j).strike _ own k η n i) ?_
    have hu : v.gates n j i ∈ Set.range (renameGate cuspSlot) := by
      rw [gates, hr]
      exact tate_slot r own k η n j i
    obtain ⟨u, hu⟩ := hu
    exact ⟨upU v.φ u, (renameGate_upU cuspSlot v.φ u).trans (congrArg (upU v.φ) hu)⟩
  intro l
  rw [chartUnits, upU_collect]
  let x := atSlot v.prep.meal (LeafTemplates.same v.prep.meal hm) l
  exact (collect_stored (fun _ => s) K₀ i g x hs).up (collectBudget_le _ x (fun _ => le_rfl))

end Program

namespace ArchSlice.Paired

variable [OriginalSpaceLaws] {e H : ℝ} {w : Regime}
    {U : Ultrafilter ℕ} {τ : ℕ → ℕ} {T : ∀ i, Thermal (VolumeComparison.tick (τ i))}
    {a : ThermalSamples.Sample k U τ T} [a.c.fuel.Policy]
    [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
    {I : a.c.fuel.SynchronizedShift a.c.fuel.A} {M : ℕ}
    {B : Type} [Fintype B] {ι : B → Type} [∀ j, Finite (ι j)]
    (v : ArchSlice.Paired a ι I w η J ε e H M) (φ : F →+* qbar) (n i : ℕ)

/-- The physical allowance uses the multiplier chosen by the calibration. -/
theorem scalarBudget_eq :
    v.scalarBudget φ n i = v.scalar.scalarBudget φ n i v.fixed.M := rfl

/-- The arithmetic allowance suffices before learning the calibration. -/
theorem cutback_le_scalarBudget :
    v.scalar.scalarBudget φ n i (v.scalar.P.cutback v.scalar.d) ≤ v.scalarBudget φ n i :=
  v.scalar.scalarBudget_mono φ n i v.fixed.field.rate

/-- The entire scalar input of the paired units on the physical chart. -/
theorem chartUnits_scalar {m : Menu} (hm : v.scalar.prep.meal.menu = m) :
    (fun l => collect (counter k (melodies k v.η') n) i
      (fun j => v.scalar.gates n j i)
      (atSlot v.scalar.prep.meal (LeafTemplates.same v.scalar.prep.meal hm) l)) =
        v.scalar.chartUnits n i hm := rfl

end ArchSlice.Paired

end
end SectionConjecture.LogBound.SeedEstimates
