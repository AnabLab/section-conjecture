import SectionConjecture.LogBound.PriceChange.TransportModes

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
open LeafLinks HodgeBounds LeafPlacement LeafTemplates
open BoundaryCosts.Physical
open OAI.AlgebraicGeometry.ZilberPink
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Schanuel.ThermalPrice PriceBounds PeriodBounds.ExactCosts Arith
open Flags.PhaseTests ScalarSteps
open scoped Grid

theorem arithmetic_transport {k : ℝ} {L : ℕ} (o : SharedOrders k L) (r extra : ℕ) :
    ∃ T : Reg ℕ, T.Dyadic ∧ ∀ c : GateScale k, (transportModes c o r extra).toReg = T := by
  have : ∀ i, NeZero (Calendar.width o r i) := fun _ => ⟨(Calendar.positive o).ne'⟩
  let M : Reg ℕ := Reg.mkOf fun i => Fin (Calendar.width o r i)
  have hM : M.Dyadic := by
    intro i
    change ∃ n : ℕ, Fintype.card (Fin (Calendar.width o r i)) = 2 ^ n
    rw [Fintype.card_fin, Calendar.width]
    split
    · exact ⟨_, rfl⟩
    · exact ⟨0, (pow_zero _).symm⟩
  induction extra with
  | zero => exact ⟨M, hM, fun c => rfl⟩
  | succ n ih =>
    obtain ⟨T, hT, hc⟩ := ih
    refine ⟨M.prod T, fun i => ?_, fun c => ?_⟩
    · obtain ⟨a, ha⟩ := hM i
      obtain ⟨b, hb⟩ := hT i
      exact ⟨a + b, by rw [pow_add, ← ha, ← hb]; exact Fintype.card_prod _ _⟩
    · rw [← hc c]
      rfl

end
end SectionConjecture.LogBound.PriceChange
