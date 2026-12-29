import SectionConjecture.LogBound.LeafLinks.Dyadic
import SectionConjecture.LogBound.PriceChange.TerminalIssue

/-!
# Dyadic registers of a replica before the sampling step

Trcal 194–258 and trwindow 209–221. The registers depend on the original
page and the common Taylor order. Their dimensions are powers of two at
every length, including lengths before the raw start.
-/
set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange

noncomputable section
open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Presentation Circuit
open HodgeBounds HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Construction BoundaryCosts BoundaryCosts.Physical Schanuel.ThermalPrice
open SurfaceEnergy.JetCost ProductDisks PriceBounds VolumeComparison ScalarSteps
open PadicSchanuel FourierFrames Polylogarithm TorusActions TorusCovariance
open scoped Grid Alphabet

local instance replicaSky : InterpolationSystem := recovery.sky

private theorem binary_product {X Y : Reg ℕ} (hx : X.Dyadic) (hy : Y.Dyadic) :
    (X.prod Y).Dyadic := by
  intro i
  obtain ⟨a, ha⟩ := hx i
  obtain ⟨b, hb⟩ := hy i
  refine ⟨a + b, ?_⟩
  change Fintype.card (X i × Y i) = _
  rw [Fintype.card_prod, ha, hb, pow_add]

private theorem binary_page (k η : ℝ) (n : ℕ) (X : Type) [PeriodBounds.Alphabet X] (p : Pile) :
    ((counter k (melodies k η) n).table X p).Dyadic := by
  let K := counter k (melodies k η) n
  have hw : (K.row X).Dyadic := powered_row K X
  apply binary_product hw
  change (K.modes p).Dyadic
  induction p with
  | one => exact Stave.holds.choir.powered_modes k η n Nat.succ
  | join _ _ ih ij => exact binary_product ih ij

variable {k : ℝ} {L : ℕ} (orders : SharedOrders k L) (r : ℕ)

private theorem binary_modes (extra : ℕ) : (issuedModes orders r extra).Dyadic := by
  have h : (issuedModes orders r 0).Dyadic := by
    intro i
    change ∃ n : ℕ, Fintype.card (Fin (Calendar.width orders r i)) = 2 ^ n
    rw [Fintype.card_fin, Calendar.width]
    split
    · exact ⟨_, rfl⟩
    · exact ⟨0, (pow_zero _).symm⟩
  induction extra with
  | zero => exact h
  | succ _ ih => exact binary_product h ih

/-- The issued pages can use the same digit layout on every window. -/
theorem binary_replica (extra : ℕ) (η η' : ℝ) (n : ℕ)
    (X Y : Type) [PeriodBounds.Alphabet X] [PeriodBounds.Alphabet Y] (p q : Pile) :
    (((counter k (melodies k η) n).table X p).prod
      ((issuedModes orders r extra).prod ((counter k (melodies k η') n).table Y q))).Dyadic :=
  binary_product (binary_page k η n X p)
    (binary_product (binary_modes orders r extra) (binary_page k η' n Y q))

end
end SectionConjecture.LogBound.PriceChange
