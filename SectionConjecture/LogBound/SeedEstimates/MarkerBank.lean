import SectionConjecture.LogBound.SeedEstimates.AnchorProfile
import SectionConjecture.LogBound.SeedEstimates.IssuedPaths

/-!
# Marker and carry allowances at the issued wires

Trcal 114–189. The grid used by the moving gates has its weight-zero
marker at the origin. Bound it on every region, and absorb carries
before choosing any of the plans or the addresses of their wires.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.HodgeState

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds LimitStates Filter Schanuel HodgeBounds HodgeBounds.DiagramBounds
open Seating Transport Transport.PeriodCalibration Adapter
open scoped Grid Alphabet Topology

variable [OriginalSpaceLaws] [Arena.Facts]
    {α : Type} {k : α → ℝ} (a : ∀ i, ThermalData (k i))
    {U : Ultrafilter α} (grows : Tendsto k U atTop)

/-- The sequence made from the same prices as the individual gates. -/
def sequence : ThermalSequence α where
  chosen := .inl rfl
  U := U
  fuel i := (a i).c.fuel
  large i := (a i).c.large
  grows := grows
  policy i := (a i).policy
  matchedTemperature i := (a i).matchedTemperature
  flagTemplateLaws i := (a i).flagTemplateLaws

variable {a grows} {t : Therm} {N : ℕ} {W : Square (sequence a grows).B t}
    {B : Type} [Fintype B] (ι : B → Type) [∀ b, Finite (ι b)]

/-- One bound for all plans of the issued format. The rank is fixed
by the block coordinate type, independently of the width of the actual
region and even of the number of seats. -/
theorem marker_bank (grid : GridBounds (sequence a grows).K N W)
    {e : ℝ} (he : 0 < e) (J : ℝ) :
    ∀ᶠ i in U, ∀ {R : B → ℕ → Type} {n : ℕ} (p : Plan R n) (z : B × Fin n)
      (w : GridW (a i) t), w 0 = W.raw (0, 0) i →
        bank (band ι p z) w J ≤ e/5 * √(Real.log (k i)) := by
  have h (b : B) := Anchor.marker grid (ι b) (e / 10) (by positivity)
  have r (b : B) := grows.eventually
    (bank_at_top t J (Nat.card (AllReal (fun _ : Unit => ι b))) he)
  filter_upwards [eventually_all.mpr h, eventually_all.mpr r] with i hi hr R n p z w hw
  apply hr z.1 (band ι p z) w (le_refl _) J le_rfl
  unfold Protocol.markerError
  rw [hw]
  exact (hi z.1 (p.bin z).r).2

section Prices

variable {Z : Type} [Finite Z] {F : Z → Type} [∀ z, Fintype (F z)]
    (I : ∀ z, F z → Type)
    (n : Z → ℕ) (J : ℝ) (c : Z → WireCost)

local notation "H" => fun z => wireBound (I z) (n z) J

omit [OriginalSpaceLaws] [Arena.Facts] in
/-- One positive traversal tolerance for every entry of the issued
list, before the grid or any of the wire families are chosen. -/
theorem common_rate (t : Therm) :
    ∃ r > 0, ∀ z, t.width * (2 * H z + t.width) * (2 * √(H z) * r) ≤
      ((c z).e / 2) ^ 2 := by
  suffices h : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ z,
      t.width * (2 * H z + t.width) * (2 * √(H z) * r) ≤ ((c z).e / 2) ^ 2 from
    ((eventually_mem_nhdsWithin.and h).exists)
  refine eventually_all.mpr fun z => ?_
  have hp := (c z).positive
  have ht : ContinuousWithinAt
      (fun r : ℝ => t.width * (2 * H z + t.width) * (2 * √(H z) * r))
      (Set.Ioi 0) 0 := by fun_prop
  apply (ht.eventually (gt_mem_nhds ?_)).mono
  · exact fun r hr => le_of_lt hr
  simp only [mul_zero]
  positivity

variable [∀ z b, Finite (I z b)]

/-- The bank inequality used by the moving calibration holds for
all entries and all positions at once. Each family of wires can
be issued afterwards using the same list of costs. -/
theorem all_banks (grid : GridBounds (sequence a grows).K N W) :
    ∀ᶠ i in U, ∀ z, ∀ {R : F z → ℕ → Type} (p : Plan R (n z))
      (w : GridW (a i) t), w 0 = W.raw (0, 0) i → ∀ j,
        bank (band (I z) p j) w J ≤ (c z).e / 5 * √(Real.log (k i)) := by
  refine eventually_all.mpr fun z => ?_
  filter_upwards [marker_bank (I z) grid (c z).positive J] with i hi R p w hw j
  exact hi p j w hw

end Prices

end
end SectionConjecture.LogBound.SeedEstimates.HodgeState
