import SectionConjecture.LogBound.CostedLists.DisplacedTable
import SectionConjecture.LogBound.CostedLists.PacketPitch
import SectionConjecture.LogBound.MovingGates.MovingRates

/-!
# The packet charges on a common menu

Use the actual dyadic time index, one joint scalar pool and the finite
moving family. The clock pays the same scalar ink at logarithmic height.
Its extra term is the inverse at the origin. The two local offsets in H
have separate entries and the remaining components retain their degrees.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.CostedLists.PacketTable

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds Arith MovingGates HodgeBounds MarkedSystems
open PadicSchanuel.Polylogarithm Real
open VolumeComparison Puiseux HodgeBounds PuiseuxBounds MarkedSystems

variable (p : Nat.Primes) (c : ℕ) (L : ℝ) (hL : 0 ≤ L)

/-- A fixed coefficient for the time substitution, at the same truncation
as `Radial.wire_budget`. -/
theorem arc_square (k : ℕ) :
    Emb.Budget (Radial.slope p c hL (k ^ 2)).val
      ((Radial.archRate p c L + 4) * (1 + Real.log k) ^ 2) := by
  apply (Radial.slope_budget p c hL _).mono
  have ha : 0 ≤ Radial.archRate p c L := by unfold Radial.archRate; positivity
  have hl := Real.log_natCast_nonneg k
  have h₁ : 1 ≤ (1 + Real.log k) ^ 2 := one_le_pow₀ (le_add_of_nonneg_right hl)
  rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat, add_mul]
  exact add_le_add (le_mul_of_one_le_right ha h₁) (by nlinarith only [hl])

variable {J Λ Z : Type} [Fintype J] [Fintype Λ] [Fintype Z]
    (s : J → Shape) (r : J → ℕ) (W : J → Type) [∀ j, Fintype (W j)]
    (C : Z → ℝ) (C₀ δ time : ℝ) (h₀ : 0 < C₀) (hδ : 0 < δ) (ht : 0 < time)
    (r₀ : ℕ) (bands : ℝ) (pool : ℕ) (inv geo₀ : ℝ)
    (lead : Bool → ℝ) (ld : Bool → ℕ) (other : Λ → ℝ) (od : Λ → ℕ)

/-- The clock term (at `none`) is present even when the moving family
is empty. The scalar charge is the one already summed over all seeds. -/
def rows : PacketTable Unit J (Option Λ) where
  cusp := C₀
  delta := δ
  deep := min δ time
  hcusp := h₀
  hdelta := hδ
  hdeep := lt_min hδ ht
  time := r₀
  bands := bands
  pools _ := pool
  coordinates j := (s j).Q
  finiteCoordinates j := (s j).finQ
  regular j := 70 * (Fintype.card (s j).Q + 1 : ℝ)
  regDegree _ := 0
  lead := lead
  leadDegree := ld
  cost l := l.elim (inv + pool + (Radial.archRate p c L + 4) + geo₀ + 4) other
  power l := l.elim 2 od

local notation "base" => rows p c L s C₀ δ time h₀ hδ ht r₀ bands pool inv geo₀ lead ld other od

/-- The full table has one entry for the sum over moving lifts,
one for each displaced schedule and a distinct clock entry. -/
def wireMenu : PacketTable Unit J (Option (J ⊕ Option Λ)) :=
  displaced base s r W C (fun _ => 2)

local notation "tab" => wireMenu p c L s r W C C₀ δ time h₀ hδ ht r₀ bands pool inv geo₀ lead ld other od

/-- The lengths and fee coefficients in this table use the pure coordinates
before any terminal ramp is added. -/
theorem wire_regular (j : J) (k : ℝ) :
    let n := (Fintype.card (s j).Q : ℝ)
    (tab).rates.Covers k (n * (70 * (n + 1))) :=
  scheduled_regular base s r (fun j => Fintype.card (W j) * ((∑ z, C z) + 1))
    (fun _ => Finset.univ.sup (fun _ : Z => 2)) C (fun _ => 2) j

end SectionConjecture.LogBound.CostedLists.PacketTable
