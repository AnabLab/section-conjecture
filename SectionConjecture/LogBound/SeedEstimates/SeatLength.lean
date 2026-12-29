import SectionConjecture.LogBound.SeedEstimates.CentralSeats

/-!
# Precision forced by a uniform seating guarantee

A nonempty family can use the entire specified region at a seed. Apply
readiness to that choice to recover a bound on the region length from the
reserved seat count, before committing to the actual page.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.SamplePages

open OAI.NumberTheory.Transcendence PeriodBounds Schanuel
open OAI.AlgebraicGeometry.ZilberPink Grid
open HodgeBounds HodgeBounds.DiagramBounds Arena DigitWindows Circuit Seating MarkedWires

/-- The length of any admissible region is covered by the reservation. -/
theorem Seats.length_le {L : ℝ} {J : Type} [Finite J] [Nonempty J]
    {W : J → Type} [∀ j, Finite (W j)] {N : ℕ} (h : Seats L W N)
    {k : ℝ} (hk : 1 ≤ k) (r : Region) (hr : (r.len : ℝ) ≤ L * Real.log k) :
    (r.len : ℝ) ≤ (N : ℝ) * Real.log k := by
  let _ : Fintype J := Fintype.ofFinite J
  obtain ⟨p, hp⟩ := h k hk (K := fun _ => r) (fun _ => hr) (B := J) (I := W)
    (R := fun _ _ => Unit) (fun _ => ⟨()⟩) (fun j => Block.seed j () (AddEquiv.refl _))
  obtain ⟨j⟩ := ‹Nonempty J›
  exact (hp (DigitWindows.Pattern.quotient
    (GoodChart.allQ (X := ∀ j, panel (W j) r)))).1.fits.fits j

end SectionConjecture.LogBound.SeedEstimates.SamplePages
