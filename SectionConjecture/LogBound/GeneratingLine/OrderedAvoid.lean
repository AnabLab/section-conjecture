import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.PuncturedLine

/-! Poles and invertible expressions on the ordered punctured line. -/

set_option autoImplicit false

noncomputable section
open Polynomial
open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems

namespace SectionConjecture.LogBound.SeedEstimates.GeneratingLine

variable {R T : Type} [CommRing R] [CommRing T] (p : R[X]) (ι : R →+* T)
  (C₀ : PuncturedLineData T) (u : Tˣ) (e : C₀.divisor = p.map ι * C u.val)

include e

private lemma ordered_eval {S : Type} [CommRing S] (s : T →+* S) (z : S) :
    (∀ a ∈ C₀.holes, IsUnit (z - s a)) ↔ IsUnit (p.eval₂ (s.comp ι) z) := by
  rw [← C₀.divisor_unit_iff, e, eval₂_mul, eval₂_map, eval₂_C, IsUnit.mul_iff,
    and_iff_left (u.isUnit.map s)]

/-- Avoiding the ordered punctures is exactly the nonvanishing of the
original polynomial after specialization. -/
lemma ordered_avoids (s : T →+* ℂ) (z : ℂ) :
    (∀ a ∈ C₀.holes, z ≠ s a) ↔ (p.map (s.comp ι)).eval z ≠ 0 := by
  rw [eval_map]
  simpa only [isUnit_iff_ne_zero, sub_ne_zero] using ordered_eval p ι C₀ u e s z

/-- A factor of any power of the defining polynomial is a unit on the
punctured line. -/
lemma ordered_unit {q : R[X]} (h : ∃ n : ℕ, q ∣ p ^ n) :
    IsUnit (q.eval₂ ((algebraMap T C₀.B).comp ι) C₀.w) := by
  have hp := (ordered_eval p ι C₀ u e (algebraMap T C₀.B) C₀.w).mp C₀.w_clear
  obtain ⟨n, hn⟩ := h
  have hd := _root_.map_dvd (eval₂RingHom ((algebraMap T C₀.B).comp ι) C₀.w) hn
  rw [_root_.map_pow] at hd
  exact isUnit_of_dvd_unit hd (hp.pow n)

end SectionConjecture.LogBound.SeedEstimates.GeneratingLine
