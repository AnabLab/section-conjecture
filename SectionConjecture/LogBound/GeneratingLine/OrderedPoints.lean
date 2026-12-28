import SectionConjecture.LogBound.GeneratingLine.DescendOrdered
import SectionConjecture.LogBound.MarkedCharts.OrderedHall

/-!
# Points of the descended moving chart

Every complex point of the descended chart reads the original ordered
divisor and the same horizontal inputs of the line. This holds throughout
the chart and at the specified lift on its zero section.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.GeneratingLine.LiftedBase

open MarkedCharts Polynomial
open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems

variable {k E R T : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [CommRing E] [CommRing R] [CommRing T] {g : ℕ}
    {f : MvPolynomial (Fin g) k →+* E}
    {p : E[X] →+* R} {q : R →+* E} {z : E →+* ℂ}
    {j : R →+* T} {y : T →+* ℂ} {J ι : Type}
    (L : LiftedBase f p q z j y)
    (σ : k →+* ℂ) (hz : ∀ x : k, z (f (MvPolynomial.C x)) = σ x)
    {N : PuncturedLineData T} {w : J → E}
    (M : LineModel (L.base.comp f) L.param L.zero (N.map L.incl) 0 (L.base ∘ w))

omit [CharZero k] [IsAlgClosed k] in
include hz in
theorem point_coeff (x : k) : L.point (L.base.comp f (MvPolynomial.C x)) = σ x := by
  rw [RingHom.comp_apply, ← RingHom.comp_apply, L.lies, hz]

local notation "H" => M.D.orderedHall σ L.point (L.point_coeff σ hz)

theorem anchor (a : M.D.R) (b : T) (ha : M.D.incl a = L.incl b) :
    (H).a a = y b := by
  change L.point (M.D.toSpread a) = _
  rw [M.D.toSpread_eq, RingHom.comp_apply, ha]
  exact RingHom.congr_fun L.lifted b

/-- Specialize the original formula at every point of the descended chart.
The ordering and the values of the horizontal input functions agree
simultaneously, and the embedding on the ground field is unchanged. -/
theorem read_point (b : ι → R) (u : ι → M.D.R)
    (hu : ∀ i, M.D.incl (u i) = L.incl (j (b i))) (s : (H).Pt) :
    ∃ t : T →+* ℂ, (∀ x : k, t (j (p (C (f (MvPolynomial.C x))))) = σ x) ∧
      (∀ i, s (u i) = t (j (b i))) ∧
      ∀ a : ℂ, (∀ h ∈ M.line.holes, a ≠ s h) ↔ ∀ h ∈ N.holes, a ≠ t h := by
  classical
  obtain ⟨r, hr, hc⟩ := M.D.extend_ordered_point σ s.toRingHom
    (M.D.orderedHall_fieldMap σ L.point (L.point_coeff σ hz) s)
  have eq (d : M.D.R) : s d = r (M.D.incl d) := (RingHom.congr_fun hr d).symm
  refine ⟨r.comp L.incl, fun x => ?_, fun i => ?_, fun a => ?_⟩
  · have h := RingHom.congr_fun L.moved (C (f (MvPolynomial.C x)))
    simp only [RingHom.comp_apply, coe_mapRingHom, map_C] at h
    rw [RingHom.comp_apply, h]
    exact hc x
  · rw [eq, hu]
    rfl
  · have holes : M.D.incl '' (M.line.holes : Set M.D.R) = L.incl '' (N.holes : Set T) := by
      rw [M.holes_eq, N.map_holes, Finset.coe_image]
    have h := congrArg (fun S : Set L.S => ∀ h ∈ S, a ≠ r h) holes
    simpa only [Set.forall_mem_image, Finset.mem_coe, RingHom.comp_apply, eq, eq_iff_iff] using h

end SectionConjecture.LogBound.SeedEstimates.GeneratingLine.LiftedBase
