import SectionConjecture.LogBound.SeedEstimates.SeriesLocal

/-!
# One principal open for a general image step

For M3, fix the degrees and the graded basis over the fraction field
of the formal series ring. Make the finitely many leading terms and
the cleared determinant units at once. This also supplies one algebraic
series matrix for the next step.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.NodeFrame

open Matrix PowerSeries
open scoped PowerSeries

variable {m n : ℕ} {R S : Type} [CommRing R] [CommRing S]

namespace GradedChoice

variable {d : Fin m → ℤ} {q : GradedChoice m n}
    {B : Matrix (Fin n) (Fin m) R⟦X⟧}

/-- The rank identities and vanishing of the low terms specialize along
an arbitrary homomorphism. Only the chosen finite list has to become units. -/
theorem Orders.specialize (h : q.Orders d B) (φ : R →+* S)
    (hu : ∀ p, IsUnit (φ (q.leadAt B p)))
    (hf : IsUnit (φ (coeff q.b (B.submatrix id q.σ).det)))
    (hd : IsUnit (φ (q.scaledAt B).det)) :
    q.Tests d (B.map (PowerSeries.map φ)) := by
  have hl (p) : IsUnit (q.leadAt (B.map (PowerSeries.map φ)) p) := by
    rw [leadAt, map_minorAt, coeff_map]
    exact hu p
  refine ⟨h.degree, ?_, q.order_bounded B h.low h.lead, ?_, hl, ?_, ?_,
    q.basis_of_scaled _ hl ?_⟩
  · intro p k I J
    rw [submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
      h.rank p I J, map_zero]
  · intro p τ k hk
    rw [map_minorAt, coeff_map, h.low p τ k hk, map_zero]
  · intro k hk
    rw [submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det, coeff_map,
      h.fullLow k hk, map_zero]
  · rw [submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det, coeff_map]
    exact hf
  · rw [map_scaledAt, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact hd

end GradedChoice

/-- A single principal open supports all the order tests and the new basis. -/
theorem exists_graded_open [IsDomain R] (d : Fin m → ℤ)
    (f : Matrix (Fin n) (Fin m) R) (P : Matrix (Fin m) (Fin m) R⟦X⟧)
    (hf : (f.map (algebraMap R (FractionRing R))).rank = n)
    (hP : (P.map PowerSeries.constantCoeff).det ≠ 0) :
    ∃ (q : GradedChoice m n) (h : R), h ≠ 0 ∧
      q.Tests d ((f.map PowerSeries.C * P).map
        (PowerSeries.map (algebraMap R (Localization.Away h)))) := by
  classical
  let B := f.map C * P
  obtain ⟨q₀,h₀⟩ := GradedChoice.select (B := B) d (generic_rank f P hf hP)
  obtain ⟨q,hq,hdet⟩ := q₀.choose_vectors B h₀
  have ft := q.finite_leads B (q.order_bounded B hq.low hq.lead)
  let T := ft.toFinset
  let b := coeff q.b (B.submatrix id q.σ).det
  let h := (∏ x ∈ T, x) * b * (q.scaledAt B).det
  have hn : (∏ x ∈ T, x) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr ?_
    intro x hx
    obtain ⟨p,rfl⟩ := ft.mem_toFinset.mp hx
    exact hq.lead p
  refine ⟨q,h,mul_ne_zero (mul_ne_zero hn hq.fullLead) hdet,
    hq.specialize _ (fun p => IsLocalization.Away.isUnit_of_dvd h ?_)
      (IsLocalization.Away.isUnit_of_dvd h ?_) (IsLocalization.Away.isUnit_of_dvd h ?_)⟩
  · have ht : q.leadAt B p ∈ T := ft.mem_toFinset.mpr (Set.mem_range_self p)
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem id ht) _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  · exact dvd_mul_left _ _

end SectionConjecture.LogBound.SeedEstimates.NodeFrame
