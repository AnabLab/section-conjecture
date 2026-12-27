import SectionConjecture.LogBound.SeedEstimates.GradedChoice

/-!
# Finitely many leading coefficients on all steps of an image flag

Only the set of active columns and its row selection enter a minor.
The chosen order is then determined by that series. This gives one
finite list of leading coefficients to invert over the base.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.NodeFrame.GradedChoice

open PowerSeries
open scoped PowerSeries

variable {m n : ℕ} {R : Type} [CommRing R] (q : GradedChoice m n)
    (B : Matrix (Fin n) (Fin m) R⟦X⟧)

/-- The leading coefficient selected at a step, before any base change. -/
def leadAt (p : ℤ) : R :=
  coeff (q.a p) (q.minorAt B p (q.ρ p))

theorem finite_minors :
    (Set.range fun p => q.minorAt B p (q.ρ p)).Finite := by
  classical
  let F (t : Fin n → Prop) [DecidablePred t] (τ : Subtype t → Fin n) :=
    ((B.submatrix id (fun l : Subtype t => q.σ l.val)).submatrix τ id).det
  let U (t : Fin n → Prop) := Set.range (F t)
  have h : (⋃ t, U t).Finite := Set.finite_iUnion fun _ => Set.finite_range _
  apply h.subset
  rintro _ ⟨p, rfl⟩
  refine Set.mem_iUnion.mpr ⟨fun j => p ≤ q.e j, q.ρ p, ?_⟩
  have hF (t : Fin n → Prop) (u v : DecidablePred t) (τ : Subtype t → Fin n) :
      @F t u τ = @F t v τ := by rw [Subsingleton.elim u v]
  exact hF (fun j => p ≤ q.e j) (Classical.decPred _)
    (fun j => inferInstanceAs (Decidable (p ≤ q.e j))) (q.ρ p)

theorem order_bounded (low : ∀ p τ, ∀ k < q.a p, coeff k (q.minorAt B p τ) = 0)
    (nz : ∀ p, q.leadAt B p ≠ 0) :
    ∃ A : ℕ, ∀ p, q.a p ≤ A := by
  obtain ⟨A,hA⟩ := ((q.finite_minors B).image fun x => (order x).toNat).bddAbove
  refine ⟨A, fun p => ?_⟩
  have h := hA (Set.mem_image_of_mem _ (Set.mem_range_self p))
  simpa only [order_eq_nat.mpr ⟨nz p, low p (q.ρ p)⟩, ENat.toNat_natCast] using h

theorem finite_leads (ha : ∃ A : ℕ, ∀ p, q.a p ≤ A) :
    (Set.range (q.leadAt B)).Finite := by
  obtain ⟨A,hA⟩ := ha
  refine (((Set.finite_Iic A).prod (q.finite_minors B)).image
    (fun z => coeff z.1 z.2)).subset ?_
  rintro _ ⟨p, rfl⟩
  exact ⟨⟨_,_⟩, ⟨hA p, Set.mem_range_self p⟩, rfl⟩

end SectionConjecture.LogBound.SeedEstimates.NodeFrame.GradedChoice
