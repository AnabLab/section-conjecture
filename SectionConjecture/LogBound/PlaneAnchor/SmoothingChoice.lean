import SectionConjecture.LogBound.PlaneAnchor.FactorTest
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# One smoothing direction for all face tests
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor
open MvPolynomial

/-- The polynomials are already translated by the central form. Choose
one constant direction before adjoining the free coefficients. Its values
on all lowest nonzero forms can be made units by one principal shrink. -/
theorem smoothing_choice (E : Type) [Field E] [Infinite E]
    {A I T : Type} [CommRing A] [IsDomain A] [Algebra E A] [Finite T]
    (P : T → MvPolynomial I A) (hP : ∀ t, P t ≠ 0) :
    ∃ (b : I → E) (v : T → ℕ) (s : A), s ≠ 0 ∧
      (∀ t, ∀ m ∈ (P t).support, v t ≤ m.degree) ∧
      ∀ t, eval (fun i => algebraMap E A (b i)) (homogeneousComponent (v t) (P t)) ∣ s := by
  classical
  have : Fintype T := Fintype.ofFinite T
  choose m hm hmle using fun t =>
    Finset.exists_min_image (P t).support Finsupp.degree (support_nonempty.mpr (hP t))
  have hne : ∀ t, homogeneousComponent (m t).degree (P t) ≠ 0 := by
    intro t h
    have := congrArg (fun p : MvPolynomial I A => p.coeff (m t)) h
    exact mem_support_iff.mp (hm t) (by simpa [coeff_homogeneousComponent] using this)
  have hQ : ∏ t, homogeneousComponent (m t).degree (P t) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun t _ => hne t
  have hinf : (Set.range (algebraMap E A)).Infinite :=
    Set.infinite_range_of_injective (algebraMap E A).injective
  obtain ⟨x, hx, hQx⟩ : ∃ x ∈ Set.pi Set.univ fun _ : I => Set.range (algebraMap E A),
      eval x (∏ t, homogeneousComponent (m t).degree (P t)) ≠ 0 := by
    by_contra! h
    exact hQ (funext_set _ (fun _ => hinf) fun x hx => by rw [h x hx, map_zero])
  choose b hb using fun i => hx i (Set.mem_univ i)
  refine ⟨b, fun t => (m t).degree, _, hQx, hmle, fun t => ?_⟩
  rw [show (fun i => algebraMap E A (b i)) = x from funext hb, map_prod]
  exact Finset.dvd_prod_of_mem _ (Finset.mem_univ t)

end SectionConjecture.LogBound.PlaneAnchor
