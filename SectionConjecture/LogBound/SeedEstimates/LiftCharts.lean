import SectionConjecture.LogBound.SeedEstimates.InputCharts

/-!
# The same stage lift for the ordered inputs and arrows

Trmark 95–111. Include the chart tests of every occurrence before
choosing the lift. Additional finite tests can be included in the
same choice. No assumption on a displaced analytic point is needed.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Bare.Charts

open OAI.AlgebraicGeometry.ZilberPink Availability
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Nonstandard Grid Transport

variable {R P ι : Type} [CommRing R] [Tangent.Current] [Finite ι]
    {D : Bare R P ι} {d : Plan D.φ D.root.n D.root.shot D.root.flag}
    (c : D.Charts d)

/-- This specializes the reference lift to the actual ordered chart
list. It uses the same map for the full arrow calculation. -/
theorem lift (available : D.Lifts) (T : Set R) (ht : T.Finite) :
    ∀ᵂ M, ∀ [BandRules M] [AutWorld M] {S : Transport.Scale}, Nonempty S.Pick →
      ∀ (mark : S.Pick → ★P) (x : ι → S.K),
      (∀ p j, S.twist p (x j) = ☆(D.φ ⬡(mark p) (D.π (MvPolynomial.X j)))) →
      ∃ ψ : R →+* S.K, (∀ j, ψ (D.π (MvPolynomial.X j)) = x j) ∧
        (Stage.mk ψ mark).entries d ∧
        (∀ p, ∀ a ∈ T, S.twist p (ψ a) = ☆(D.φ ⬡(mark p) a)) ∧
        ∀ i p, ∀ a ∈ (c.atInput i).tests, S.twist p (ψ a) = ☆(D.φ ⬡(mark p) a) := by
  refine (available (T ∪ c.tests) (ht.union c.finite)).mono ?_
  intro M h _ _ _ S hn mark x hx
  obtain ⟨ψ, hv, hr, he⟩ := h hn mark x hx
  exact ⟨ψ, hv, he d c.exhibits, fun p a ha => hr p a (Or.inl ha),
    fun i p a ha => hr p a (Or.inr (Set.mem_iUnion.mpr ⟨i, ha⟩))⟩

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Bare.Charts
