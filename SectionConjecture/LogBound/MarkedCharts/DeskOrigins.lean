import OAI.NumberTheory.Transcendence.Curves.SolMaps
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.MarkedSpreads
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.PeriodSystem

set_option autoImplicit false

namespace SectionConjecture.LogBound.MarkedCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems

/-- Mark every origin of the pullback, keeping its restriction to the field
of the desk. The indexing includes every sheet, even if two sheets have
the same image on the desk. -/
theorem desk_origins {S E : Type} [CommRing S] [CommRing E] [Algebra S E]
    (H : Hall) (o : Sol (algebraMap ℤ ℂ) S)
    (ψ : H.E →+* S) (φ : H.A →+* E)
    (constants : o.toRingHom.comp ψ = algebraMap H.E ℂ)
    (base : φ.comp (algebraMap H.E H.A) = (algebraMap S E).comp ψ)
    (r : H.A) (hr : ∀ z : Sol o.toRingHom E, z (φ r) ≠ 0) :
    ∃ y : Sol o.toRingHom E → H.Mark,
      (∀ z, H.eval (y z) = z.toRingHom.comp φ) ∧
      (∀ z, H.eval (y z) r ≠ 0) ∧
      ∀ z : Sol (algebraMap ℤ ℂ) E, z.restrict S = o →
        ∃ j, z.toRingHom.comp φ = H.eval (y j) := by
  have hp (z : Sol o.toRingHom E) (a : H.E) :
      (z.toRingHom.comp φ) (algebraMap H.E H.A a) = algebraMap H.E ℂ a := by
    have h1 := RingHom.congr_fun base a
    have h2 := RingHom.congr_fun constants a
    simp only [RingHom.comp_apply] at h1 h2 ⊢
    rw [h1, Sol.coe_toRingHom, Sol.commutes, ← h2]
  choose y hy using fun z : Sol o.toRingHom E => H.surjective ⟨z.toRingHom.comp φ, hp z⟩
  have he (z : Sol o.toRingHom E) : H.eval (y z) = z.toRingHom.comp φ := by
    rw [Hall.eval, hy z]
  refine ⟨y, he, fun z => ?_, fun z hz => ?_⟩
  · rw [he, RingHom.comp_apply]
    exact hr z
  · let j := Sol.restrictFiberEquiv E o ⟨z, hz⟩
    exact ⟨j, (he j).symm⟩

end SectionConjecture.LogBound.MarkedCharts
