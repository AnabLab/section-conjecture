import SectionConjecture.LogBound.JointPlan.Centres.LiftPairing

/-!
# The original places of a pair of full fibres

In trmark 119–160 and trsync 112–131, 179–186 the embedding at
infinity and both lists are fixed before the receiver correspondences.
Keep the prescribed embedding on the ground field in each row.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.JointPlan.Centres

noncomputable section

open OAI.NumberTheory.Transcendence

variable {F S E k : Type} [Field F] [CharZero F] [CommRing S] [CommRing E] [Algebra S E]
  [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k]

/-- Lift the chosen places simultaneously, along the given copy of the ground field. -/
theorem exists_lift_places (ι : F →+* k) (σ : ℕ → F →+* ℂ) :
    ∃ v : ℕ → k →+* ℂ, ∀ i, (v i).comp ι = σ i := by
  let : Algebra F k := ι.toAlgebra
  have : IsScalarTower ℚ F k := .of_algebraMap_eq' (RingHom.ext_rat _ _)
  have := Algebra.IsAlgebraic.tower_top (K := ℚ) (A := k) F
  have ext (i : ℕ) : ∃ v : k →+* ℂ, v.comp ι = σ i := by
    let : Algebra F ℂ := (σ i).toAlgebra
    let v : k →ₐ[F] ℂ := IsAlgClosed.lift
    exact ⟨v.toRingHom, RingHom.ext fun a => v.commutes a⟩
  exact Classical.skolem.mp ext

variable [IsAlgClosed k] [Module.Free S E] [Module.Finite S E] [Algebra.Etale S E]

/-- Both points of the spread are retained with all their lifts, at the same
extension of the prescribed place. This choice imposes no rank test on the pairs. -/
theorem exists_pairing_at_places (b a : ℕ → S →+* k) (ι : F →+* k)
    (σ : ℕ → F →+* ℂ) :
    ∃ (P : LiftPairing (S := S) E k) (v : ℕ → k →+* ℂ),
      P.common = b ∧ P.arc = a ∧ ∀ i, (v i).comp ι = σ i := by
  obtain ⟨e⟩ := exists_lift_pairing (E := E) b a
  obtain ⟨v, hv⟩ := exists_lift_places ι σ
  exact ⟨⟨b, a, e⟩, v, rfl, rfl, hv⟩

end
end SectionConjecture.LogBound.JointPlan.Centres
