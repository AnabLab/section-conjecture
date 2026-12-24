import SectionConjecture.LogBound.PathReadings.Nominated

/-!
# The long lift before specialization at the receivers

Sections 12 and 20. Use the closed sample in the given
algebraic closure, before asking for a particular offset.
-/

namespace SectionConjecture.LogBound.PathReadings

noncomputable section

open SAV AV CategoryTheory AlgebraicGeometry Limits
open OAI.NumberTheory.Transcendence PeriodBounds.ExactCosts
open Projection Projection.Geometry Counterexample.Coordinates
open scoped MonObj
attribute [local instance] completedAlgebra pullbackGrpObj

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} (P : Projector G p)

attribute [local instance] base
open MarkedCentres
variable {L : Type} [Field L] [CharZero L] [Algebra.IsAlgebraic ℚ L] [Algebra P.F L]
  {φ : L →ₐ[P.F] ℂ_[p]} (e : Extension k φ.toRingHom)

open Marking PathCoordinates PathLifts Vertical
variable {m j M : ℕ} {D : Marking.Tower} (V : Family (target P) P.a)

variable [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k]

/-- A short alternative and its specialized cycle marking
determine data for a longer lift. Use the same point in the
graph of the logarithm for the target of the division. -/
theorem choose (j : ℕ) (hn : D.N = 2 ^ m) (q : P.A.Point L)
    (β : Records (2 * P.a) D.n → P.A.Point L)
    (B : Marking.Basis (2 * P.a) D.n (P.A.Point k))
    (hB : ∀ x, P.A.map (source P e) (β x) = B.map x)
    (T Y : V.B k) (hm : Odd M) (ht : M • T = 0)
    (hq : P.A.map (source P e) (D.N • q) = proj P V Y) :
    ∃ a : Mark (2 * P.a) (2 ^ (j + m)) (T + Y),
      Nominated P e V (D := D) q β T M m j a := by
  obtain ⟨C, hc⟩ := short_cycles P hn B
  let R := (arithmetic P).symm (P.A.map (source P e) q)
  have hr : (2 ^ m : ℕ) • R = V.π k Y := by
    apply (arithmetic P).injective
    rw [map_nsmul, show arithmetic P R = _ from (arithmetic P).apply_symm_apply _,
      ← hn, ← map_nsmul, hq]
    rfl
  obtain ⟨a, ha⟩ := translated V (target_dim P) j T Y hm ht R hr C
  refine ⟨a, ⟨?_, fun v => ?_⟩⟩
  · change (2 ^ j : ℕ) • arithmetic P (V.π k a.root) = _
    rw [← map_nsmul, ha.root, map_add, show arithmetic P R = _ from
      (arithmetic P).apply_symm_apply _]
    rfl
  · change (2 ^ j : ℕ) • arithmetic P (V.π k _) = _
    rw [← map_nsmul, ha.cycles, hc, hB]

end
end SectionConjecture.LogBound.PathReadings
