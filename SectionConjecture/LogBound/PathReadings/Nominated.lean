import SectionConjecture.LogBound.PathReadings.Maps

/-!
# The marked point on a higher band

Proposition 12.1 and Lemma 20.2. Both the point and the cycle
coordinates are specified before any receiver is drawn.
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

/-- The projected arithmetic point over the algebraic closure. -/
def proj : V.B k →+ P.A.Point k :=
  (arithmetic P).toAddMonoidHom.comp (V.π k)

/-- A condition on a chosen long marking of the moving system.
It records the actual algebraic point and the action on all
integral columns, relative to the original closed sample. -/
structure Nominated (q : P.A.Point L)
    (β : Records (2 * P.a) D.n → P.A.Point L)
    (T : V.B k) (M m j : ℕ) {Y : V.B k}
    (a : Mark (2 * P.a) (2 ^ (j + m)) (T + Y)) : Prop where
  root : (2 ^ j : ℕ) • proj P V a.root =
    P.A.map (source P e) q + proj P V (PathLifts.split M (2 ^ m) T)
  cycles : ∀ v : Fin (2 * P.a) → ℤ,
    (2 ^ j : ℕ) • proj P V (a.basis.map (reduce (2 ^ (j + m)) v)) =
      P.A.map (source P e) (β (D.T • reduce D.n v))

/-- Reindex the prescribed short basis on the dyadic level
of the packet and transfer it to the base-changed target. -/
theorem short_cycles (hn : D.N = 2 ^ m) (B : Marking.Basis (2 * P.a) D.n (P.A.Point k)) :
    ∃ C : Marking.Basis (2 * P.a) (2 ^ m) ((target P).Point k),
      ∀ v : Fin (2 * P.a) → ℤ, arithmetic P (C.map (reduce (2 ^ m) v)) =
        B.map (D.T • reduce D.n v) := by
  rw [← hn]
  refine ⟨(D.shortBasis B).transport (arithmetic P).symm, fun v => ?_⟩
  exact ((arithmetic P).apply_symm_apply _).trans (D.shortBasis_apply B v)

end
end SectionConjecture.LogBound.PathReadings
