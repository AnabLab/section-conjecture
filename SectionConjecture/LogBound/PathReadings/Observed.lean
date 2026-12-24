import SectionConjecture.LogBound.PathReadings.Project
import SectionConjecture.LogBound.PathReadings.Choose

/-!
# The same nominated marking at all places

Proposition 12.1, Lemma 20.2 and Addendum `prop:L202`.
Retain the map on every cycle as well as the division point.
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

variable [CharZero k] [IsAlgClosed k]
  {K : Type} [Field K] [Algebra P.F K]
  {q : P.A.Point L} {β : Records (2 * P.a) D.n → P.A.Point L} {T Y : V.B k}
  {a : Mark (2 * P.a) (2 ^ (j + m)) (T + Y)}

/-- The two short identities on a fixed specialization of
the long marking. The summand z is the contribution of the
odd torsion translate. -/
structure Reading {A : Type} [AddCommGroup A] {h n : ℕ} {y : A}
    (j m : ℕ) (a : Mark h (2 ^ (j + m)) y)
    (B : Marking.Basis h n A) (x z : A) : Prop where
  root : (2 ^ j : ℕ) • a.root = x + z
  cycles : ∀ v : Fin h → ℤ, (2 ^ j : ℕ) • a.basis.map (reduce (2 ^ (j + m)) v) =
    B.map (reduce n v)

/-- Specialize the same nominated path at any embedding over
the indicated marked sample. The cycles are tested against
the full markings before restricting to the short level. -/
theorem read (h : Nominated P e V (D := D) q β T M m j a)
    (i : k →ₐ[P.F] K) (ψ : L →ₐ[P.F] K) (hi : i.comp (source P e) = ψ)
    (B : Marking.Basis (2 * P.a) D.n (P.A.Point K))
    (hb : ∀ v, P.A.map ψ (β v) = B.map v) :
    Reading j m (place P V i (by positivity) a) (D.shortBasis B)
      (P.A.map ψ q) (P.A.map i (proj P V (PathLifts.split M (2 ^ m) T))) := by
  constructor
  · change (2 ^ j : ℕ) • P.A.map i (proj P V a.root) = _
    rw [← map_nsmul, h.root, map_add, ← P.A.map_comp, hi]
  · intro v
    change (2 ^ j : ℕ) • P.A.map i (proj P V (a.basis.map _)) = _
    rw [← map_nsmul, h.cycles, ← P.A.map_comp, hi, hb, D.shortBasis_apply]

/-- Specialize at a receiver satisfying the actual ground and
sample conditions. This works for every offset with that label. -/
theorem received (h : Nominated P e V (D := D) q β T M m j a)
    (w : qbar →+* ℂ_[p]) (hw : ∀ x : P.F, w (e.toQ (P.incl x)) = x)
    (ψ : L →ₐ[P.F] ℂ_[p]) (hψ : ψ.toRingHom = w.comp (subq L))
    (B : Marking.Basis (2 * P.a) D.n (P.A.Point ℂ_[p]))
    (hb : ∀ v, P.A.map ψ (β v) = B.map v) :
    Reading j m (place P V (receive P e w hw) (by positivity) a) (D.shortBasis B)
      (P.A.map ψ q) (P.A.map (receive P e w hw) (proj P V (PathLifts.split M (2 ^ m) T))) :=
  read P e V h _ ψ (receive_comp P e w hw ψ hψ) B hb

end
end SectionConjecture.LogBound.PathReadings
