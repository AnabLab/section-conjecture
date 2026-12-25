import SectionConjecture.LogBound.PathReadings.Base

/-!
# The two field maps of one arithmetic marking

Proposition 12.1 and Lemma 20.2. The mark is chosen over k
and used at every later offset of that alternative.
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

/-- The embedding in the marked centre as a map over the
original field of definition of the projected abelian variety. -/
def source : L →ₐ[P.F] k where
  toRingHom := e.toK
  commutes' x := by
    apply (algebraMap k ℂ_[p]).injective
    exact (DFunLike.congr_fun e.local_eq _).trans
      ((φ.commutes x).trans (P.compatible x).symm)

/-- The receiver acts on these same arithmetic coordinates. -/
def receive (w : qbar →+* ℂ_[p]) (hw : ∀ x : P.F, w (e.toQ (P.incl x)) = x) :
    k →ₐ[P.F] ℂ_[p] := ⟨w.comp e.toQ, hw⟩

/-- Descend the given local equality using the selected
embedding of the closed sample. -/
theorem at_centre (q : P.A.Point L) (Q : (target P).Point k)
    (h : P.A.map φ q = down P ((target P).map (Algebra.ofId k ℂ_[p]) Q)) :
    P.A.map (source P e) q = arithmetic P Q := by
  apply Additive.toMul.injective
  apply Over.OverMorphism.ext
  rw [arithmetic_left]
  exact MarkedCentres.descend (P := P) e q Q φ rfl h

/-- The receiving embedding extends the one requested on
the whole sample field. -/
theorem receive_comp (w : qbar →+* ℂ_[p]) (hw : ∀ x : P.F, w (e.toQ (P.incl x)) = x)
    (ψ : L →ₐ[P.F] ℂ_[p]) (hψ : ψ.toRingHom = w.comp (subq L)) :
    (receive P e w hw).comp (source P e) = ψ := by
  ext x
  exact (congrArg w (DFunLike.congr_fun e.marked x)).trans (DFunLike.congr_fun hψ.symm x)

end
end SectionConjecture.LogBound.PathReadings
