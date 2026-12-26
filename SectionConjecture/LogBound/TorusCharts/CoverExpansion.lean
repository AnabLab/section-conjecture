import SectionConjecture.LogBound.TorusCharts.FormalLifts
import SectionConjecture.LogBound.TorusCharts.MarkedVertices

/-!
# Displacement through the translated cover

Trmark 119–151. Use the actual finite étale algebra of the translated
cover and any one of its points at zero. The whole displacement has
a unique lift, with the prescribed vertex values as constant terms.
-/

set_option autoImplicit false

open SAV OAI.NumberTheory.Transcendence

namespace SectionConjecture.LogBound.TorusCharts.Centre.Paths.OnCover

open Vertical AV MvPowerSeries Division

variable {k : Type} [Field k] {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} {J I H : Type} {D : B.Paths J I H} {σ : k →+* ℂ}
  {O : OriginChart G} {s : V.family.Normalized O} {ι : Type} {z : ι → O.R}
  (R : D.OnCover s z σ)

/-- An ordinary point of the translated cover above zero. -/
abbrev Lift := Sol R.P.zeroPoint (R.P.Cover B.ring)

theorem card [IsAlgClosed k] : Nat.card R.Lift = Module.finrank K L :=
  B.card_pullback R.P

variable {A : Type} [CommRing A] [Algebra k A]
  {τ : Type} [Fintype τ] [LinearOrder τ]

/-- An arbitrary formal displacement in the chart, through the
specified lift and with no further change to the marking field. -/
theorem expansion (x : O.R →ₐ[k] MvPowerSeries τ A)
    (hx : ∀ a, constantCoeff (x a) = algebraMap k A (O.origin a)) (q : R.Lift) :
    ∃ hd : IsUnit (x R.P.d), ∃! f,
      Expansion.Through (Fractions.lift R.P.d x hd).toRingHom
        ((algebraMap k A).comp q.toRingHom) f := by
  have hd : IsUnit (x R.P.d) := by
    rw [isUnit_iff_constantCoeff, hx]
    exact (isUnit_iff_ne_zero.mpr R.P.regular).map _
  have := R.P.etale B.ring
  refine ⟨hd, Expansion.existsUnique _ _ ?_⟩
  apply IsLocalization.ringHom_ext (Submonoid.powers R.P.d)
  ext a
  change algebraMap k A (q (algebraMap (Localization.Away R.P.d) _
    (algebraMap O.R (Localization.Away R.P.d) a))) =
    constantCoeff (Fractions.lift R.P.d x hd (algebraMap O.R (Localization.Away R.P.d) a))
  rw [q.commutes, Fractions.lift_apply, hx]
  exact congrArg (algebraMap k A) (Fractions.lift_apply R.P.d O.origin
    (isUnit_iff_ne_zero.mpr R.P.regular) a)

omit [Fintype τ] [LinearOrder τ] in
/-- The power series obtained from any vertex has the same constant
term as the original choice at the corresponding lift of T. -/
theorem vertex_constant (q : R.Lift) {u : Localization.Away R.P.d →+* MvPowerSeries τ A}
    {f : R.P.Cover B.ring →+* MvPowerSeries τ A}
    (hf : Expansion.Through u ((algebraMap k A).comp q.toRingHom) f) (j : J) :
    constantCoeff (f (R.P.fromSpread B.ring (R.w j))) =
      algebraMap k A (R.P.fibreEquiv B.ring q (R.w j)) :=
  RingHom.congr_fun hf.2 _

end SectionConjecture.LogBound.TorusCharts.Centre.Paths.OnCover
