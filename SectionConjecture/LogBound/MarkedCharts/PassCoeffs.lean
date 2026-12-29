import SectionConjecture.LogBound.MarkedCharts.AdaptedBottom

/-!
# Earlier horizontal coefficients on a later moving chart

Trmark 189–211. A map on the two moving rings that respects their
inclusions determines the required horizontal coefficients by
specializing at zero. This does not require a new descent request.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.MarkedCharts.MovingChart

open Polynomial

variable {k E T : Type} [Field k] [CharZero k] [CommRing E] [CommRing T] {g : ℕ}
    {f f' : MvPolynomial (Fin g) k →+* E}
    {A : RationalChart f} {A' : RationalChart f'}
    {p : E[X] →+* T} {q : T →+* E} (D : MovingChart A p q) (D' : MovingChart A' p q)
    (φ : D.R →+* D'.R) (h : D'.incl.comp φ = D.incl)

/-- The two coefficients of the line descend together. -/
def passCoeff : A.R →+* A'.R := D'.ev.comp (φ.comp (D.ψ.comp C))

include h in
theorem passCoeff_incl (x : A.R) :
    A'.incl (D.passCoeff D' φ x) = A.incl x := by
  change D'.toSpread (φ (D.ψ (C x))) = _
  have co : D'.toSpread.comp φ = D.toSpread := by
    rw [D'.toSpread_eq, RingHom.comp_assoc, h, D.toSpread_eq]
  exact (RingHom.congr_fun co (D.ψ (C x))).trans
    ((D.toSpread_ψ (C x)).trans (congrArg A.incl eval_C))

include h in
theorem passCoeff_poly (z : A.R[X]) :
    φ (D.ψ z) = D'.ψ (z.map (D.passCoeff D' φ)) := by
  apply D'.inj
  refine (RingHom.congr_fun h (D.ψ z)).trans ((D.comm z).trans ?_)
  rw [show D'.incl (D'.ψ _) = _ from D'.comm _, Polynomial.map_map,
    show A'.incl.comp (D.passCoeff D' φ) = A.incl from RingHom.ext (D.passCoeff_incl D' φ h)]

end SectionConjecture.LogBound.MarkedCharts.MovingChart
