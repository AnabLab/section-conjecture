import SectionConjecture.LogBound.MarkedCharts.MovingChart
import SectionConjecture.LogBound.MarkedCharts.Coords
import Mathlib.RingTheory.PolynomialAlgebra

/-!
# The bottom and the adapted coordinates of the moving chart

For trmark 189–209, 226–231 the chart and the bottom torsor are both
fixed before increasing the level. The movement of σ is the actual
étale neighbourhood. At zero the restriction keeps all spread coordinates.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.MarkedCharts.MovingChart

open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
open Polynomial

variable {k E T : Type} [Field k] [CharZero k] [CommRing E] [CommRing T] {g : ℕ}
  {f : MvPolynomial (Fin g) k →+* E} {A : RationalChart f}
  {p : E[X] →+* T} {q : T →+* E} (D : MovingChart A p q)

/-- The descended structure map of the étale neighbourhood. -/
abbrev ψ : A.R[X] →+* D.R := algebraMap A.R[X] D.R

/-- Restrict to the zero section in the original spread. -/
def toSpread : D.R →+* E := A.incl.comp D.ev

theorem toSpread_eq : D.toSpread = q.comp D.incl := D.section_eq

theorem toSpread_ψ (z : A.R[X]) : D.toSpread (D.ψ z) = A.incl (eval 0 z) :=
  congrArg A.incl (RingHom.congr_fun D.zero z)

theorem isDomain [IsDomain T] : IsDomain D.R :=
  Function.Injective.isDomain D.incl D.inj

private theorem poly_etale {R S : Type} [CommRing R] [CommRing S]
    (j : R →+* S) (hj : j.Etale) : (mapRingHom j).Etale := by
  let := j.toAlgebra
  let := Polynomial.algebra R S
  exact RingHom.Etale.isStableUnderBaseChange R S R[X] S[X] hj

/-- First σ, then the original étale coordinates. -/
def u : Fin (g + 1) → D.R :=
  Fin.cases (D.ψ X) (fun i => D.ψ (C (A.chart (MvPolynomial.X i))))

instance alg : Algebra ℚ D.R :=
  (D.ψ.comp (C.comp (A.chart.comp MvPolynomial.C))).toAlgebra

theorem u_etale : (MvPolynomial.aeval (R := ℚ) D.u).toRingHom.Etale := by
  let j := D.ψ.comp ((mapRingHom A.chart).comp
    (MvPolynomial.finSuccEquiv ℚ g).toAlgHom.toRingHom)
  have h : (MvPolynomial.aeval (R := ℚ) D.u).toRingHom = j := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · exact RingHom.congr_fun (RingHom.ext_rat
        ((MvPolynomial.aeval (R := ℚ) D.u).toRingHom.comp MvPolynomial.C)
        (j.comp MvPolynomial.C)) r
    · cases i using Fin.cases <;> simp [j, u, MvPolynomial.finSuccEquiv_X_zero,
      MvPolynomial.finSuccEquiv_X_succ]
  rw [h]
  exact RingHom.Etale.stableUnderComposition _ _
    (RingHom.Etale.stableUnderComposition _ _
      (RingHom.Etale.of_bijective (MvPolynomial.finSuccEquiv ℚ g).bijective)
      (poly_etale A.chart A.etale)) (RingHom.etale_algebraMap.mpr D.etale)

instance smooth : Algebra.Smooth ℚ D.R := by
  let j := (MvPolynomial.aeval (R := ℚ) D.u).toRingHom
  rw [← RingHom.smooth_algebraMap, RingHom.ext_rat (algebraMap ℚ D.R)
    (j.comp (algebraMap ℚ (MvPolynomial (Fin (g + 1)) ℚ)))]
  exact RingHom.Smooth.stableUnderComposition _ _ (RingHom.smooth_algebraMap.mpr inferInstance)
    ((RingHom.etale_iff_formallyUnramified_and_smooth j).mp D.u_etale).2

variable (L : PuncturedLineData D.R) (c : D.R) {G₀ : Type} [Group G₀] [Finite G₀]
  (F₀ : Torsor L.B G₀)

/-- Keep the punctured line, its named cusp and the bottom of the frame tower. -/
def bottom : Bottom where
  A := D.R
  m := some ⟨A.R, D.ψ, RingHom.etale_algebraMap.mpr D.etale⟩
  C := L
  c := c
  G₀ := G₀
  F₀ := F₀

/-- Étale coordinates on this bottom. -/
def coords : Coords (D.bottom L c F₀) := ⟨g, D.u, D.u_etale⟩

theorem adapted : (D.coords L c F₀).Adapted := by
  refine ⟨(⟨A.R, D.ψ, RingHom.etale_algebraMap.mpr D.etale⟩ : Sheet D.R), rfl, rfl, ?_⟩
  exact fun i => ⟨A.chart (MvPolynomial.X i), rfl⟩

theorem sigma : D.toSpread ((D.coords L c F₀).u 0) = 0 := by
  change D.toSpread (D.ψ X) = 0
  rw [D.toSpread_ψ, eval_X, map_zero]

theorem incl_zero : D.incl (D.u 0) = p X := by
  change D.incl (D.ψ X) = _
  rw [D.comm, map_X]

theorem incl_succ (i : Fin g) : D.incl (D.u i.succ) = p (C (f (MvPolynomial.X i))) := by
  change D.incl (D.ψ (C (A.chart (MvPolynomial.X i)))) = _
  rw [D.comm, map_C, A.coord]

theorem toSpread_succ (i : Fin g) : D.toSpread (D.u i.succ) = f (MvPolynomial.X i) := by
  change D.toSpread (D.ψ (C (A.chart (MvPolynomial.X i)))) = _
  rw [D.toSpread_ψ, eval_C, A.coord]

end SectionConjecture.LogBound.MarkedCharts.MovingChart
