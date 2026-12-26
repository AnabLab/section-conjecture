import SectionConjecture.LogBound.PlaneAnchor.MarkedStrip
import SectionConjecture.LogBound.PlaneAnchor.PlaneFibre

/-!
# Locating the marks in the plane period expansion

Use the evaluation of the base, the free coefficients and the transverse time
in the very marking used for integration. These data determine the point of
the punctured plane chart and are unchanged by a turn.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneChart

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Transport
open MvPolynomial Matrix Filter
open scoped Topology Matrix.Norms.Elementwise

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {ι τ : Type} {A : AffineChart E} {a : ι → A.A} {F : MvPolynomial (Option τ) A.A}
    (P : PlaneChart A a F) {n : Type} [Fintype n] [DecidableEq n]
    {V : Panel 2 P.star.U.H n} {Y : Type*} [TopologicalSpace Y] {x : Y} {w : Y → ℂ}

/-- The evaluation retained by the local expansion, for all logarithms. -/
def Located (s : Y → ℂ → P.star.U.H.Mark) (b : Y → A.H.Pt) (G : Y → τ → ℂ)
    (x : Y) (w : Y → ℂ) : Prop :=
  ∀ᶠ y in 𝓝 x, ∀ z, Puiseux.q z = w y →
    P.coords (P.star.U.H.loc (s y z)) = eval₂Hom (b y).toRingHom (splice (G y) (w y))

variable {P} {s : Y → ℂ → P.star.U.H.Mark} {b : Y → A.H.Pt} {G : Y → τ → ℂ}

/-- Both the original and the shifted marks specialize to the prescribed point. -/
theorem Located.on_sheet (h : P.Located s b G x w) :
    ∀ᶠ y in 𝓝 x, ∀ z, Puiseux.q z = w y → ∀ u : P.star.U.H.Pt,
      P.coords u = eval₂Hom (b y).toRingHom (splice (G y) (w y)) →
      P.star.U.H.loc (s y z) = u ∧ P.star.U.H.loc (s y (z + 1)) = u := by
  unfold Located at h
  filter_upwards [h] with y hy z hz u hu
  exact ⟨P.coords_inj ((hy _ hz).trans hu.symm),
    P.coords_inj ((hy _ ((Puiseux.q_add_one z).trans hz)).trans hu.symm)⟩

/-- Use the given period expansion, preserving the choice of every mark. -/
def locatedStrip {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {x : X} {w : X → ℂ} {s : X → ℂ → P.star.U.H.Mark}
    {b : X → A.H.Pt} {G : X → τ → ℂ}
    (h : P.Located s b G x w) (N : Matrix n n ℚ) (hN : N * N = 0)
    (U : X → Matrix n n ℂ) (hu : IsUnit (U x))
    (ha : ∀ i j, AnalyticAt ℂ (fun y => U y i j) x)
    (hp : ∀ᶠ y in 𝓝 x, ∀ z, Puiseux.q z = w y →
      (V.P (s y z)).val = (1 + z • N.map (algebraMap ℚ ℂ)) * U y) :
    MarkedStrip V x w :=
  MarkedStrip.ofExpansion s N hN U hu ha (by
    unfold Located at h
    filter_upwards [h] with y hy z hz
    exact P.coords_inj ((hy _ hz).trans (hy _ ((Puiseux.q_add_one z).trans hz)).symm)) hp

end SectionConjecture.LogBound.PlaneAnchor.PlaneChart
