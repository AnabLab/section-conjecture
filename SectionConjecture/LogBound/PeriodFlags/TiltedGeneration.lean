import SectionConjecture.LogBound.AbelianPanel.RelativeData
import SectionConjecture.LogBound.PeriodFlags.CommonConnection
import SectionConjecture.LogBound.PeriodFlags.JetIntegral
import SectionConjecture.LogBound.PeriodFlags.PowerConnection
import SectionConjecture.LogBound.PeriodFlags.PulledKummer
import SectionConjecture.LogBound.PeriodFlags.SignedPowers
import SectionConjecture.LogBound.PeriodFlags.TiltConnection
import SectionConjecture.LogBound.PeriodFlags.TorusAssembly

/-!
# The shifted jet panel on the desk of the marked tests

Trperiod 1059–1073 and 1129–1157. Use the relative panel in the basis
of the boundary row and the Kummer panels of the original logarithms.
One common boundary on the desk suffices for all pairs of orders.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PeriodFlags

open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open OAI.AlgebraicGeometry.ZilberPink FlagGeneration
open KummerPanel PlaneAnchor

variable {H : Hall} {h : ℕ} {y : Fin h → H.Aˣ} {z : Fin h → C(H.Mark, ℂ)}

set_option maxHeartbeats 400000 in
/-- The two boundary rows determine the connection on the shifted sum,
including all copies of the second polynomial block. -/
theorem tilted_jet_connection {K : Type} [Field K] [CharZero K] {a R : ℕ}
    {P Q : Panel 2 H (Unit ⊕ Fin h)}
    {U : Panel 2 H (Request h a)} {W : Panel 2 H (Request h (R - 1))}
    (T : FlagData K h) (φ : H.A →+* K)
    (hz : ∀ j v, Complex.exp (z j v) = H.eval v (y j)) (hh : 0 < h)
    (coord : ∀ j, T.y j = φ (y j)) (sound : P.Sound)
    (row : ∀ δ, P.matrix φ δ = boundaryConnection (T.dlog δ))
    (boundary : CommonBoundary hz Q)
    (hU : PolynomialPower P a U) (hW : PolynomialPower Q (R - 1) W) :
    (tilt (jetSum (R := R) U W) R).matrix φ = conn T a R := by
  let : GeometricPeriods.Tin := GeometricPeriods.Tin.holds
  let : Clarity := Clarity.holds
  let : HorizontalClosure := HorizontalClosure.of_prerequisites
  have hQ := boundary.sound hh
  funext δ
  have torus : Q.matrix φ δ = boundaryConnection (fun j => δ (T.y j) / T.y j) := by
    simpa only [coord] using boundary.matrix_eq hh hQ φ δ
  obtain ⟨sU, mU⟩ := hU.matrix_eq sound φ δ (T.dlog δ) (row δ)
  obtain ⟨sW, mW⟩ := hW.matrix_eq hQ φ δ (fun j => δ (T.y j) / T.y j) torus
  have sum : (jetSum (R := R) U W).Sound :=
    sU.sum ((Panel.Sound.powers 2 H (Request h a) 0).tensor sW)
  exact (congrFun (tilt_matrix sum R φ) δ).trans
    (jetSum_matrix (R := R) T φ δ sU sW mU mW)

variable {S J : Hall} {M : IntermediateField ℚ ℂ} {D : Desk M}
    {c n r : Type} [DecidableEq c] [Fintype c] [DecidableEq n] [Fintype n]
    [DecidableEq r] [Fintype r]
    {C₀ : Panel 2 S c} {Y : Panel 2 S n} {Z : Panel 2 S r}

set_option maxHeartbeats 400000 in
/-- On the level desk of the marked sector tests, retain the original
span and generators. The level-four comparison supplies integrality
of the very relative panel used for the two power constructions. -/
theorem tilted_generation_on_pass (A : AbelianPanel.RelativeData S (Fin h))
    (span : SpanMaps C₀ Y Z A.P) (p : Pass S H) (f : Pass J S) (g : Pass D J)
    (four : Period.LevelFour (A.P.pull f).toArithmeticSystem)
    (hz : ∀ j v, Complex.exp (z j v) = H.eval v (y j)) (hh : 0 < h)
    (T : FlagData M h)
    (coord : ∀ j, T.y j = D.val ((p.comp (f.comp g)).ψ (y j)))
    (row : ∀ δ, (A.P.pull (f.comp g)).matrix D.val δ = boundaryConnection (T.dlog δ)) :
    let q := p.comp (f.comp g)
    let P := A.P.pull (f.comp g)
    ∃ Q : Panel 2 D (Unit ⊕ Fin h), ∀ a R : ℕ,
      ∃ (U : Panel 2 D (Request h a)) (W : Panel 2 D (Request h (R - 1))),
        Built (Y.pull (f.comp g)) (fun j => (fourPanel (hz j)).pull q)
          (tilt (jetSum (R := R) U W) R) ∧
        (tilt (jetSum (R := R) U W) R).matrix D.val = conn T a R ∧
        P.toArithmeticSystem.Integral ∧
        (∀ w k, (P.fiber w).W k = FlagInterpolation.std (-AbelianPanel.relativeWeight) (-k)) ∧
        CommonBoundary (y := fun j => Units.map q.ψ.toMonoidHom (y j))
          (z := fun j => (z j).comp q.lift) (fun j => log_on_pass (hz j) q) Q ∧
        PolynomialPower P a U ∧ PolynomialPower Q (R - 1) W := by
  intro q P
  let unit : Fin h → D.Aˣ := fun j => Units.map q.ψ.toMonoidHom (y j)
  let L : Fin h → C(D.Mark, ℂ) := fun j => (z j).comp q.lift
  have hL : ∀ j w, Complex.exp (L j w) = D.eval w (unit j) := fun j => log_on_pass (hz j) q
  obtain ⟨Q, boundary, _⟩ := torus_assembly (y := unit) (z := L) hL hh
  have integral : P.toArithmeticSystem.Integral := by
    change (A.P.pull (f.comp g)).toArithmeticSystem.Integral
    rw [Panel.pull_comp]
    exact four.integral.pull g
  refine ⟨Q, ?_⟩
  intro a R
  obtain ⟨U, hU⟩ := signed_powers P a
  obtain ⟨W, hW⟩ := signed_powers Q (R - 1)
  refine ⟨U, W, ?_, ?_, integral, fun w => A.weight ((f.comp g).lift w), boundary, hU, hW⟩
  · have built := builtJet_on_pass (R := R) span (f.comp g) q hz hh boundary hU hW
    simp only [fourPanel_pull] at built ⊢
    exact Built.tilt_of_kummer (y := unit) (z := L) hL hh built R
  · exact tilted_jet_connection (R := R) (y := unit) (z := L) T D.val hL hh
      coord (A.sound.pull (f.comp g)) row boundary hU hW

end SectionConjecture.LogBound.PeriodFlags
