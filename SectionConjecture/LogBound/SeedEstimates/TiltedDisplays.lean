import SectionConjecture.LogBound.PeriodFlags.TiltedGeneration
import SectionConjecture.LogBound.SeedEstimates.SharedTilt

/-!
# The prescribed jets and their issued displays on one refinement

Trperiod 1129–1157 and trmark 95–119. Use the curve and the logarithms
on the desk of the marked sector tests. Retain the requests of each
live plan on its cold image, including every repeated occurrence.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedBridge

open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open SeedEstimates.CircleSeed.GeometricTree Ordinary PeriodFlags Filter
open SeedCategory FormalFlags FlagInterpolation KummerPanel PlaneAnchor

universe z v v'

variable [Tangent.Current] {H S J : Hall} {M : IntermediateField ℚ ℂ} {D : Desk M}
    {h : ℕ} {y : Fin h → H.Aˣ} {l : Fin h → C(H.Mark, ℂ)}
    {n : FI} {c r : Type} [DecidableEq c] [Fintype c] [DecidableEq r] [Fintype r]
    {C₀ : Panel 2 S c} {Y : Panel 2 S n} {Z : Panel 2 S r}
    {B : Matrix n Unit ℚ} {C : Matrix n Unit D.A}
    {β : Fin h → Matrix (Fin 2) Unit ℚ} {u : Fin h → Matrix (Fin 2) Unit D.A}

set_option maxHeartbeats 400000 in
/-- Fix the boundary before the orders. Any finite family of orders
and adapted frames admits simultaneous displays on all sufficiently
late refinements. The presentation at each order serves both plans. -/
theorem tilted_displays_on_pass (A : AbelianPanel.RelativeData S (Fin h))
    (span : SpanMaps C₀ Y Z A.P) (p : Pass S H) (f : Pass J S) (g : Pass D J)
    (four : Period.LevelFour (A.P.pull f).toArithmeticSystem)
    (hz : ∀ j w, Complex.exp (l j w) = H.eval w (y j)) (hh : 0 < h)
    (field : letI := D.val.toAlgebra; IsFractionRing D.A M)
    (T : FlagData M h) (coord : ∀ j, T.y j = D.val ((p.comp (f.comp g)).ψ (y j)))
    (row : ∀ δ, (A.P.pull (f.comp g)).matrix D.val δ = boundaryConnection (T.dlog δ))
    (curve : DetectedBox (n := n) (Y.pull (f.comp g)) B C)
    (logs : ∀ j, DetectedBox (n := FI.of (Fin 2))
      ((fourPanel (hz j)).pull (p.comp (f.comp g))) (β j) (u j)) :
    let q := p.comp (f.comp g)
    let d := (⟨D, principal.self D⟩ : Subtype (principal D))
    let N : Generators d :=
      Listed D curve.system (.id D) (fun j => (logs j).system) (fun _ => .id D)
    ∀ tests : Tests N, SharedReturns N curve.system (.id D) →
    ∃ Q : Panel 2 D (Unit ⊕ Fin h),
      CommonBoundary (y := fun j => Units.map q.ψ.toMonoidHom (y j))
        (z := fun j => (l j).comp q.lift) (fun j => log_on_pass (hz j) q) Q ∧
      ∀ {I : Type} [Finite I] (a R : I → ℕ),
      ∃ (U : ∀ j, Panel 2 D (Request h (a j))) (W : ∀ j, Panel 2 D (Request h (R j - 1))),
        (∀ j, PolynomialPower (A.P.pull (f.comp g)) (a j) (U j) ∧
          PolynomialPower Q (R j - 1) (W j)) ∧
        ∀ frame : ∀ j, FrameData T (a j) (R j),
        ∀ᶠ E : Subtype (principal D) in atTop, ∀ j,
          ∃ (i : d ≤ E) (s : LivePlan (admissible d tests.selection) E)
            (b : CentralPlan (admissible d tests.selection) E
              ((tilt (jetSum (R := R j) (U j) (W j)) (R j)).pull
                (Desk.arrow (show D ≤ E.1 from i))) (shiftedFlag T (a j) (R j)) s)
            (c : PreparedTilt b) (k : ℕ) (π : MvPolynomial (Fin k) ℚ →+* E.1.A)
            (onto : Function.Surjective π),
            Nonempty (JetChart (frame j) E.1) ∧ (s.table π onto).Exhibits s.plan ∧
            (c.cols.cold.live.table π onto).Exhibits c.cols.cold.live.plan ∧
            requests.{z,v} (B := tests) c.cols.cold.live.plan c.cols.cold.live.allowed =
              requests.{z,v} (B := tests) s.plan s.allowed ∧
            ∀ t : Set E.1.A, t.Finite →
              LivePlan.IdentityDisplay.{z,v,v'} (B := tests) (Z := curve.system)
                c.cols.cold.live π onto c.wt
                ((Pass.id D).comp (Desk.arrow (show D ≤ E.1 from i))) t := by
  intro q d N tests share
  obtain ⟨Q, powers⟩ := tilted_generation_on_pass (D := D) A span p f g four hz hh T coord row
  obtain ⟨_, _, _, _, _, _, common, _⟩ := powers 0 0
  refine ⟨Q, common, ?_⟩
  intro I finite a R
  choose U W data using fun j => powers (a j) (R j)
  refine ⟨U, W, fun j => (data j).2.2.2.2.2, ?_⟩
  intro frame
  refine eventually_all.mpr fun j => ?_
  obtain ⟨built, matrix, integral, weight, boundary, hU, hW⟩ := data j
  have late := shared_tilt_display.{z,v,v'} (D := D) (n := n) (a := a j) (R := R j)
    (f := fun k => Units.map q.ψ.toMonoidHom (y k)) (L := fun k => (l k).comp q.lift)
    (hL := fun k => log_on_pass (hz k) q)
    curve logs field T built matrix integral weight boundary hU hW tests share (frame j)
  filter_upwards [late] with E output
  obtain ⟨i, s, b, c, k, π, onto, chart, live, cold, display⟩ := output
  exact ⟨i, s, b, c, k, π, onto, chart, live, cold, rfl, display⟩

end SectionConjecture.LogBound.SeedBridge
