import SectionConjecture.LogBound.SeedBridge.BeforeScale
import SectionConjecture.LogBound.SeedBridge.DetectorSample
import SectionConjecture.LogBound.SeedEstimates.SelectedRays

/-!
# Ordinary tests for the curve and the rescaled Kummer panels

For #2721, trperiod 1129–1155. Use the good boxes from the common
localization and retain the designated unit in each detected panel.
The curve box still supplies the coordinates and lifts of the abelian
box. Each system is already on the initial desk of the tests.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedBridge

noncomputable section

open AlgebraicGeometry OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems
open FlagInterpolation Cell Module OAI.AlgebraicGeometry.ZilberPink
open FlagGeneration FlagRealization Jacobi.PeriodGeneration PlaneAnchor KummerPanel
open GeometricDetection Period SeedEstimates.CircleSeed.GeometricTree Ordinary

variable [Tangent.Current] {H S J : Hall}

/-- A native box and the designated injection of the unit, with both
matrices still in the coordinates of the original panel. -/
structure DetectedBox {n : FI} (V : Panel 2 S n) (β : Matrix n Unit ℚ)
    (a : Matrix n Unit S.A) where
  i : FI
  box : Box (n := n) i V
  good : box.X.Good
  native : DegreeEstimates.Native RealizableData box.X
  family : DetectorFamily V
  unit : Starts ⟨i, box.X⟩
  mono : unit.Mono
  betti : unit.β = β
  deRham : unit.dR = a

namespace DetectedBox

variable {n : FI} {V : Panel 2 S n} {β : Matrix n Unit ℚ} {a : Matrix n Unit S.A}

abbrev system (b : DetectedBox (n := n) V β a) : SystemData := ⟨b.i, b.box.X⟩

theorem conditions (b : DetectedBox (n := n) V β a) :
    b.system.X.Good ∧ Nonempty b.system.X.n ∧ DetectorFamily b.system.X.V := by
  refine ⟨b.good, ?_, b.family⟩
  change Nonempty n
  by_contra! h
  exact zero_ne_one (congrFun (b.mono (a₁ := 0) (a₂ := fun _ => 1) (Subsingleton.elim ..)) ())

end DetectedBox

/-- Membership is indexed by both the actual system and its marked pass.
The curve is always a member, even if there are no Kummer panels. -/
inductive Listed {K : IntermediateField ℚ ℂ} (D : Desk K) {κ : Type}
    (Y : SystemData) (f : Pass D Y.X.H) (V : κ → SystemData) (g : ∀ j, Pass D (V j).X.H) :
    ∀ X : SystemData, Pass D X.X.H → Prop
  | curve : Listed D Y f V g Y f
  | kummer (j : κ) : Listed D Y f V g (V j) (g j)

variable {G : AGp (Sp S.E)} {E : G.VecExt} {Z : E.total.pt (Sp.pt (algebraMap S.E S.A))}
    {ι : Type} [Fintype ι] [DecidableEq ι] {a : Basis ι ℚ ((single G.alg).HB (AbelianPanel.base S) ℚ 1)}
    {L : C(S.Mark, E.total.Lie (AbelianPanel.base S))}
    {n : FI} {c r : Type} [DecidableEq c] [Fintype c] [DecidableEq r] [Fintype r]

/-- Apply the actual joint detector construction at a prescribed generic
mark. The chosen family of tests uses only the curve box and the named
Kummer boxes on this desk. Their designated units are the ones pulled
along the displayed passes. -/
theorem joint_tests_of_relative (A : AbelianPanel.RelativeData S ι)
    (Y : Panel 2 S n) (C₀ : Panel 2 S c) (R : Panel 2 S r)
    (m : SpanMaps C₀ Y R A.P)
    (sound : Y.Sound) (growth : Coefficients.Moderate Y.P)
    (w d : n → ℤ)
    (W : ∀ s j, (Y.fiber s).W j = std (-w) (-j))
    (F : ∀ s, (Y.fiber s).F = push (Y.P s).val (std d))
    {κ : Type} [Finite κ] {y : κ → H.Aˣ} {z : κ → C(H.Mark, ℂ)}
    (hz : ∀ j s, Complex.exp (z j s) = H.eval s (y j))
    (hi : Complex.I ∈ H.E) (p : Pass S H)
    (ak : ∀ j, CurveDetection.Anchor ((kummerPanel (hz j)).pull p))
    (f : Pass J S) (he : f.ψ.Etale) (hf : f.ψ.Finite)
    (fourA : Period.LevelFour (A.P.pull f).toArithmeticSystem)
    (fourY : Period.LevelFour (Y.pull f).toArithmeticSystem)
    (u : (Panel.tate 2 J 0).Map (Y.pull f)) (hu : u.Mono)
    (ay : CurveDetection.Anchor (Y.pull f)) :
    ∃ b : J.A, b ≠ 0 ∧ ∀ x : J.Mark, Function.Injective (J.loc x) →
      ∃ (K : IntermediateField ℚ ℂ) (D : Desk K),
        (letI := D.val.toAlgebra; IsFractionRing D.A K) ∧
        ∃ g : Pass D J, g.Inlet b ∧ IsUnit (g.ψ b) ∧ g.lift D.zero = x ∧
          (∀ r, (D.val (g.ψ r) : ℂ) = J.loc x r) ∧
          let q := p.comp (f.comp g)
          let v := fun j => (rescale (hz j)).comp (unitMap (hz j))
          ∃ (curve : DetectedBox (n := n) (Y.pull (f.comp g)) u.β (u.dR.map g.ψ))
            (logs : ∀ j, DetectedBox (n := FI.of (Fin 2)) ((fourPanel (hz j)).pull q)
              (v j).β ((v j).dR.map q.ψ)),
            (∃ (ω : Form curve.i (Unit ⊕ ι)) (k : ℕ),
              let B := Box.mk (V := A.P.pull (f.comp g)) (n := FI.of (Unit ⊕ ι))
                curve.box.coord AbelianPanel.relativeWeight (AbelianPanel.relativeGrade A.support)
                ω curve.box.c k
              B.X.Good ∧ DegreeEstimates.Native RealizableData B.X) ∧
            Nonempty (Tests (d := (⟨D, principal.self D⟩ : Subtype (principal D)))
              (Listed D curve.system (.id D) (fun j => (logs j).system) (fun _ => .id D))) := by
  obtain ⟨b, hb, h⟩ :=
    joint_detectors_of_relative A Y C₀ R m sound growth w d W F hz hi p ak f he hf fourA fourY u hu ay
  refine ⟨b, hb, fun x hx => ?_⟩
  obtain ⟨K, D, frac, g, inlet, unit, mark, eval⟩ := detector_sample b hb x hx
  obtain ⟨⟨i, B, good, native, companion⟩, ⟨gw, ⟨s, inj, betti, dr⟩, _⟩, kum⟩ := h D g unit
  let curve : DetectedBox (n := n) (Y.pull (f.comp g)) u.β (u.dR.map g.ψ) :=
    ⟨i, B, good, native, gw, s, inj, betti, dr⟩
  let q := p.comp (f.comp g)
  let v := fun j => (rescale (hz j)).comp (unitMap (hz j))
  have log (j : κ) : Nonempty (DetectedBox (n := FI.of (Fin 2)) ((fourPanel (hz j)).pull q)
      (v j).β ((v j).dR.map q.ψ)) := by
    obtain ⟨⟨i, B, good, native⟩, gw, ⟨s, inj, betti, dr⟩, _⟩ := kum j
    exact ⟨⟨i, B, good, native, gw, s, inj, betti, dr⟩⟩
  let logs := fun j => Classical.choice (log j)
  refine ⟨K, D, frac, g, inlet, unit, mark, eval, curve, logs, companion, ?_⟩
  have : HodgeMetric.Rules := HodgeMetric.rules
  apply Ordinary.tests
  intro X a member
  cases member with
  | curve => exact curve.conditions
  | kummer j => exact (logs j).conditions

/-- Specialization to the full standard presentation on the same Hall. -/
theorem joint_tests (A : AbelianPanel.Standard E Z a L)
    (Y : Panel 2 S n) (C₀ : Panel 2 S c) (R : Panel 2 S r)
    (m : SpanMaps C₀ Y R A.F.P)
    (sound : Y.Sound) (growth : Coefficients.Moderate Y.P)
    (w d : n → ℤ)
    (W : ∀ s j, (Y.fiber s).W j = std (-w) (-j))
    (F : ∀ s, (Y.fiber s).F = push (Y.P s).val (std d))
    {κ : Type} [Finite κ] {y : κ → H.Aˣ} {z : κ → C(H.Mark, ℂ)}
    (hz : ∀ j s, Complex.exp (z j s) = H.eval s (y j))
    (hi : Complex.I ∈ H.E) (p : Pass S H)
    (ak : ∀ j, CurveDetection.Anchor ((kummerPanel (hz j)).pull p))
    (f : Pass J S) (he : f.ψ.Etale) (hf : f.ψ.Finite)
    (fourA : Period.LevelFour (A.F.P.pull f).toArithmeticSystem)
    (fourY : Period.LevelFour (Y.pull f).toArithmeticSystem)
    (u : (Panel.tate 2 J 0).Map (Y.pull f)) (hu : u.Mono)
    (ay : CurveDetection.Anchor (Y.pull f)) :
    ∃ b : J.A, b ≠ 0 ∧ ∀ x : J.Mark, Function.Injective (J.loc x) →
      ∃ (K : IntermediateField ℚ ℂ) (D : Desk K),
        (letI := D.val.toAlgebra; IsFractionRing D.A K) ∧
        ∃ g : Pass D J, g.Inlet b ∧ IsUnit (g.ψ b) ∧ g.lift D.zero = x ∧
          (∀ r, (D.val (g.ψ r) : ℂ) = J.loc x r) ∧
          let q := p.comp (f.comp g)
          let v := fun j => (rescale (hz j)).comp (unitMap (hz j))
          ∃ (curve : DetectedBox (n := n) (Y.pull (f.comp g)) u.β (u.dR.map g.ψ))
            (logs : ∀ j, DetectedBox (n := FI.of (Fin 2)) ((fourPanel (hz j)).pull q)
              (v j).β ((v j).dR.map q.ψ)),
            (∃ (ω : Form curve.i (Unit ⊕ ι)) (k : ℕ),
              let B := Box.mk (V := A.F.P.pull (f.comp g)) (n := FI.of (Unit ⊕ ι))
                curve.box.coord AbelianPanel.relativeWeight (AbelianPanel.relativeGrade A.support)
                ω curve.box.c k
              B.X.Good ∧ DegreeEstimates.Native RealizableData B.X) ∧
            Nonempty (Tests (d := (⟨D, principal.self D⟩ : Subtype (principal D)))
              (Listed D curve.system (.id D) (fun j => (logs j).system) (fun _ => .id D))) :=
  joint_tests_of_relative A.asRelative Y C₀ R m sound growth w d W F hz hi p ak f he hf
    fourA fourY u hu ay

end

end SectionConjecture.LogBound.SeedBridge
