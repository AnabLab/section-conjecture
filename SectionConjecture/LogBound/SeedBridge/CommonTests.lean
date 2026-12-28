import SectionConjecture.LogBound.SeedBridge.JointTests
import SectionConjecture.LogBound.SeedEstimates.PrincipalRequests

/-!
# All ordinary generators on the curve sectors

The output of `joint_tests` permits different sectors in its Kummer
boxes. To use one parent mark in #2721, put these panels on the curve
box and take the ordinary tests only after making this change.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedBridge

open OAI.AlgebraicGeometry.ZilberPink Availability Period Nonstandard
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems
open AlgebraicGeometry Cell Module PlaneAnchor
open FlagGeneration FlagRealization Jacobi.PeriodGeneration KummerPanel
open FlagInterpolation GeometricDetection SeedEstimates.CircleSeed.GeometricTree Ordinary SeedCategory

variable [Tangent.Current] {H S J : Hall}

section
variable {m n : FI}

private theorem from_detector (X : SystemData) (good : X.X.Good)
    (family : DetectorFamily X.X.V) (u : Starts X) (inj : u.Mono) :
    DegreeEstimates.Native RealizableData X.X := by
  have : HodgeMetric.Rules := HodgeMetric.rules
  obtain ⟨i, Y⟩ := X
  let X : SystemData := ⟨i, Y⟩
  have packets := DetectorFamily.hasDetectors X good family u inj False False.elim
  have realizes := criterion_of Ported.OAI.lifts
  change DegreeEstimates.Native RealizableData Y
  unfold DegreeEstimates.Native
  eventually M =>
  unfold RealizableData
  intro _ _
  exact (‡realizes ☆(SystemData.mk i Y) False (by transfer; exact good)
    (‡(limitedSize_fixed X good)) (by apply ‡packets)).1

/-- Replace just the coordinates and sectors of a detected box.
The panel, its detector family and the two matrices of the unit
stay fixed. Native realization is proved for the new box. -/
theorem DetectedBox.on_sectors {Y : Panel 2 S m} {V : Panel 2 S n}
    {B : Matrix m Unit ℚ} {A : Matrix m Unit S.A}
    {β : Matrix n Unit ℚ} {a : Matrix n Unit S.A}
    (curve : DetectedBox (n := m) Y B A) (b : DetectedBox (n := n) V β a)
    (growth : Coefficients.Moderate V.P) :
    ∃ z : DetectedBox (n := n) V β a,
      ∃ (ω : Form curve.i n) (k : ℕ),
        z.system = companion curve.system V b.box.weight b.box.grade ω k := by
  obtain ⟨ω, k, good⟩ := Ported.OAI.wrap_shared (m := m) (n := n)
    curve.box curve.good V b.good.sound growth b.good.four
    b.box.weight b.box.grade b.good.W b.good.F
  let t : Box (n := n) curve.i V := ⟨curve.box.coord, b.box.weight, b.box.grade, ω, curve.box.c, k⟩
  have nat := from_detector ⟨curve.i, t.X⟩ good b.family b.unit b.mono
  exact ⟨⟨curve.i, t, good, nat, b.family, b.unit, b.mono, b.betti, b.deRham⟩, ω, k, rfl⟩

variable {K : IntermediateField ℚ ℂ} {D : Desk K} {Y : Panel 2 D m}
    {B : Matrix m Unit ℚ} {A : Matrix m Unit D.A}

/-- Use the curve as the common parent for every Kummer companion.
Both the tests and the return maps refer to the resulting list, before
the ordinary generation argument chooses a plan. -/
theorem shared_tests (curve : DetectedBox (n := m) Y B A)
    {κ : Type} {V : κ → Panel 2 D n}
    {β : κ → Matrix n Unit ℚ} {a : κ → Matrix n Unit D.A}
    (logs : ∀ j, DetectedBox (n := n) (V j) (β j) (a j))
    (growth : ∀ j, Coefficients.Moderate (V j).P) :
    ∃ z : ∀ j, DetectedBox (n := n) (V j) (β j) (a j),
      (∀ j, ∃ (w d : n → ℤ) (ω : Form curve.i n) (k : ℕ),
        (z j).system = companion curve.system (i := n) (V j) w d ω k) ∧
      let N : Generators (⟨D, principal.self D⟩ : Subtype (principal D)) :=
        Listed D curve.system (.id D) (fun j => (z j).system) (fun _ => .id D)
      Nonempty (Tests N) ∧ SharedReturns N curve.system (.id D) := by
  have : HodgeMetric.Rules := HodgeMetric.rules
  choose z ω k eq using fun j => curve.on_sectors (logs j) (growth j)
  refine ⟨z, fun j => ⟨_, _, _, _, eq j⟩, ?_⟩
  intro N
  constructor
  · apply Ordinary.tests
    intro X f member
    cases member with
    | curve => exact curve.conditions
    | kummer j => exact (z j).conditions
  · apply SharedReturns.of_companions
    intro X f member
    cases member with
    | curve => exact ⟨m, Y, curve.box.weight, curve.box.grade, curve.box.ω, curve.box.bud, rfl, HEq.rfl⟩
    | kummer j =>
      exact ⟨n, V j, (logs j).box.weight, (logs j).box.grade, ω j, k j, eq j, HEq.rfl⟩

end

variable {G : AGp (Sp S.E)} {E : G.VecExt} {Z : E.total.pt (Sp.pt (algebraMap S.E S.A))}
    {ι : Type} [Fintype ι] [DecidableEq ι] {a : Basis ι ℚ ((single G.alg).HB (AbelianPanel.base S) ℚ 1)}
    {L : C(S.Mark, E.total.Lie (AbelianPanel.base S))}
    {n : FI} {c r : Type} [DecidableEq c] [Fintype c] [DecidableEq r] [Fintype r]

/-- Put the Kummer systems on the actual curve sectors before taking
ordinary tests. Keep the generic point, localization, designated unit
matrices and abelian companion from the joint detector construction. -/
theorem joint_sector_tests_of_relative (A : AbelianPanel.RelativeData S ι)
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
            (∀ j, ∃ (w d : Fin 2 → ℤ) (ω : Form curve.i (Fin 2)) (k : ℕ),
              (logs j).system = companion curve.system (i := FI.of (Fin 2))
                ((fourPanel (hz j)).pull q) w d ω k) ∧
            let N : Generators (⟨D, principal.self D⟩ : Subtype (principal D)) :=
              Listed D curve.system (.id D) (fun j => (logs j).system) (fun _ => .id D)
            Nonempty (Tests N) ∧ SharedReturns N curve.system (.id D) := by
  obtain ⟨b, hb, at_point⟩ :=
    joint_tests_of_relative A Y C₀ R m sound growth w d W F hz hi p ak f he hf fourA fourY u hu ay
  refine ⟨b, hb, fun x hx => ?_⟩
  obtain ⟨K, D, frac, g, inlet, unit, mark, eval, curve, logs, abelian, _⟩ := at_point x hx
  have moderate (j : κ) : Coefficients.Moderate ((fourPanel (hz j)).pull (p.comp (f.comp g))).P :=
    Coefficients.Moderate.pull (fourPanel_moderate (hz j)) (p.comp (f.comp g))
  obtain ⟨z, eq, tests⟩ := shared_tests (D := D) (m := n) (n := FI.of (Fin 2)) curve logs moderate
  exact ⟨K, D, frac, g, inlet, unit, mark, eval, curve, z, abelian, eq, tests⟩

/-- Specialization to the full standard presentation on the same Hall. -/
theorem joint_sector_tests (A : AbelianPanel.Standard E Z a L)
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
            (∀ j, ∃ (w d : Fin 2 → ℤ) (ω : Form curve.i (Fin 2)) (k : ℕ),
              (logs j).system = companion curve.system (i := FI.of (Fin 2))
                ((fourPanel (hz j)).pull q) w d ω k) ∧
            let N : Generators (⟨D, principal.self D⟩ : Subtype (principal D)) :=
              Listed D curve.system (.id D) (fun j => (logs j).system) (fun _ => .id D)
            Nonempty (Tests N) ∧ SharedReturns N curve.system (.id D) :=
  joint_sector_tests_of_relative A.asRelative Y C₀ R m sound growth w d W F hz hi p ak f he hf
    fourA fourY u hu ay

end SectionConjecture.LogBound.SeedBridge
