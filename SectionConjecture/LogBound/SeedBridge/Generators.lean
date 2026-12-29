import SectionConjecture.LogBound.AbelianPanel.RelativeData
import SectionConjecture.LogBound.SeedBridge.OneOpen
import SectionConjecture.LogBound.SeedBridge.Shared
import SectionConjecture.LogBound.SeedBridge.RelativePull

/-!
# One open for the anchored curve panel and the Kummer generators

The curve panel is anchored after the finite level cover. The Kummer
anchors are available before the cover. A product of two nonzero elements
on the cover gives the common localization. Use the three comparison maps
to realize the abelian box in the coordinates of the full quotient.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedBridge

open AlgebraicGeometry OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems
open FlagInterpolation Cell Module OAI.AlgebraicGeometry.ZilberPink
open FlagGeneration FlagRealization Jacobi.PeriodGeneration PlaneAnchor KummerPanel

variable [Tangent.Current] {H S J : Hall}

variable {G : AGp (Sp S.E)} {E : G.VecExt} {Z : E.total.pt (Sp.pt (algebraMap S.E S.A))}
    {ι : Type} [Fintype ι] [DecidableEq ι] {a : Basis ι ℚ ((single G.alg).HB (AbelianPanel.base S) ℚ 1)}
    {L : C(S.Mark, E.total.Lie (AbelianPanel.base S))}
    {n : FI} {c r : Type} [DecidableEq c] [Fintype c] [DecidableEq r] [Fintype r]

/-- Invert one element on the common level cover. Every further pass
inverting it supports the original curve quotient and abelian frame in
the same coordinates, together with all the rescaled logarithms. -/
theorem joint_open_of_relative (A : AbelianPanel.RelativeData S ι)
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
    ∃ b : J.A, b ≠ 0 ∧ ∀ (K : Hall) (g : Pass K J), IsUnit (g.ψ b) →
      NativePair (j := n) (n := FI.of (Unit ⊕ ι)) (Y.pull (f.comp g)) (A.P.pull (f.comp g))
        AbelianPanel.relativeWeight (AbelianPanel.relativeGrade A.support) ∧
      ∀ j, NativePanel (n := FI.of (Fin 2)) ((fourPanel (hz j)).pull (p.comp (f.comp g))) := by
  obtain ⟨b₁, hb₁, h₁⟩ := native_of_panel (n := n) (Y.pull f) (sound.pull f)
    (Coefficients.Moderate.pull growth f) fourY w d
    (fun s => W (f.lift s)) (fun s => F (f.lift s)) u hu ay
  obtain ⟨b₂, hb₂, h₂⟩ := kummer_on_cover hz hi p ak f he hf
  refine ⟨b₁ * b₂, mul_ne_zero hb₁ hb₂, fun K g hg => ?_⟩
  rw [map_mul, IsUnit.mul_iff] at hg
  refine ⟨?_, fun j => h₂ K g hg.2 j⟩
  refine native_pair (i := FI.of c) (j := n) (k := FI.of r) (n := FI.of (Unit ⊕ ι))
    (m.pull (f.comp g)) ?_
    (A.sound.pull _) (Coefficients.Moderate.pull A.regular _) ?_ _ _
    (fun s => A.weight ((f.comp g).lift s)) (fun s => A.filtration ((f.comp g).lift s))
  · rw [Panel.pull_comp]
    exact h₁ K g hg.1
  · rw [Panel.pull_comp]
    exact fourA.pull g

/-- Specialization to the full standard presentation on the same Hall. -/
theorem joint_open (A : AbelianPanel.Standard E Z a L)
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
    ∃ b : J.A, b ≠ 0 ∧ ∀ (K : Hall) (g : Pass K J), IsUnit (g.ψ b) →
      NativePair (j := n) (n := FI.of (Unit ⊕ ι)) (Y.pull (f.comp g)) (A.F.P.pull (f.comp g))
        AbelianPanel.relativeWeight (AbelianPanel.relativeGrade A.support) ∧
      ∀ j, NativePanel (n := FI.of (Fin 2)) ((fourPanel (hz j)).pull (p.comp (f.comp g))) :=
  joint_open_of_relative A.asRelative Y C₀ R m sound growth w d W F hz hi p ak f he hf
    fourA fourY u hu ay

end SectionConjecture.LogBound.SeedBridge
