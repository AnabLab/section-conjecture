import SectionConjecture.LogBound.SeedBridge.Generators
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection.DetectorBounds

/-!
# Ordinary detector families on the common open

For #2721 and #3672, trperiod 1129–1155. Retain the ordinary detector
families and the specified unit maps of the curve and rescaled Kummer
generators on one localization of the level cover. The original native
realizations on that open are supplied by `joint_open`.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedBridge

open AlgebraicGeometry OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems
open FlagInterpolation Cell Module OAI.AlgebraicGeometry.ZilberPink
open FlagGeneration FlagRealization Jacobi.PeriodGeneration PlaneAnchor KummerPanel

variable [Tangent.Current] {H S J : Hall}

open GeometricDetection GrowthBounds

/-- A designated unit in the detected panel, before choosing a scale.
Both matrices are prescribed. For any good box, the bound is chosen
before the desired width and before the marked return. -/
def WithDetectors {n : FI} (V : Panel 2 S n) (β : Matrix n Unit ℚ) (a : Matrix n Unit S.A) : Prop :=
  DetectorFamily V ∧
  (∃ u : (Panel.tate 2 S 0).Map V, u.Mono ∧ u.β = β ∧ u.dR = a) ∧
  ∀ i, ∀ b : Box (n := n) i V, b.X.Good →
    ∃ (t : GrowthTerm) (k : ℕ), ∀ m, BoundedFamily ⟨i, b.X⟩ m (t.eval m) k

/-- Pull a designated unit through a pass, keeping both matrices. Its
injectivity provides the positive rank needed for the uniform bound. -/
private theorem pulled_with_detectors {n : FI} {V : Panel 2 S n}
    (u : (Panel.tate 2 S 0).Map V) (hu : u.Mono) (g : Pass J S)
    (det : DetectorFamily (V.pull g)) :
    WithDetectors (n := n) (V.pull g) u.β (u.dR.map g.ψ) := by
  have ht : (Panel.tate 2 S 0).pull g = Panel.tate 2 J 0 := by
    simp only [Panel.tate, Panel.pull_powers]
  have unit : ∃ v : ((Panel.tate 2 S 0).pull g).Map (V.pull g),
      v.Mono ∧ v.β = u.β ∧ v.dR = u.dR.map g.ψ :=
    ⟨u.pull g, (Panel.Map.pull_mono u g).2 hu, rfl, rfl⟩
  rw [ht] at unit
  have : Nonempty n := by
    by_contra! h
    exact zero_ne_one (congrFun (hu (a₁ := 0) (a₂ := fun _ => 1) (Subsingleton.elim ..)) ())
  have : HodgeMetric.Rules := HodgeMetric.rules
  exact ⟨det, unit, fun i b hb => bounded_detectors ⟨i, b.X⟩ hb det⟩

variable {G : AGp (Sp S.E)} {E : G.VecExt} {Z : E.total.pt (Sp.pt (algebraMap S.E S.A))}
    {ι : Type} [Fintype ι] [DecidableEq ι] {a : Basis ι ℚ ((single G.alg).HB (AbelianPanel.base S) ℚ 1)}
    {L : C(S.Mark, E.total.Lie (AbelianPanel.base S))}
    {n : FI} {c r : Type} [DecidableEq c] [Fintype c] [DecidableEq r] [Fintype r]

/-- Intersect the native open with the detector opens for the curve and
all the Kummer generators. The Kummer anchors are given before the level
cover, so only the product of their localizing elements is pulled back. -/
theorem joint_detectors_of_relative (A : AbelianPanel.RelativeData S ι)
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
      WithDetectors (n := n) (Y.pull (f.comp g)) u.β (u.dR.map g.ψ) ∧
      ∀ j, let q := p.comp (f.comp g)
           let v := (rescale (hz j)).comp (unitMap (hz j))
           let V := (fourPanel (hz j)).pull q
           NativePanel (n := FI.of (Fin 2)) V ∧
           WithDetectors (n := FI.of (Fin 2)) V v.β (v.dR.map q.ψ) := by
  have : HodgeMetric.Rules := HodgeMetric.rules
  have : LineCohomology.Rules := LineCohomology.rules
  have : CurveDetection.CurveCriterion :=
    CurveDetection.curveCriterion Coefficients.exists_clean Coefficients.exists_legendre
  obtain ⟨b₀,hb₀,h₀⟩ :=
    joint_open_of_relative A Y C₀ R m sound growth w d W F hz hi p ak f he hf fourA fourY u hu ay
  obtain ⟨b₁,hb₁,h₁⟩ := CurveDetection.CurveCriterion.detectorFamily ay
  let := Fintype.ofFinite κ
  choose e ne detect using fun j =>
    CurveDetection.CurveCriterion.detectorFamily
      (anchor_of_epi ((rescale (hz j)).pull p) (rescale_epi (hz j)) (ak j))
  have hprod : ∏ j, e j ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => ne j
  have hb₂ : f.ψ (∏ j, e j) ≠ 0 :=
    (map_ne_zero_iff _ (finite_etale_injective f he hf)).mpr hprod
  refine ⟨b₀ * b₁ * f.ψ (∏ j, e j), mul_ne_zero (mul_ne_zero hb₀ hb₁) hb₂, ?_⟩
  intro K g hg
  rw [map_mul, IsUnit.mul_iff, map_mul, IsUnit.mul_iff] at hg
  obtain ⟨pair,native⟩ := h₀ K g hg.1.1
  refine ⟨pair, ?_, fun j => ⟨native j, ?_⟩⟩
  · rw [Panel.pull_comp]
    exact pulled_with_detectors (n := n) u hu g (h₁ K g hg.1.2)
  · have he' : IsUnit ((f.comp g).ψ (e j)) :=
      isUnit_of_dvd_unit (map_dvd (f.comp g).ψ (Finset.dvd_prod_of_mem e (Finset.mem_univ j))) hg.2
    have det : DetectorFamily ((fourPanel (hz j)).pull (p.comp (f.comp g))) := by
      rw [Panel.pull_comp]
      exact detect j K (f.comp g) he'
    exact pulled_with_detectors (n := FI.of (Fin 2)) ((rescale (hz j)).comp (unitMap (hz j)))
      (fourPanel_unit (hz j)) (p.comp (f.comp g)) det

/-- Specialization to the full standard presentation on the same Hall. -/
theorem joint_detectors (A : AbelianPanel.Standard E Z a L)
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
      WithDetectors (n := n) (Y.pull (f.comp g)) u.β (u.dR.map g.ψ) ∧
      ∀ j, let q := p.comp (f.comp g)
           let v := (rescale (hz j)).comp (unitMap (hz j))
           let V := (fourPanel (hz j)).pull q
           NativePanel (n := FI.of (Fin 2)) V ∧
           WithDetectors (n := FI.of (Fin 2)) V v.β (v.dR.map q.ψ) :=
  joint_detectors_of_relative A.asRelative Y C₀ R m sound growth w d W F hz hi p ak f he hf
    fourA fourY u hu ay

end SectionConjecture.LogBound.SeedBridge
