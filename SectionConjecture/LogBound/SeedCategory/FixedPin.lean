import SectionConjecture.LogBound.SeedCategory.Evaluation
import SectionConjecture.LogBound.PlaneAnchor.Joins

/-!
# The three comparison maps in a single fixed presentation

The central and relative panels only need their filtrations in standard
coordinates. Their one-forms are read at the same tangent stage as the
realized panel. No growth or level bound on the intermediate panels enters.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedCategory

open OAI.AlgebraicGeometry.ZilberPink FlagGeneration FlagRealization GeometricDetection
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems FlagInterpolation Groups
open Period Availability Nonstandard Transport PlaneAnchor

/-- The part of a marked presentation needed for an intermediate panel. -/
def Shaped {H : Hall} {I : Type} [DecidableEq I] [Fintype I] (U : Panel 2 H I) : Prop :=
  U.Sound ∧ ∃ w d : I → ℤ, (∀ s p, (U.fiber s).W p = std (-w) (-p)) ∧
    ∀ s, (U.fiber s).F = push (U.P s).val (std d)

theorem Shaped.pull {H J : Hall} {I : Type} [DecidableEq I] [Fintype I] {U : Panel 2 H I}
    (hu : Shaped U) (f : Pass J H) : Shaped (U.pull f) := by
  obtain ⟨s, w, d, W, F⟩ := hu
  exact ⟨s.pull f, w, d, fun j => W (f.lift j), fun j => F (f.lift j)⟩

/-- Keep the actual comparison carrying the realization of the full panel. -/
theorem compatible_pin (X : SystemData) {i : FI} (V : Panel 2 X.X.H i) (w d : i → ℤ)
    (sound : V.Sound) (W : ∀ s p, (V.fiber s).W p = std (-w) (-p))
    (F : ∀ s, (V.fiber s).F = push (V.P s).val (std d)) :
    ∀ᵂ M, ∀ [AutWorld M] [TwoAdic M] [IndexWorld M] [Finite (Ix.E ☆i)]
      {S : Scale} [LocalComparison S.twist] {g : JumpContext S ☆X} {t : Test S ☆X}
      {Ω : RealizationRules S.diagram} {low a} (_ : S.Pick),
      RealizableFamily Ω low a (panelFamily (I := Ix.E ☆i) g t (fixedPanel X V) ✧d ✧w) →
      ∃ B : FilteredComparison S.diagram (Ix.E ☆i),
        CompatiblePanel g t (plain (fixedPanel X V)) B ∧ Ω.PinnedRealization low a B := by
  eventually M =>
  rintro _ _ _ _ S _ g t Ω low a p ⟨_, b, z, A, cur, pin⟩
  let P := panelFamily (I := Ix.E ☆i) g t (fixedPanel X V) ✧d ✧w
  have r : Records P (panelData P b z A) := ⟨_, _, _, cur, rfl⟩
  refine ⟨_, ‡records_compatiblePanel p r (fun q D => ?_), pin⟩
  unfold P panelFamily plain fixedPanel
  transfer +merge
  exact ⟨rfl, rfl, W _, F _, sound.conn _⟩

/-- Register the actual inclusion, quotient and restriction. The resulting
realization has the same low picks and the same cost on the target. -/
theorem span_pin (X : SystemData) (hx : X.X.Good)
    {i j k : FI} {U : Panel 2 X.X.H i} {V : Panel 2 X.X.H j} {W : Panel 2 X.X.H k}
    (m : SpanMaps U V W X.X.V) (hu : Shaped U) (hw : Shaped W) (w d : j → ℤ)
    (sound : V.Sound) (wt : ∀ s p, (V.fiber s).W p = std (-w) (-p))
    (fil : ∀ s, (V.fiber s).F = push (V.P s).val (std d)) :
    ∀ᵂ M, ∀ [AutWorld M] [TwoAdic M] [IndexWorld M]
      {S : Scale} [LocalComparison S.twist] {g : JumpContext S ☆X} {t : Test S ☆X}
      {Ω : RealizationRules S.diagram} {low a} (_ : S.Pick),
      TangentStage S ☆X g.x g.j t →
      RealizableFamily Ω low a (panelFamily (I := Ix.E ☆j) g t (fixedPanel X V) ✧d ✧w) →
      RealizableFamily Ω low a (panelFamily (I := Ix.E ☆X.X.n) g t (fixedPanel X X.X.V)
        ✧(X.X.grade) ✧(X.X.weight)) := by
  obtain ⟨su, wu, du, wu', du'⟩ := hu
  obtain ⟨sw, ww, dw, ww', dw'⟩ := hw
  eventually M =>
  intro _ _ _ S _ g t Ω low a p stage pin
  have := ‡(Ix.finite_fixed i)
  have := ‡(Ix.finite_fixed j)
  have := ‡(Ix.finite_fixed k)
  have := ‡(Ix.finite_fixed X.X.n)
  obtain ⟨B, b, hb⟩ := ‡(compatible_pin X V w d sound wt fil) p pin
  obtain ⟨C₀, _, c⟩ := ‡(compatible_fixed X hx U du wu su wu' du') p stage
  obtain ⟨R, _, r⟩ := ‡(compatible_fixed X hx W dw ww sw ww' dw') p stage
  obtain ⟨E, recE, e⟩ := ‡(compatible_fixed X hx X.X.V X.X.grade X.X.weight
    hx.sound hx.W hx.F) p stage
  obtain ⟨_, _, _, _, h⟩ := ‡pin_at_panels
    (U := fixedPanel X U) (V := fixedPanel X V) (W := fixedPanel X W) (Z := fixedPanel X X.X.V)
    (fixedMap X m.includeC) (fixedMap X m.normalize) (fixedMap X m.restrictA)
    p (‡GeometricDetection.through stage) c b r e
    (‡(fixed_mono X m.monoC)) (‡(read_fixed X hx m.includeC) stage)
    (‡(fixed_epi X m.epi)) (‡(read_fixed X hx m.normalize) stage)
    (‡(fixed_mono X m.monoA)) (‡(read_fixed X hx m.restrictA) stage) hb
  exact ⟨inferInstance, recE.writes h⟩

end SectionConjecture.LogBound.SeedCategory
