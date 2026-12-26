import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.CompatibleMapsResults
import SectionConjecture.LogBound.SeedCategory.InducedFlags
import SectionConjecture.LogBound.SeedCategory.Flexible
import SectionConjecture.LogBound.PlaneAnchor.Joins

/-!
# The three comparison maps in a single fixed presentation

The central panel inherits its filtrations by restriction and the relative
panel by quotient. Read their one-forms at the same tangent stage as the
realized panel. Only the source and target need standard coordinates.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedCategory

open OAI.AlgebraicGeometry.ZilberPink FlagGeneration FlagRealization GeometricDetection
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems FlagInterpolation Groups
open Period Availability Nonstandard Transport PlaneAnchor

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
    (m : SpanMaps U V W X.X.V) (w d : j → ℤ)
    (sound : V.Sound) (wt : ∀ s p, (V.fiber s).W p = std (-w) (-p))
    (fil : ∀ s, (V.fiber s).F = push (V.P s).val (std d)) :
    ∀ᵂ M, ∀ [AutWorld M] [TwoAdic M] [IndexWorld M]
      {S : Scale} [LocalComparison S.twist] {g : JumpContext S ☆X} {t : Test S ☆X}
      {Ω : RealizationRules S.diagram} {low a} (_ : S.Pick),
      TangentStage S ☆X g.x g.j t →
      RealizableFamily Ω low a (panelFamily (I := Ix.E ☆j) g t (fixedPanel X V) ✧d ✧w) →
      RealizableFamily Ω low a (panelFamily (I := Ix.E ☆X.X.n) g t (fixedPanel X X.X.V)
        ✧(X.X.grade) ✧(X.X.weight)) := by
  have := HorizontalClosure.holds
  have su := Panel.Sound.mono m.includeC m.monoC sound
  have sw := Panel.Sound.epi m.normalize m.epi su
  eventually M =>
  intro _ _ _ S _ g t Ω low a p stage pin
  have := ‡(Ix.finite_fixed i)
  have := ‡(Ix.finite_fixed j)
  have := ‡(Ix.finite_fixed k)
  have := ‡(Ix.finite_fixed X.X.n)
  obtain ⟨B, b, hb⟩ := ‡(compatible_pin X V w d sound wt fil) p pin
  have ri := ‡(read_fixed X hx m.includeC) stage
  have rq := ‡(read_fixed X hx m.normalize) stage
  have mi := ‡(fixed_mono X m.monoC)
  have mq := ‡(fixed_epi X m.epi)
  obtain ⟨f, hf⟩ := ‡approve_home (Ix.E ☆i) (Ix.E ☆j) ri.2
  obtain ⟨z, hz⟩ := ‡model ri.1
  obtain ⟨cu, wu⟩ := ‡flags_mono (B := B) (fixedMap X m.includeC) mi hf hz b.acts.flag b.full
  obtain ⟨C₀, c⟩ := ‡(compatible_with_flags X hx U su) _ _ stage cu wu
  obtain ⟨q, hq⟩ := ‡approve_home (Ix.E ☆i) (Ix.E ☆k) rq.2
  obtain ⟨y, hy⟩ := ‡model rq.1
  obtain ⟨cw, ww⟩ := ‡flags_epi (B := C₀) (fixedMap X m.normalize) mq hq hy c.acts.flag c.full
  obtain ⟨R, r⟩ := ‡(compatible_with_flags X hx W sw) _ _ stage cw ww
  obtain ⟨E, recE, e⟩ := ‡(compatible_fixed X hx X.X.V X.X.grade X.X.weight
    hx.sound hx.W hx.F) p stage
  obtain ⟨_, _, _, _, h⟩ := ‡pin_at_panels
    (U := fixedPanel X U) (V := fixedPanel X V) (W := fixedPanel X W) (Z := fixedPanel X X.X.V)
    (fixedMap X m.includeC) (fixedMap X m.normalize) (fixedMap X m.restrictA)
    p (‡GeometricDetection.through stage) c b r e
    mi ri mq rq
    (‡(fixed_mono X m.monoA)) (‡(read_fixed X hx m.restrictA) stage) hb
  exact ⟨inferInstance, recE.writes h⟩

end SectionConjecture.LogBound.SeedCategory
