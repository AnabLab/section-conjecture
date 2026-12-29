import SectionConjecture.LogBound.SeedEstimates.PlanStep

/-!
# The nominated reset and the displayed output

Trmark 298–318 and 372–378. The measured column uses the prescribed
change on the active register only. At the displayed root recover
the action of the original page without changing the sampled family.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open OAI.AlgebraicGeometry.ZilberPink Availability
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds
open Nonstandard Grid Wire Wire.Register ValuedLattice MatrixApprox
open DigitWindows (copZ copP)
open scoped Grid

namespace PlanStep

/-- Use a reading of the hot anchor and the reset on the actual seat. -/
theorem leaf (i : FI) :
    ∀ᵂ M, ∀ [BandRules M] {a : ★ Arena} {t : Temp}
      {k β : ★ℝ} {v : ℕ} {N : ℕ → ℕ} {b : RegisterModel (sLog k) a t}
      {d : Measure k β v N b.toValuedLattice} {K : Band}
      {I L : Type} [Fintype I] [DecidableEq I] [FrameIx I]
      (e : i.α ≃ I) {u : iGL ℤ_[2] I} {p : ★(GL i.α ℤ_[2])}
      {f : ★(Matrix i i ℤ_[2])} {d₀ : ★(GL i.α ℤ_[2])}
      {D : GL I (★ℤ_[2])} {x : L → ((K.line I).prod (K.line I)).Register a}
      {T : L → Case I} {G : L → GL I (★ℚ_[2])},
      ☆((⟨⬡(ixOf I), u⟩ : Σ n : FI, GL n.α ℤ_[2]) = ⟨i,p⟩) →
      let s := (Hom.id (K.line I)).prodMap (K.pMap D.val)
      let act : Hom ☆((Band.regionWire K i).prod (Band.regionWire K i))
        ☆((Band.regionWire K i).prod (Band.regionWire K i)) :=
        ☆((AddMonoidHom.id (Band.regionWire K i).W).prodMap (copP K d₀.val))
      let code : ★(((Band.regionWire K i).prod (Band.regionWire K i)).W →
          (Band.regionWire K i).W → Prop) := ☆(((M5.FiniteDiagram.single (Band.regionWire K i)).col
            (C := Band.regionWire K i) (copP K f)).holds)
      SameHom s act → ReadsGraph d K s (asGL ℤ_[2] I u) 1
        (X := ☆((Band.regionWire K i).prod (Band.regionWire K i))) (Y := ☆(Band.regionWire K i))
        ☆(((M5.FiniteDiagram.single (Band.regionWire K i)).col
            (C := Band.regionWire K i) (copP K f)).holds) x T G →
        PlanStep d K e 1 p act ☆(code) x T G := by
  eventually M =>
  intro _ a t k β v N b d K I L _ _ _ e u p f d₀ D x T G hu s act code same read
  refine ⟨?_, s, u, same, hu, ?_⟩
  · unfold Wire.prod Band.line Band.wire
    transfer +merge [hu]
    cases hu
    rfl
  · rw [show inOrder e 1 = 1 from map_one _]
    refine ‡ReadsGraph.identify read ?_
    unfold code
    transfer +merge
    rfl

variable [M : World] [Arith M] [BandRules M] {a : ★ Arena} {t : Temp}
    {k β : ★ℝ} {v : ℕ} {N : ℕ → ℕ} {b : RegisterModel (sLog k) a t}
    {d : Measure k β v N b.toValuedLattice} {K : Band}
    {i : FI} {I L : Type} [Fintype I] [DecidableEq I] [FrameIx I]
    {A X : Wire} {e : i.α ≃ I} {p : ★(GL i.α ℤ_[2])}
    {f : Hom X X} {code : ★(X.W → (Band.regionWire K i).W → Prop)}
    {x : L → A.Register a} {T : L → Case I} {G : L → GL I (★ℚ_[2])}

/-- The displayed root is already in basis one. Recover the action and
the reading together, as required by the fixed-pattern comparison. -/
theorem displayed (step : PlanStep d K e 1 p f code x T G) :
    ∃ (s : Hom A A) (P : GL I (★ℤ_[2])), SameHom s f ∧
      ReadsGraph d K s P 1 (X := X) (Y := ☆(Band.regionWire K i)) ☆(code) x T G := by
  obtain ⟨_, s, u, same, _, read⟩ := step
  refine ⟨s, asGL ℤ_[2] I u, same, ?_⟩
  rwa [show inOrder e 1 = 1 from map_one _] at read

end PlanStep
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
