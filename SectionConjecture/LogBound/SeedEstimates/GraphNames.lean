import SectionConjecture.LogBound.SeedEstimates.ReadGraph

/-!
# The two presentations of the issued graph

Trmark 298–318. A measurement step composes the relations on its
children. The invoice gives the same graph as a single instruction.
Identifying these relations preserves the maps at both ends.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed

open OAI.AlgebraicGeometry.ZilberPink Availability
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds
open Grid Nonstandard ValuedLattice Wire Wire.Register
open DigitWindows (PairedData)
open scoped Alphabet Grid

/-- Replace a presentation by the very same finite instruction on its two named wires. -/
theorem ReadsGraph.identify :
    ∀ᵂ M, ∀ [BandRules M] {a : ★ Arena} {t : Temp} {k β : ★ℝ} {v : ℕ} {N : ℕ → ℕ}
      {b : RegisterModel (sLog k) a t} {d : Measure k β v N b.toValuedLattice} {K : Band}
      {A X Y U V : Wire} {i L : Type} [Fintype i] [DecidableEq i] [FrameIx i]
      {s : Hom A A} {P : GL i (★ℤ_[2])} {g : GL i ℚ}
      {x : L → A.Register a} {T : L → Case i} {G : L → GL i (★ℚ_[2])}
      {r : ★(X.W → Y.W → Prop)} {q : ★(U.W → V.W → Prop)},
      ReadsGraph d K s P g r x T G →
      ☆((⟨⬡X,⬡Y,⬡r⟩ : Σ A B : PairedData, A.W → B.W → Prop) = ⟨⬡U,⬡V,⬡q⟩) →
      ReadsGraph d K s P g q x T G := by
  eventually M =>
  intro _ a t k β v N b d K A X Y U V i L _ _ _ s P g x T G r q read eq
  obtain ⟨R, ⟨h, hr, ehr⟩, p⟩ := read
  refine ⟨R, ⟨h, ?_, ehr⟩, p⟩
  transfer +merge [hr, eq]
  exact hr.trans eq

end SectionConjecture.LogBound.SeedEstimates.CircleSeed
