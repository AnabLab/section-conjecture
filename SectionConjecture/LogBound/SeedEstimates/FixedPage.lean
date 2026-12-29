import SectionConjecture.LogBound.SeedEstimates.FixedInputs
import SectionConjecture.LogBound.SeedEstimates.PageMirror
import SectionConjecture.LogBound.SeedEstimates.TicketPull

/-!
# The anchor action of a ticket fixes all emitted registers

Trmark 298–318 and 372–378. On a fuel page the change is on the first
block and the reset is on the second. At a new vertex the reset is
trivial on its own anchor. Consequently these actions commute throughout
the ordered diagram and at the last cold summand.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration FlagRealization
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Grid DigitWindows M5 OrdinaryTree LeafSeat Transport GeometricTree FrameReset
open scoped LaurentSeries Grid Alphabet

namespace BlockPage

variable {B : Type} {I : B → Type} [∀ b, Fintype (I b)] [∀ b, DecidableEq (I b)]
    {R : B → ℕ → Type} {σ τ : BlockShape} {U V : PairedData}

/-- The inverse change fixes inputs and commutes with every seed reset. -/
def Preserves (p : BlockPage I R σ U) (f : U.W →+ U.W) : Prop :=
  p.FixedInputs f ∧ ∀ d : ∀ b (L : Region), R b L.len → GL (I b) ℤ_[2],
    f.comp (wireChange d p) = (wireChange d p).comp f

theorem Preserves.seed (p : BlockPage I R σ U) : p.Preserves (.id _) :=
  ⟨FixedInputs.id p, fun _ => rfl⟩

theorem Preserves.anchor (hot : Bool) (L : Region) (n : FI) (g : GL n.α (Word L)) :
    (BlockPage.anchor (Ib := I) (Rb := R) hot L n).Preserves (cop g.val) := by
  refine ⟨FixedInputs.anchor hot L n (word_bijective g), fun d => ?_⟩
  rw [wireChange_anchor]
  rfl

theorem Preserves.join {p : BlockPage I R σ U} {q : BlockPage I R τ V}
    {f : U.W →+ U.W} {g : V.W →+ V.W} (u : p.Preserves f) (v : q.Preserves g) :
    (p.join q).Preserves (f.prodMap g) := by
  refine ⟨u.1.join v.1, fun d => ?_⟩
  rw [wireChange_join]
  exact congrArg₂ AddMonoidHom.prodMap (u.2 d) (v.2 d)

end BlockPage

namespace GeometricTree

universe v w

variable {R P : Type} [CommRing R] [Tangent.Current] {φ : P → R →+* ℂ} {i : FI}
    {X : P → PointComparison i}
    {F : ∀ (K : Type) [Field K], (R →+* K) → ModuleFlag K⸨X⸩ i}

/-- Use the actual ordered page throughout the induction. -/
theorem Plan.preserves (p : Plan φ i X F) (L : Region) {Λ : Type v} {data : Λ → PairedData}
    {J : Type} {I : J → FI} {T : J → ℕ → Type} {sh : Λ → BlockShape}
    (pages : ∀ l, BlockPage (cols I) T (sh l) (data l)) (z : p.TicketFrames L)
    (node : p.tree.Code → Λ) (pull : ∀ l, (data (node l)).W →+ (data (node l)).W)
    (h : ∀ l, (pages (node l)).Preserves (pull l)) :
    ((p.tree.compile node).page L pages).Preserves (p.pullAnchors L data z node pull) := by
  induction p with
  | fuel => exact h ()
  | plus a b left right =>
    exact (left z.1 (node ∘ Sum.inl) (fun l => pull (.inl l)) (fun l => h (.inl l))).join
      (right z.2 (node ∘ Sum.inr) (fun l => pull (.inr l)) (fun l => h (.inr l)))
  | @map i j _ _ _ a f hf rank child =>
    exact (child z.1 node pull h).join (BlockPage.Preserves.anchor false L j z.2.1⁻¹)
  | @comap i j _ _ _ a f hf rank child =>
    exact (BlockPage.Preserves.anchor (I := cols I) (R := T) true L i z.2.1⁻¹).join
      (child z.1 node pull h)

namespace Ordinary.DisplayColumns
attribute [local instance] Clarity.holds

/-- Every assignment of the actual seats has the same anchor invariance. -/
theorem ticket_preserves {K : IntermediateField ℚ ℂ} {P : Desk K → Prop}
    {d₀ E : Subtype P} {N : Generators d₀} {B : Tests N}
    {s : LivePlan (admissible d₀ B.selection) E} {h d R : ℕ}
    {F : ModuleFlag K (PeriodFlags.Ix h d R)} {Y : Panel 2 E.1 (PeriodFlags.Ix h d R)}
    {p : CentralPlan (admissible d₀ B.selection) E Y F s} (a : DisplayColumns p)
    {J : Type} {I₀ : J → FI} {R₀ : J → ℕ → Type} {Param : Type w}
    {band : Param → Region} (seats : Allocation a.cold.plan.tree I₀ R₀ band)
    (π : Param) (z : a.TicketDiagram (band π)) :
    (SourceRecipe.page (band π) (fun c => LeafSeat.page (seats c) π)
      (OrdinaryTree.recipe (Plan.tree a.cold.plan))).Preserves (a.ticketPull (band π) z) := by
  refine BlockPage.Preserves.join ?_ (BlockPage.Preserves.anchor false (band π) a.W z.output⁻¹)
  refine s.plan.preserves (band π) (fun c => LeafSeat.page (seats c) π) z.frames id _ ?_
  intro c
  exact (BlockPage.Preserves.anchor (I := cols I₀) (R := R₀) true (band π) _
    (s.plan.openingAt (band π) z.frames c).hot⁻¹).join
      (BlockPage.Preserves.seed ((seats c).seedPage π))

end Ordinary.DisplayColumns
end GeometricTree
end SectionConjecture.LogBound.SeedEstimates.CircleSeed
