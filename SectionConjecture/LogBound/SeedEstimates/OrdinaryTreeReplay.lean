import SectionConjecture.LogBound.SeedEstimates.OrdinaryTree
import SectionConjecture.LogBound.SeedEstimates.TreeReadings

/-!
# Evaluating the ordinary tree at a stage

For #2721, doubt 3 of #3672 (`trperiod.tex` 1145–1155 and `trmark.tex` 7–18, 49–58, 95–111).

Fix the tree before the world. At a stage the producer supplies an `Evaluation` of the
same tree. It gives the actual fuel objects, matrices and gauges of a Laurent construction,
in the prescribed ordinary frames. The relation `realizes` identifies the evaluation of each
ordinary input system and can depend on the stage. The producer must supply this relation
and prove it at the leaves. The combinatorics alone do not identify geometric evaluations.

* `Evaluation.node` tags these objects with their positions in the whole tree.
* `Evaluation.root_eq` computes the frame index of the output. `standardSums` transfers
  the finitely many sum indices of the fixed tree before any stage data are chosen.
* `Evaluation.FrameLaws` collects the additional Betti tests on the actual circles.
  `Evaluation.framed` then gives the indexed derivation at `T.recipe.map ev.node`.

The data still to be constructed include compatible evaluations of the fixed geometric
arrows, the Betti tests at displaced centres and the leaf pages and their readings in the
specified frames. The existential framing in `ThermalInput` alone does not identify the
frame of a leaf reading. A leaf page using `Reads.reset` must include its hot register.
The hot blocks for explicit `reframe` vertices are additional blocks of the tree.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.OrdinaryTree

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink Availability
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Nonstandard Grid PadCalculus Transport Wire Wire.Register ValuedLattice
open FlagInterpolation hiding ht Maps
open scoped LaurentSeries

universe u v w z

variable {System : Type u}

/-- The internal sum operation agrees with the prescribed sums at all vertices of the tree. -/
def StandardSums [M : World] : OrdinaryTree System → Prop
  | .fuel _ _ => True
  | .plus r s =>
    r.StandardSums ∧ s.StandardSums ∧ Ix.sum ☆r.root ☆s.root = ☆((r.plus s).root)
  | .map r _ | .comap _ r | .reframe _ r => r.StandardSums

/-- Only the ordinary tree is needed to transfer the sum frame indices. -/
theorem standardSums (T : OrdinaryTree System) : ∀ᵂ M, T.StandardSums := by
  induction T with
  | fuel => eventually M => exact True.intro
  | plus r s hr hs =>
    eventually M =>
    refine ⟨‡hr, ‡hs, ?_⟩
    unfold Ix.sum
    transfer
    rfl
  | map _ _ h | comap _ _ h | reframe _ _ h => exact h

section Stage

variable [M : World] [Arith M] [BandRules M] [AutWorld M] {S : Transport.Scale}
  [Tangent.Current]

/-- The producer's relation between an ordinary input system and a framed object at this stage. -/
abbrev Realizes (S : Transport.Scale) (System : Type u) :=
  System → ∀ {i : Type} [Fintype i] [DecidableEq i] [_frame : FrameIx i],
    ComparisonFamily S.diagram i → ModuleFlag S.K⸨X⸩ i → (S.Pick → GL i (★ℝ)) → Prop

/-- A stage evaluation of the ordinary construction, with the data and conditions of
`LReal` at the indicated vertices. It contains no recipe or circle measurements. The dummy
tag at a leaf will be replaced by the occurrence in the whole tree. -/
inductive Evaluation (realizes : Realizes S System) : OrdinaryTree System →
    {i : Type} → [Fintype i] → [DecidableEq i] → [_frame : FrameIx i] →
    ComparisonFamily S.diagram i → ModuleFlag S.K⸨X⸩ i → (S.Pick → GL i (★ℝ)) → Type (max u 1)
  | fuel {n : FI} {s : System} (ν : FuelNode S Unit) (valid : ν.Genuine)
      (system : realizes s ν.Y ν.G ν.E) (index : ixOf ν.J = ☆n) :
      Evaluation realizes (.fuel n s) ν.Y ν.G ν.E
  | plus {r s : OrdinaryTree System}
      {i : Type} [Fintype i] [DecidableEq i] [FrameIx i]
      {j : Type} [Fintype j] [DecidableEq j] [FrameIx j]
      {X : ComparisonFamily S.diagram i} {Y : ComparisonFamily S.diagram j}
      {F : ModuleFlag S.K⸨X⸩ i} {G : ModuleFlag S.K⸨X⸩ j}
      {D : S.Pick → GL i (★ℝ)} {E : S.Pick → GL j (★ℝ)}
      (a : Evaluation realizes r X F D) (b : Evaluation realizes s Y G E) :
      Evaluation realizes (.plus r s) (X.sum Y) (F.plus G) (fun t => glSum (D t, E t))
  | map {r : OrdinaryTree System} {n : FI}
      {i : Type} [Fintype i] [DecidableEq i] [FrameIx i]
      {j : Type} [Fintype j] [DecidableEq j] [FrameIx j]
      {X : ComparisonFamily S.diagram i} {Y : ComparisonFamily S.diagram j} {f : Matrix j i S.K}
      {F : ModuleFlag S.K⸨X⸩ i} {D : S.Pick → GL i (★ℝ)} {E : S.Pick → GL j (★ℝ)}
      (a : Evaluation realizes r X F D) (index : ixOf j = ☆n)
      (hf : X.GoodMap Y f) (hs : Function.Surjective f.mulVec)
      (dg : ∀ t, Descend S.dust (D t) (E t) ((X.rat Y f t).map (Rat.castHom (★ℝ)))) :
      Evaluation realizes (.map r n) Y (F.map (castL f)) E
  | comap {r : OrdinaryTree System} {n : FI}
      {i : Type} [Fintype i] [DecidableEq i] [FrameIx i]
      {j : Type} [Fintype j] [DecidableEq j] [FrameIx j]
      {X : ComparisonFamily S.diagram i} {Y : ComparisonFamily S.diagram j} {f : Matrix j i S.K}
      {G : ModuleFlag S.K⸨X⸩ j} {D : S.Pick → GL i (★ℝ)} {E : S.Pick → GL j (★ℝ)}
      (a : Evaluation realizes r Y G E) (index : ixOf i = ☆n)
      (hf : X.GoodMap Y f) (hi : Function.Injective f.mulVec)
      (dg : ∀ t, Inherit S.dust (D t) (E t) ((X.rat Y f t).map (Rat.castHom (★ℝ)))) :
      Evaluation realizes (.comap n r) X (G.comap (castL f)) D
  | reframe {r : OrdinaryTree System} {n : FI}
      {i : Type} [Fintype i] [DecidableEq i] {orig : FrameIx i} [FrameIx i]
      {X : ComparisonFamily S.diagram i} {F : ModuleFlag S.K⸨X⸩ i} {D : S.Pick → GL i (★ℝ)}
      (a : Evaluation realizes r (_frame := orig) X F D) (index : ixOf i = ☆n) :
      Evaluation realizes (.reframe n r) X F D

namespace Evaluation

variable {realizes : Realizes S System} {T : OrdinaryTree System}
  {I : Type} [Fintype I] [DecidableEq I] [FrameIx I]
  {X : ComparisonFamily S.diagram I} {F : ModuleFlag S.K⸨X⸩ I} {D : S.Pick → GL I (★ℝ)}

/-- At the underlying Laurent node one can already use the horizontal realization
results before establishing any of the circle tests. -/
theorem toLReal (ev : Evaluation realizes T X F D) : (mill S).LReal X F D := by
  induction ev with
  | fuel ν h _ _ => exact .fuel h
  | plus _ _ hr hs => exact .plus hr hs
  | map _ _ hf hs dg h => exact .map h hf hs dg
  | comap _ _ hf hi dg h => exact .comap h hf hi dg
  | reframe _ _ h => exact h

/-- The root is computed before the stage, including when the last step is a sum. -/
theorem root_eq (ev : Evaluation realizes T X F D) (h : T.StandardSums) :
    ixOf I = ☆T.root := by
  induction ev with
  | fuel _ _ _ index => exact index
  | @plus r s i _ _ _ j _ _ _ _ _ _ _ _ _ _ _ hr hs =>
    change Ix.sum (ixOf i) (ixOf j) = _
    rw [hr h.1, hs h.2.1]
    exact h.2.2
  | map _ index _ _ _ _ | comap _ index _ _ _ _ | reframe _ index _ => exact index

private def leaf (ev : Evaluation realizes T X F D) : T.Code → FuelNode S Unit := by
  induction ev with
  | fuel ν _ _ _ => exact fun _ => ν
  | plus _ _ hr hs => exact Sum.elim hr hs
  | map _ _ _ _ _ h | comap _ _ _ _ _ h | reframe _ _ h => exact h

private def tagged {Tag : Type v} (ev : Evaluation realizes T X F D)
    (tag : T.Code → Tag) (c : T.Code) : FuelNode S Tag :=
  { ev.leaf c with tag := tag c }

/-- The evaluation of each input, tagged by the position in the whole tree. -/
def node (ev : Evaluation realizes T X F D) : T.Code → FuelNode S T.Code := ev.tagged id

/-- Repetition of the same system never collapses two occurrences. -/
theorem node_injective (ev : Evaluation realizes T X F D) : Function.Injective ev.node :=
  fun _ _ e => congrArg FuelNode.tag e

private theorem leaf_spec (ev : Evaluation realizes T X F D) (c : T.Code) :
    let ν := ev.leaf c
    ixOf ν.J = ☆((T.input c).1) ∧ realizes (T.input c).2 ν.Y ν.G ν.E ∧ ν.Genuine := by
  induction ev with
  | fuel ν valid system index => exact ⟨index, system, valid⟩
  | plus _ _ hr hs =>
    cases c with
    | inl x => exact hr x
    | inr x => exact hs x
  | map _ _ _ _ _ h | comap _ _ _ _ _ h | reframe _ _ h => exact h c

/-- The tagged object has the prescribed input system and ordinary frame, and is fuel. -/
theorem node_spec (ev : Evaluation realizes T X F D) (c : T.Code) :
    let ν := ev.node c
    ν.tag = c ∧ ixOf ν.J = ☆((T.input c).1) ∧ realizes (T.input c).2 ν.Y ν.G ν.E ∧
      ν.Genuine :=
  ⟨rfl, ev.leaf_spec c⟩

variable {Ctr : Type z}

/-- The local analytic input on an evaluation. At the leaves and the output of each
subquotient we need a bound uniform in centres and phases. At sums and subquotients
we need the sum or splitting equations on the sampling circles, for the Betti matrices
of the given arrows. A change of framing needs no new analytic hypothesis. -/
def FrameLaws (pk : Ctr → S.Pick) (Φ : NodeFrames S Ctr)
    (ev : Evaluation realizes T X F D) : Prop := by
  induction ev with
  | fuel ν _ _ _ => exact ∃ m, FramedCosts pk Φ ν.Y ν.G ν.E m
  | @plus _ _ _ _ _ _ _ _ _ _ X Y F G D E _ _ hr hs =>
    exact hr ∧ hs ∧
      ∀ (c : Ctr) {β : ★ℝ}, β ∈ Set.Icc S.b₀ S.b₁ → ∀ (u : S.Phase β),
        Φ c (X.sum Y) (F.plus G) (fun t => glSum (D t, E t)) u.s =
          (Φ c X F D u.s).plus (Φ c Y G E u.s)
  | @map _ _ _ _ _ _ _ _ _ _ X Y f F D E _ _ _ _ _ h =>
    exact h ∧
      (∀ (c : Ctr) {β : ★ℝ}, β ∈ Set.Icc S.b₀ S.b₁ → ∀ (u : S.Phase β),
        SplitEpi (Poly (S.puff β)) (Φ c X F D u.s) (Φ c Y (F.map (castL f)) E u.s)
          ((X.rat Y f (pk c)).map (Rat.castHom (★ℂ)))) ∧
      ∃ m, FramedCosts pk Φ Y (F.map (castL f)) E m
  | @comap _ _ _ _ _ _ _ _ _ _ X Y f G D E _ _ _ _ _ h =>
    exact h ∧
      (∀ (c : Ctr) {β : ★ℝ}, β ∈ Set.Icc S.b₀ S.b₁ → ∀ (u : S.Phase β),
        SplitMono (Poly (S.puff β)) (Φ c X (G.comap (castL f)) D u.s) (Φ c Y G E u.s)
          ((X.rat Y f (pk c)).map (Rat.castHom (★ℂ)))) ∧
      ∃ m, FramedCosts pk Φ X (G.comap (castL f)) D m
  | reframe _ _ h => exact h

variable {pk : Ctr → S.Pick} {Φ : NodeFrames S Ctr}

private theorem framed_tagged {Tag : Type v} (ev : Evaluation realizes T X F D)
    (laws : ev.FrameLaws pk Φ) (tag : T.Code → Tag) :
    FramedReal pk Φ (T.compile (ev.tagged tag)) X F D := by
  induction ev with
  | fuel ν valid _ _ => exact .fuel ({ ν with tag := tag () } : FuelNode S Tag) valid laws
  | plus _ _ hr hs =>
    exact .plus (hr laws.1 (tag ∘ Sum.inl)) (hs laws.2.1 (tag ∘ Sum.inr)) laws.2.2
  | map _ index hf hs dg h => exact .map (h laws.1 tag) index hf hs dg laws.2.1 laws.2.2
  | comap _ index hf hi dg h => exact .comap (h laws.1 tag) index hf hi dg laws.2.1 laws.2.2
  | reframe _ index h => exact .reframe (h laws tag) index

/-- The framed derivation for `circleReads_of_framed`, at the recipe of the ordinary
tree evaluated on its actual tagged leaves. -/
theorem framed (ev : Evaluation realizes T X F D) (laws : ev.FrameLaws pk Φ) :
    FramedReal pk Φ (T.recipe.map ev.node) X F D := by
  rw [recipe_map]
  exact ev.framed_tagged laws id

end Evaluation

end Stage

open Schanuel Circuit HodgeBounds MarkedWires Arena DigitWindows

variable [Tangent.Current] {B₀ : Type} {Ib : B₀ → Type} {Rb : B₀ → ℕ → Type}
  {P : Type w} [Core.Fits.{w}]

/-- Choose the ordinary tree and the page families first. Each stage evaluation satisfying
the circle tests then reads the one prescribed page, with the issued order and the actual
width, assuming the input readings in the indicated frames. -/
theorem circleReads (T : OrdinaryTree System) (band : P → Region)
    {sh : T.Code → BlockShape} {A : T.Code → P → PairedData}
    (p : ∀ c π, BlockPage Ib Rb (sh c) (A c π)) :
    ∀ᵂ M, ∀ [BandRules M] [AutWorld M] {S : Transport.Scale}, S.Good →
      ∀ {Ctr : Type z} (pk : Ctr → S.Pick) (Φ : NodeFrames S Ctr)
        {realizes : Realizes S System} {I : Type} [Fintype I] [DecidableEq I] [FrameIx I]
        {X : ComparisonFamily S.diagram I} {F : ModuleFlag S.K⸨X⸩ I} {D : S.Pick → GL I (★ℝ)}
        (ev : Evaluation realizes T X F D), ev.FrameLaws pk Φ →
      FramedTransfer T.recipe band p ev.node pk Φ X F D := by
  eventually M =>
  intro _ _ S h Ctr pk Φ realizes I _ _ _ X F D ev laws
  exact (‡(circleReads_of_framed T.recipe T.root band p)
    h ev.node pk Φ (ev.root_eq (‡T.standardSums)) (ev.framed laws)).2

end

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.OrdinaryTree
