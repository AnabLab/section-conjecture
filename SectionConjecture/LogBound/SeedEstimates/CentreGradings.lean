import SectionConjecture.LogBound.SeedEstimates.ArrowOrder
import SectionConjecture.LogBound.SeedEstimates.CentreArrow
import SectionConjecture.LogBound.SeedEstimates.CentreMeasure

/-!
# One displaced grading at each vertex of the ordinary plan

For #2721 and #3672, trcal 113–131. At a centre we use one displaced mark
for the whole tree. The rational matrices and their order still come from the
original evaluation. No comparison of the sizes at different marks is needed.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Nonstandard Grid Transport OrdinaryTree
open scoped LaurentSeries

universe v

variable {R P : Type} [CommRing R] {φ : P → R →+* ℂ}
    {m n : FI} {B : P → PointComparison m} {C : P → PointComparison n}
    {F : ∀ (K : Type) [Field K], (R →+* K) → ModuleFlag K⸨X⸩ m}
    {G : ∀ (K : Type) [Field K], (R →+* K) → ModuleFlag K⸨X⸩ n}

/-- Read the prescribed point comparison in precisely this internal frame. -/
def GradingAt [M : World] [Arith M] (B : P → PointComparison m) (y : ★P)
    {I : Type} [Fintype I] [DecidableEq I] [FrameIx I] (H : GL I (★ℂ)) : Prop :=
  ∃ b : internalDiagram I,
    ☆((⟨⬡(ixOf I), ⬡b⟩ : Σ k : FI, PointComparison k) = ⟨m, B ⬡y⟩) ∧
    H = asGL ℂ I ✧((⬡b).H)

private theorem grading_exists (B : P → PointComparison m) :
    ∀ᵂ M, ∀ [IndexWorld M] {I : Type} [Fintype I] [DecidableEq I] [FrameIx I],
      ixOf I = ☆m → ∀ y : ★P, ∃ H : GL I (★ℂ), GradingAt B y H := by
  eventually M =>
  intro _ I _ _ _ h y
  have ex : ∃ b : internalDiagram I,
      ☆((⟨⬡(ixOf I), ⬡b⟩ : Σ k : FI, PointComparison k) = ⟨m, B ⬡y⟩) := by
    transfer +merge [h]
    subst_vars
    exact ⟨_, rfl⟩
  obtain ⟨b, hb⟩ := ex
  exact ⟨_, b, hb, rfl⟩

private theorem grading_sum (B : P → PointComparison m) (C : P → PointComparison n) :
    ∀ᵂ M, ∀ [IndexWorld M] {I J : Type} [Fintype I] [DecidableEq I] [FrameIx I]
      [Fintype J] [DecidableEq J] [FrameIx J] (y : ★P) (H : GL I (★ℂ)) (K : GL J (★ℂ)),
      GradingAt B y H → GradingAt C y K →
      GradingAt (m := FI.of (m.α ⊕ n.α)) (fun p => (B p).sum (C p)) y (glSum (H, K)) := by
  eventually M =>
  rintro _ I J _ _ _ _ _ _ y H K ⟨b, hb, rfl⟩ ⟨c, hc, rfl⟩
  refine ⟨✧((⬡b).sum ⬡c), ?_, ?_⟩
  · transfer +merge [hb, hc]
    cases hb
    cases hc
    rfl
  · lin_transfer
    exact (PointComparison.H_sum ..).symm

section

variable [M : World] [Arith M] [BandRules M] [AutWorld M] {S : Transport.Scale}
    {Ctr : Type v} {I : Type} [fi : Fintype I] [de : DecidableEq I]

/-- Only the index of the node at this address is queried. -/
private def atFrame (h : Ctr → GL I (★ℂ)) : CentreMatrix S Ctr := by
  classical
  intro c J f e _
  by_cases eq : I = J
  · subst J
    have hf := Subsingleton.elim fi f
    have he := Subsingleton.elim de e
    cases hf
    cases he
    exact h c
  · exact 1

private theorem atFrame_eq (h : Ctr → GL I (★ℂ)) (c : Ctr)
    (X : ComparisonFamily S.diagram I) : atFrame h c X = h c := by
  simp [atFrame]

end

/-- The grading in the given index is forced. In particular a separately
constructed landing matrix need only be checked against this comparison. -/
theorem GradingAt.unique (B : P → PointComparison m) :
    ∀ᵂ M, ∀ [IndexWorld M] {I : Type} [Fintype I] [DecidableEq I] [FrameIx I]
      (y : ★P) {H K : GL I (★ℂ)}, GradingAt B y H → GradingAt B y K → H = K := by
  eventually M =>
  rintro _ I _ _ _ y H K ⟨b, hb, rfl⟩ ⟨c, hc, rfl⟩
  have eq : b = c := by
    transfer +merge [hb, hc]
    exact eq_of_heq (Sigma.mk.inj (hb.trans hc.symm)).2
  rw [eq]


variable [Tangent.Current]

/-- A single assignment, before the choice of reference picks. Its root and
every individual occurrence read the specified comparison at the same mark. -/
def Plan.hasCentreGradings (d : Plan φ m B F) : Prop :=
  ∀ᵂ M, ∀ [IndexWorld M] [BandRules M] [AutWorld M]
    {S : Transport.Scale} {s : Stage R P S}
    {I : Type} [Fintype I] [DecidableEq I] [FrameIx I]
    {X : ComparisonFamily S.diagram I} {A : ModuleFlag S.K⸨X⸩ I} {D : S.Pick → GL I (★ℝ)}
    (ev : Evaluation s.realizes d.tree X A D) {Ctr : Type v} (y : Ctr → ★P),
    List.Forall₂ s.sameArrow d.arrows (evaluatedArrows ev) →
    ∃ Z : d.tree.CentreMatrices S Ctr, (∀ pk, ev.CentreEdges pk Z) ∧
      (∀ c, GradingAt B (y c) (Z d.tree.top c X)) ∧
      ∀ (r : d.tree.Code) (c : Ctr),
        GradingAt (d.tree.input r).2.shot (y c) (Z (d.tree.leafVertex r) c (ev.node r).Y)

private theorem Plan.grading_fuel (s₀ : Input R P) :
    (Plan.fuel (φ := φ) s₀).hasCentreGradings.{v} := by
  unfold Plan.hasCentreGradings
  eventually M =>
  intro _ _ _ S s I _ _ _ X A D ev Ctr y _
  cases ev with
  | fuel ν valid system index =>
    choose H hH using fun c => ‡(grading_exists s₀.shot) index (y c)
    refine ⟨fun _ => atFrame H, fun _ => True.intro, ?_, ?_⟩
    · intro c
      change GradingAt s₀.shot (y c) (atFrame H c ν.Y)
      rw [atFrame_eq]
      exact hH c
    · intro r c
      cases r
      change GradingAt s₀.shot (y c) (atFrame H c ν.Y)
      rw [atFrame_eq]
      exact hH c

set_option maxHeartbeats 400000 in
private theorem Plan.grading_plus {a : Plan φ m B F} {b : Plan φ n C G}
    (ha : a.hasCentreGradings.{v}) (hb : b.hasCentreGradings.{v}) :
    (a.plus b).hasCentreGradings.{v} := by
  unfold Plan.hasCentreGradings at *
  eventually M =>
  intro _ _ _ S s I _ _ _ X A D ev Ctr y arrows
  cases ev with
  | @plus _ _ i _ _ _ j _ _ _ X Y F G D E v₀ v₁ =>
    change List.Forall₂ s.sameArrow (a.arrows ++ b.arrows)
      (evaluatedArrows v₀ ++ evaluatedArrows v₁) at arrows
    have len : a.arrows.length = (evaluatedArrows v₀).length := a.arrow_count v₀
    have first := List.forall₂_take_append _ _ _ arrows
    have second := List.forall₂_drop_append _ _ _ arrows
    rw [← len, List.take_left] at first
    rw [← len, List.drop_left] at second
    obtain ⟨L, hl, pl, fl⟩ := ‡ha v₀ y first
    obtain ⟨R, hr, pr, fr⟩ := ‡hb v₁ y second
    let H := fun c => glSum (L a.tree.top c X, R b.tree.top c Y)
    let Z : (a.plus b).tree.CentreMatrices S Ctr :=
      fun v => Option.elim v (atFrame H) (Sum.elim L R)
    refine ⟨Z, fun pk => ⟨hl pk, hr pk, ?_⟩, ?_, ?_⟩
    · intro c
      exact atFrame_eq H c (X.sum Y)
    · intro c
      change GradingAt _ _ (atFrame H c (X.sum Y))
      rw [atFrame_eq]
      exact ‡(grading_sum B C) (y c) _ _ (pl c) (pr c)
    · rintro (r | r) c
      · exact fl r c
      · exact fr r c

variable {f : Arrow R m n} {ag : f.agrees φ B C}

set_option maxHeartbeats 400000 in
private theorem Plan.grading_map {d : Plan φ m B F} {epi : Function.Surjective f.betti.mulVec}
    (child : d.hasCentreGradings.{v}) : (d.map f ag epi).hasCentreGradings.{v} := by
  unfold Plan.hasCentreGradings at *
  eventually M =>
  intro _ _ _ S s I _ _ _ X A D ev Ctr y arrows
  cases ev with
  | @map _ _ i _ _ _ _ _ _ _ Y _ v H E _ a index _ _ _ =>
    let edge : StageArrow S := { I := i, J := I, dr := v, betti := Y.rat X v }
    have ord := last_order (r := s.sameArrow) (a := d.arrows) (c := evaluatedArrows a)
      (x := ⟨m, n, f⟩) (y := edge) arrows
    obtain ⟨L, hl, pl, fl⟩ := ‡child a y ord.1
    choose K hK using fun c => ‡(grading_exists C) index (y c)
    let Z : (d.map f ag epi).tree.CentreMatrices S Ctr := fun r => Option.elim r (atFrame K) L
    refine ⟨Z, fun pk => ⟨hl pk, ?_⟩, ?_, fl⟩
    · intro c
      obtain ⟨b, hb, eb⟩ := pl c
      obtain ⟨t, ht, et⟩ := hK c
      let g := (Y.rat X v (pk c)).map (Rat.castHom (★ℂ))
      change g * (L d.tree.top c Y).val = (atFrame K c X).val * g
      rw [atFrame_eq, eb, et]
      exact ‡(f.stage_centre_square ag) edge ord.2 (y c) b t hb ht (pk c)
    · intro c
      change GradingAt C (y c) (atFrame K c X)
      rw [atFrame_eq]
      exact hK c

set_option maxHeartbeats 400000 in
private theorem Plan.grading_comap {d : Plan φ n C G} {mono : Function.Injective f.betti.mulVec}
    (child : d.hasCentreGradings.{v}) : (d.comap f ag mono).hasCentreGradings.{v} := by
  unfold Plan.hasCentreGradings at *
  eventually M =>
  intro _ _ _ S s I _ _ _ X A D ev Ctr y arrows
  cases ev with
  | @comap _ _ _ _ _ _ j _ _ _ _ Y v H _ E a index _ _ _ =>
    let edge : StageArrow S := { I := I, J := j, dr := v, betti := X.rat Y v }
    have ord := last_order (r := s.sameArrow) (a := d.arrows) (c := evaluatedArrows a)
      (x := ⟨m, n, f⟩) (y := edge) arrows
    obtain ⟨L, hl, pl, fl⟩ := ‡child a y ord.1
    choose K hK using fun c => ‡(grading_exists B) index (y c)
    let Z : (d.comap f ag mono).tree.CentreMatrices S Ctr := fun r => Option.elim r (atFrame K) L
    refine ⟨Z, fun pk => ⟨hl pk, ?_⟩, ?_, fl⟩
    · intro c
      obtain ⟨b, hb, eb⟩ := hK c
      obtain ⟨t, ht, et⟩ := pl c
      let g := (X.rat Y v (pk c)).map (Rat.castHom (★ℂ))
      change g * (atFrame K c X).val = (L d.tree.top c Y).val * g
      rw [atFrame_eq, eb, et]
      exact ‡(f.stage_centre_square ag) edge ord.2 (y c) b t hb ht (pk c)
    · intro c
      change GradingAt B (y c) (atFrame K c X)
      rw [atFrame_eq]
      exact hK c

/-- Every evaluation of this plan with the prescribed list of arrows admits
simultaneous displaced gradings. At a direct sum the two subtrees occupy
disjoint addresses, even when both subtrees are the same plan. -/
theorem Plan.centre_gradings (d : Plan φ m B F) : d.hasCentreGradings.{v} := by
  induction d with
  | fuel s => exact grading_fuel s
  | plus _ _ ha hb => exact grading_plus ha hb
  | map _ _ _ _ ha => exact grading_map ha
  | comap _ _ _ _ ha => exact grading_comap ha

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
