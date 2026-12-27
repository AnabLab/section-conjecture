import SectionConjecture.LogBound.SeedEstimates.RealizesOn
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.Comparison

/-!
# Joining the plans just before specialization

For #2721, trmark 7–19. Keep the ordered live factors and their original
cuts. Joining plans here combines only their Laurent inputs. Each central
subquotient and any cold targets for clearing denominators are subsequent
operations.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Transport Filter
open scoped LaurentSeries

variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {P : Desk K → Prop}

/-- All live factors of a central construction on the same refinement.
The cut and strictness refer to this specific plan. -/
structure LivePlan (ok : Inputs P) (D : Subtype P) where
  root : MovingSystem D.1.A (EmbeddingReturn D.1)
  factors : List (MovingSystem D.1.A (EmbeddingReturn D.1))
  plan : Plan (fun p : EmbeddingReturn D.1 => D.1.eval p.y) root.n root.shot root.flag
  strict : plan.Strict root.weight
  cut : Cut plan root.weight factors
  still : ∀ p, (root.shot p).N = 0
  allowed : ∀ s ∈ plan.inputs, ok D s

namespace LivePlan

variable {ok : Inputs P} {D : Subtype P}

/-- The last Laurent vertex on one branch. The comparison of a panel
has zero logarithm, regardless of the logarithms below this vertex. -/
def leaf {I : Type} [DecidableEq I] [Fintype I] (X : Panel 2 D.1 I)
    {F : ∀ (L : Type) [Field L], (D.1.A →+* L) → ModuleFlag L⸨X⸩ I}
    (t : Plan (fun p : EmbeddingReturn D.1 => D.1.eval p.y) (FI.of I)
      (fun p => p.shot X) F)
    (W : ModuleFlag ℚ I) (strict : t.Strict W) (a : ∀ s ∈ t.inputs, ok D s) :
    LivePlan ok D where
  root := ⟨FI.of I, fun p => p.shot X, F, W⟩
  factors := [⟨FI.of I, fun p => p.shot X, F, W⟩]
  plan := t
  strict := strict
  cut := .block t W strict
  still _ := rfl
  allowed := a

private theorem weight (s : LivePlan ok D) : WeightAt s.root.shot s.root.weight := by
  have aux {n : FI} {B : EmbeddingReturn D.1 → PointComparison n} {F}
      {t : Plan (fun p : EmbeddingReturn D.1 => D.1.eval p.y) n B F} {W} (h : t.Strict W) :
      WeightAt B W := by
    cases t with
    | fuel => exact h
    | plus | map | comap => exact h.1
  exact aux s.strict

private theorem weight_sum (s t : LivePlan ok D) :
    WeightAt (n := FI.of (s.root.n.α ⊕ t.root.n.α))
      (fun p => (s.root.shot p).sum (t.root.shot p))
      (s.root.weight.plus t.root.weight) := by
  intro p k
  rw [ModuleFlag.scale_plus]
  change _ = sumSub ((s.root.shot p).M.W (-k)) ((t.root.shot p).M.W (-k))
  rw [← weight s p k, ← weight t p k]
  ext v
  exact Iff.rfl

/-- Ordered sum, retaining repeated occurrences of a summand. -/
def join (s t : LivePlan ok D) : LivePlan ok D where
  root := ⟨FI.of (s.root.n.α ⊕ t.root.n.α),
    fun p => (s.root.shot p).sum (t.root.shot p),
    fun L _ φ => (s.root.flag L φ).plus (t.root.flag L φ),
    s.root.weight.plus t.root.weight⟩
  factors := s.factors ++ t.factors
  plan := s.plan.plus t.plan
  strict := ⟨weight_sum s t, _, _, s.strict, t.strict, rfl⟩
  cut := .plus s.cut t.cut
  still p := by
    change fromBlocks (s.root.shot p).N 0 0 (t.root.shot p).N = 0
    rw [s.still p, t.still p]
    ext i j
    cases i <;> cases j <;> rfl
  allowed := by
    intro a ha
    change a ∈ s.plan.inputs ++ t.plan.inputs at ha
    exact (List.mem_append.mp ha).elim (s.allowed a) (t.allowed a)

/-- Read the actual live register in the table. A cold augmentation has
to give a new cut and cannot follow by just relabelling this list. -/
def table (s : LivePlan ok D) {ι : Type} [Finite ι] (π : MvPolynomial ι ℚ →+* D.1.A)
    (onto : Function.Surjective π) : Bare D.1.A (EmbeddingReturn D.1) ι :=
  ⟨π, onto, fun p => D.1.eval p.y, s.plan.inputs, s.plan.arrows,
    s.factors.map (fun t => (t, false)), s.root⟩

theorem exhibits (s : LivePlan ok D) {ι : Type} [Finite ι] (π : MvPolynomial ι ℚ →+* D.1.A)
    (onto : Function.Surjective π) : (s.table π onto).Exhibits s.plan := by
  refine ⟨rfl, rfl, ?_, s.still⟩
  change Cut s.plan s.root.weight ((s.factors.map fun t => (t, false)).map Prod.fst)
  simpa [Function.comp_def] using s.cut

/-- Smoothness over the number field provides a finite presentation
of the same coefficient ring as the live plan. -/
theorem presentation (s : LivePlan ok D) :
    ∃ (r : ℕ) (π : MvPolynomial (Fin r) ℚ →+* D.1.A) (h : Function.Surjective π),
      (s.table π h).Exhibits s.plan := by
  have ht : Algebra.FiniteType ℚ D.1.A :=
    Algebra.FiniteType.trans (S := D.1.E) inferInstance inferInstance
  obtain ⟨r, π, onto⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp ht
  exact ⟨r, π.toRingHom, onto, s.exhibits _ onto⟩

end LivePlan

/-- The live sum also gives the Laurent sum rule. Use the same inputs
and weights on the common desk and the panel sum on those coordinates. -/
theorem Realizes.plus [IsDirectedOrder (Subtype P)] {ok : Inputs P}
    {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
    {X : Object P I} {Y : Object P J} {F G}
    (left : Realizes ok X F) (stable : ok.Stable) (right : Realizes ok Y G) :
    Realizes ok (X.plus Y) (F.plus G) := by
  apply realizes_of_eventually
  filter_upwards [left.eventually stable, right.eventually stable,
    eventually_ge_atTop (X.plus Y).D] with D a b k
  obtain ⟨gf, i, U, s, W, eq, hs, ha⟩ := a
  obtain ⟨gg, j, V, t, T, h, ht, at'⟩ := b
  let r := (LivePlan.leaf (ok := ok) (D := D) (X.atDesk i) s W hs ha).join
    (LivePlan.leaf (ok := ok) (D := D) (Y.atDesk j) t T ht at')
  refine ⟨gf.plus gg, k, fun L _ φ => (U L φ).plus (V L φ), ?_⟩
  have shots : (fun p : EmbeddingReturn D.1 => p.shot ((X.plus Y).atDesk k)) =
      (fun p => (p.shot (X.atDesk i)).sum (p.shot (Y.atDesk j))) := by
    funext p
    rw [X.atDesk_plus Y i j k, p.shot_sum]
  rw [shots]
  exact ⟨r.plan, r.root.weight, congrArg₂ ModuleFlag.plus eq h, r.strict, r.allowed⟩

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
