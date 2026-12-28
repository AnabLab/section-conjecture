import SectionConjecture.LogBound.PlaneAnchor.CombTests
import SectionConjecture.LogBound.PlaneAnchor.Comb
import SectionConjecture.LogBound.PlaneAnchor.ShortSpan
import Mathlib.Data.Set.Finite.List

/-!
# Spanning period tests on all labelled combs

The rows are indexed before any choice of sheets or any closing test.
A word that fails to close contributes the zero row. Its integral need
never be evaluated. For a closing word the row is read on its unique lift.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Comb

open OAI.NumberTheory.Transcendence Geo Betti
open OAI.AlgebraicGeometry.ZilberPink.Coefficients
open Matrix

/-- A starting sheet and a word in the oriented generators. -/
abbrev TestWord (m d : ℕ) :=
  Fin d × {w : List (Fin m × Bool) // w.length ≤ 2 * d - 1}

/-- The finite cover over one punctured line and the cohomology
classes obtained by restricting the marked basis to this cover. -/
structure WordCover (m d : ℕ) (n : Type) where
  B : Type
  E : Type
  [base : TopologicalSpace B]
  [total : TopologicalSpace E]
  [path : PathConnectedSpace B]
  p : E → B
  cover : IsCoveringMap p
  b : B
  sheets : Fin d ≃ {x : E // p x = b}
  γ : Fin m → Path b b
  gen : Subgroup.closure (Set.range (fun i => FundamentalGroup.fromPath
    (Path.Homotopic.Quotient.mk (γ i)))) = ⊤
  c : n → cohom ℂ E 1
  ind : LinearIndependent ℂ c

attribute [instance] WordCover.base WordCover.total WordCover.path

namespace WordCover

variable {m d : ℕ} {n : Type} (D : WordCover m d n)

/-- Both orientations are available on each sheet. -/
def letter (i : Fin m × Bool) : Path D.b D.b :=
  if i.2 then (D.γ i.1).symm else D.γ i.1

/-- A closed lift of the entire word, with the specified starting sheet. -/
def ClosedLift (w : TestWord m d) :=
  {q : Path (D.sheets w.1).val (D.sheets w.1).val //
    ∀ t, D.p (q t) = routeWord D.letter w.2.val t}

/-- All visits use the same row for the same starting sheet and word. -/
def rows : Matrix (TestWord m d) n ℂ := by
  classical
  exact Matrix.of fun w k =>
    if h : Nonempty (D.ClosedLift w) then loopValue (Classical.choice h).val (D.c k) else 0

/-- The measured loop value is independent of the witness of closure. -/
theorem row (w : TestWord m d) (q : D.ClosedLift w) (k : n) :
    D.rows w k = loopValue q.val (D.c k) := by
  classical
  have h : Nonempty (D.ClosedLift w) := ⟨q⟩
  have eq : (Classical.choice h).val = q.val := by
    apply Path.ext
    exact D.cover.eq_of_comp_eq (Classical.choice h).val.continuous q.val.continuous
      (funext fun t => ((Classical.choice h).property t).trans (q.property t).symm)
      0 ((Classical.choice h).val.source.trans q.val.source.symm)
  rw [rows, Matrix.of_apply, dite_eq_left h, eq]

/-- Keep the row of a nonclosing lift as a zero row. -/
theorem inactive (w : TestWord m d) (h : ¬ Nonempty (D.ClosedLift w)) (k : n) :
    D.rows w k = 0 := by
  classical
  rw [rows, Matrix.of_apply, dite_eq_right h]

/-- Closing words of the prescribed length already separate the classes. -/
theorem span [Fintype n] [DecidableEq n] [Fintype (TestWord m d)] :
    ∃ L : Matrix n (TestWord m d) ℂ, L * D.rows = 1 := by
  refine short_span D.cover D.b D.sheets D.letter (fun i => (i.1, !i.2))
    ?_ ?_ D.c D.ind D.rows ?_
  · rintro ⟨i, _ | _⟩ <;> simp [letter]
  · refine top_unique (D.gen.symm.le.trans (Subgroup.closure_mono ?_))
    rintro _ ⟨i, rfl⟩
    exact ⟨(i, false), rfl⟩
  · intro i w hw q hq
    exact ⟨(i, ⟨w, hw⟩), D.row (i, ⟨w, hw⟩) ⟨q, hq⟩⟩

end WordCover

variable {X n : Type} [Fintype n] [DecidableEq n] {m d : ℕ}

/-- The only estimates needed are the periods of closing lifts on
their own parameter sets. In particular no global labelling is chosen. -/
theorem word_trials [SACoord X] [TopologicalSpace X] [SASpace Set.univ X]
    {Δ : X × ℂ → ℂ} {F : X × ℂ × ℂ → ℂ}
    (hΔ : SA Set.univ Δ) (hF : SA Set.univ F)
    (roots : ∀ x, ∃ z : Fin m → ℂ, Function.Injective z ∧
      ∀ a, Δ (x, a) = 0 ↔ ∃ i, z i = a)
    (sheets : ∀ x b, Δ (x, b) ≠ 0 → ∃ y : Fin d → ℂ, Function.Injective y ∧
      ∀ a, F (x, b, a) = 0 ↔ ∃ i, y i = a)
    (g : Growth X) (P : X → GL n ℂ)
    (tests_data : ∀ c : ℝ, 0 < c → c ≤ 1 →
      let T := Subtype (tests m d c Δ F)
      ∃ D : T → WordCover m d n,
        (∀ s t, Joined s t → (D s).rows = (D t).rows) ∧
        ∀ (w : TestWord m d) (k : n),
          ∃ N : ℕ, ∀ (s : T) (q : (D s).ClosedLift w),
            ‖∑ j, loopValue q.val ((D s).c j) * (P s.val.1).val j k‖ ≤
              g.base s.val.1 ^ N) :
    Nonempty (Trials g P) := by
  classical
  obtain ⟨U, c, hc, hc', hu, sep⟩ := directions m
  have onto := tests_onto hc (fun z => by
    obtain ⟨u, h, hz⟩ := sep z
    exact ⟨u, hu u h, hz⟩) roots sheets
  have := SASpace.subtype (tests_sa (n := m) (d := d) c hΔ hF)
  have : Finite {w : List (Fin m × Bool) // w.length ≤ 2 * d - 1} :=
    (List.finite_length_le _ _).to_subtype
  let : Fintype (TestWord m d) := Fintype.ofFinite _
  obtain ⟨D, same, bound⟩ := tests_data c hc hc'
  refine ⟨⟨Subtype (tests m d c Δ F), fun t => t.val.1, onto, TestWord m d,
    fun t => (D t).rows, same,
    fun t => (D t).span, ?_⟩⟩
  intro w k
  obtain ⟨N, hN⟩ := bound w k
  refine ⟨N, fun t => ?_⟩
  change ‖((D t).rows * (P t.val.1).val) w k‖ ≤ g.base t.val.1 ^ N
  rw [Matrix.mul_apply]
  by_cases h : Nonempty ((D t).ClosedLift w)
  · simp only [(D t).row w h.some]
    exact hN t h.some
  · simp only [(D t).inactive w h, zero_mul, Finset.sum_const_zero, norm_zero]
    exact pow_nonneg (g.nonneg _) _

end SectionConjecture.LogBound.PlaneAnchor.Comb
