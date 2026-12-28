import SectionConjecture.LogBound.PriceChange.JointFive
import SectionConjecture.LogBound.PriceChange.SeedReference
import SectionConjecture.LogBound.OperandLetters.FinitePlans

/-!
# A common format for the five physical plans

Trcal 153–189 and Proof-PrescribedRows §§1, 3–5, 8. Read the
reference depths from the five flags. The two pairs of menus,
the ancillary expressions and all digit widths are fixed before
the scale. The register estimate counts all amplifier copies.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange.PairPlan

noncomputable section

open Filter OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds VolumeComparison
open OAI.AlgebraicGeometry.ZilberPink.Grid (ScaleCap)
open LeafPlacement LeafTemplates OperandLetters MeasuredFlags

/-- The lengths of the actual reference flags, including repeated levels. -/
def rayDepth (s : ℕ) : Test → ℕ
  | .F => s + 2
  | .V => s + 4
  | .E | .graph | .H => 1

theorem rayDepth_steps {h d : ℕ} (D : DigitBlocks.Diagram h d) (ν : Request h d)
    (arc : ℕ → Flags.Registers) :
    rayDepth D.s .F = (Steps.F D).n ∧ rayDepth D.s .E = (Steps.E D.r).n ∧
    rayDepth D.s .graph = (Steps.graph D.r).n ∧ rayDepth D.s .V = (Steps.V D ν).n ∧
    rayDepth D.s .H = (Steps.H arc).n :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The two menus and the two ancillary forms belonging to one
preparation of the moving and scalar registers. -/
structure Input where
  moving : Menu
  scalar : Menu
  left : ResidueForm
  right : ResidueForm

namespace Input

variable (v : Input) (s time : ℕ) (J : ℝ) (E : ℕ) (β : ℝ)

/-- Widths at scale one, in the order of the paid joint reference. -/
def widths (t : Test) : Unit → List ℝ :=
  jointWidths (FlagMetric.RayCharts.form J (time * ScaleCap.width) (rayDepth s t))
    v.left v.right

/-- One alphabet for the four ordinary references. -/
abbrev Main := PairPlan v.moving v.scalar
  (fun t : Ordinary => v.widths s time J t.val ()) E E β

/-- The H preparation needs just one reference. -/
abbrev Arc := PairPlan v.moving v.scalar (v.widths s time J .H) E E β

end Input

/-- The common bound on a single preparation, before the scale is chosen. -/
structure Bounds {R : Type} {m m' : Menu} {u : R → List ℝ} {E : ℕ} {β : ℝ}
    (p : PairPlan m m' u E E β) (T₀ : ℝ) (N : ℕ) : Prop where
  lower : T₀ ≤ p.T
  temperature : p.T ≤ N
  depth : p.q ≤ N
  size : 8 * (((1 + 2 ^ p.q) * (E + E) : ℕ) + 1 : ℝ) + 2 ≤ N

private theorem eventually_bounds {R : Type} {m m' : Menu} {u : R → List ℝ}
    {E : ℕ} {β T₀ : ℝ} (p : PairPlan m m' u E E β) (ht : T₀ ≤ p.T) :
    ∀ᶠ N : ℕ in atTop, p.Bounds T₀ N := by
  obtain ⟨b, hb⟩ := exists_nat_ge
    (max p.T (8 * (((1 + 2 ^ p.q) * (E + E) : ℕ) + 1 : ℝ) + 2))
  filter_upwards [eventually_ge_atTop b, eventually_ge_atTop p.q] with N hN hq
  have h := max_le_iff.mp (hb.trans (Nat.cast_le.mpr hN))
  exact ⟨ht, h.1, hq, h.2⟩

variable {h d : ℕ} {A : Type}

/-- Retain both plans in the term table and the prescribed multiplicities
in the count table. All three projections are definitional. -/
def prescriptions {u v : Request h d → A → Input} {s time E : ℕ} {J β : ℝ}
    (o : ∀ ν y, (u ν y).Main s time J E β) (a : ∀ ν y, (v ν y).Arc s time J E β)
    (lifts : ℕ+) (copies : ℕ → Request h d → A → ℕ+) : Prescriptions h d A where
  five ν y := five (o ν y) (a ν y)
  lifts := lifts
  copies := copies

/-- Choose both families before the scale. One number controls both
temperatures and depths, the two register dimensions, the letter
counts including the two spare columns, and every score. -/
theorem exists_family [Fintype A] (u v : Request h d → A → Input)
    (s time : ℕ) (J : ℝ) (E : ℕ) (T₀ : ℝ) {β : ℝ} (hβ : 0 < β)
    (lifts : ℕ+) (copies : ℕ → Request h d → A → ℕ+) :
    ∃ (o : ∀ ν y, (u ν y).Main s time J E β) (a : ∀ ν y, (v ν y).Arc s time J E β)
      (N : ℕ),
      let P := prescriptions o a lifts copies
      P.limit + 2 ≤ N ∧
      (∀ ν y, (o ν y).Bounds T₀ N ∧ (a ν y).Bounds T₀ N) ∧
      ∀ ν y t, let D := (P.five ν y).reading t
        (D.pair.letters : ℝ) + 2 ≤ N ∧ D.pair.scoreBound ≤ N := by
  have main (ν : Request h d) (y : A) : ∃ p : (u ν y).Main s time J E β, T₀ ≤ p.T :=
    exists_plan _ _ _ (fun _ => jointWidths_nonneg _ _ _ ()) ⟨.F, by decide⟩ T₀ E E hβ
  have arc (ν : Request h d) (y : A) : ∃ p : (v ν y).Arc s time J E β, T₀ ≤ p.T :=
    exists_plan _ _ _ (jointWidths_nonneg _ _ _) () T₀ E E hβ
  choose o ho using main
  choose a ha using arc
  let P := prescriptions o a lifts copies
  obtain ⟨M, hM⟩ := P.score_bound
  obtain ⟨b, hb⟩ := exists_nat_ge M
  have h : ∀ᶠ N : ℕ in atTop, ∀ ν y, (o ν y).Bounds T₀ N ∧ (a ν y).Bounds T₀ N :=
    eventually_all.mpr fun ν => eventually_all.mpr fun y =>
      (eventually_bounds _ (ho ν y)).and (eventually_bounds _ (ha ν y))
  obtain ⟨N, hN, hl, hs⟩ := (h.and ((eventually_ge_atTop (P.limit + 2)).and
    (eventually_ge_atTop b))).exists
  refine ⟨o, a, N, hl, hN, fun ν y t => ⟨?_, (hM ν y t).trans (hb.trans (Nat.cast_le.mpr hs))⟩⟩
  exact_mod_cast (Nat.add_le_add_right (P.letters_le ν y t) 2).trans hl

end
end SectionConjecture.LogBound.PriceChange.PairPlan
