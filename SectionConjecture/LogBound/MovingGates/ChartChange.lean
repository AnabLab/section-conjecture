import SectionConjecture.LogBound.MovingGates.DisplacementPrice
import SectionConjecture.LogBound.LocalSplitting.TwoCentres

/-!
# Moving just the base coordinates of a marked chart

Trmark 119–141. Both expansions keep the cusp root and σ. The other
coordinates are given by centred chart series in ordinary increments,
which are themselves replaced by powered arguments. Price the composition
before evaluating it at a receiver.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.MovingGates

open OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds VolumeComparison Puiseux Arith
open MarkedCharts
open CompositeHeights (Airy)

open scoped Classical

variable {S : Bottom} {I J : Type} [Fintype I] [Fintype J]
  (W : Coords S)

/-- The two variables that survive the change of chart. -/
structure Axes (J : Type) where
  cusp : J
  sigma : J
  ne : cusp ≠ sigma

namespace Axes

variable (d : Axes J)

def moved : Finset W.Var :=
  Finset.univ.filter fun j => j ≠ none ∧ j ≠ some 0

theorem mem_moved (j : W.Var) : j ∈ moved W ↔ j ≠ none ∧ j ≠ some 0 := by
  simp [moved]

theorem kept {j : W.Var} (h : j ∉ moved W) : j = none ∨ j = some 0 := by
  by_cases h₀ : j = none
  · exact Or.inl h₀
  · exact Or.inr (by_contra fun hj => h ((mem_moved W j).mpr ⟨h₀, hj⟩))

/-- The allowed new variables exclude both axes. -/
def free : Finset J := Finset.univ.filter fun j => j ≠ d.cusp ∧ j ≠ d.sigma

theorem mem_free (j : J) : j ∈ d.free ↔ j ≠ d.cusp ∧ j ≠ d.sigma := by
  simp [free]

/-- The ordinary chart series, before substituting the arguments. -/
structure Increments (I : Type) where
  val : W.Var → Puiseux I qbar
  nonneg : ∀ j ∈ moved W, ∀ a ∈ (val j).support, 0 ≤ a
  zero : ∀ j ∈ moved W, (val j).coeff 0 = 0

variable {W} (f : Increments W I) (y : Subst I J qbar)
  (hy : y.moved = Finset.univ) (hn : y.new ⊆ d.free)

/-- Change the base coordinates and keep the two specified axes. -/
def change (hy : y.moved = Finset.univ) (hn : y.new ⊆ d.free) : Subst W.Var J qbar where
  moved := moved W
  ι j := j.elim d.cusp fun _ => d.sigma
  ι_inj i j hi hj := by
    rcases kept W hi with rfl | rfl <;> rcases kept W hj with rfl | rfl <;>
      simp [d.ne, Ne.symm d.ne]
  new := d.free
  new_ι j hj := by
    rcases kept W hj with rfl | rfl <;> simp [free]
  U j := y.run (f.val j)
  U_supp j hj a ha := by
    refine ⟨LocalSplitting.run_support_nonneg y (f.nonneg j hj) a ha, ?_, ?_⟩
    · rintro rfl
      exact (HahnSeries.mem_support _ _ |>.mp ha)
        ((LocalSplitting.coeff_run_zero y _).trans (f.zero j hj))
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (HahnSeries.SummableFamily.support_hsum_subset ha)
      obtain ⟨-, -, c, hc, rfl⟩ := y.support_term hi
      rw [y.rename_eq_zero (fun j hj => absurd (hy ▸ Finset.mem_univ j : j ∈ y.moved) hj),
        zero_add]
      exact fun x hx => (y.heavy_prodU i c hc).2.1 _ fun h => hx (hn h)

theorem change_field (E : IntermediateField ℚ qbar)
    (hf : ∀ j ∈ moved W, ∀ i, (f.val j).coeff i ∈ E)
    (hu : ∀ j ∈ y.moved, ∀ i, (y.U j).coeff i ∈ E) :
    ∀ j ∈ (d.change f y hy hn).moved, ∀ i, ((d.change f y hy hn).U j).coeff i ∈ E :=
  fun j hj => y.coeff_run_mem E.toSubring (hf j hj) hu

theorem change_fits (M : MarkedChart S) (w : Ink W.Var) (C B : Airy qbar)
    (n : ℕ) (T : Option Nat.Primes → Finset J) (e : J → ℕ+)
    (hc : e d.cusp = M.e) (hs : e d.sigma = 1)
    (hf : ∀ v : Emb qbar, ∀ j ∈ moved W, ∀ a ∈ (f.val j).support,
      v.abv ((f.val j).coeff a) ≤ Real.exp (C v * ∑ i, (a i : ℝ)))
    (ha : ∀ i, (d.change f y hy hn).Argument I w C B n T e (Function.Embedding.refl J) (y.U i)) :
    (d.change f y hy hn).Fits (rootOrders M W) e none w
      ((d.change f y hy hn).after I w C B n T) := by
  refine Subst.fits_after I w C B n _ T e (Function.Embedding.refl J) y hy
    (fun h => ((mem_moved W _).mp h).1 rfl) ?_ ?_ f.val (fun _ _ => rfl)
    f.nonneg f.zero hf ha
  · intro j hj
    rcases kept W hj with rfl | rfl
    · exact hc
    · exact hs
  · rintro (_ | j) hj
    · exact absurd rfl ((mem_moved W _).mp hj).1
    · rfl

end Axes
end SectionConjecture.LogBound.MovingGates
