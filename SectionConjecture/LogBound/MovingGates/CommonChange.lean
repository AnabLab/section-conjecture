import SectionConjecture.LogBound.MovingGates.ChartInputs

/-!
# The substitution at the common centre

Trperiod 982–1013. At the common centre only the independent
increment variables enter the chart series. On the arc these variables
and both axes belong to the right summand.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.MovingGates

open OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds VolumeComparison Puiseux Arith
open MarkedCharts
open CompositeHeights (Airy)

namespace Axes

open scoped Classical

variable {S : Bottom} {W : Coords S} {A B D : Type} (d : Axes B)

/-- Keep the common cusp and σ in the right summand. -/
def right (A : Type) : Axes (A ⊕ B) where
  cusp := Sum.inr d.cusp
  sigma := Sum.inr d.sigma
  ne := fun h => d.ne (Sum.inr.inj h)

variable [Fintype A] [Fintype B] [Fintype D]

theorem inl_free (x : A) : Sum.inl x ∈ (d.right A).free := by simp [mem_free, right]

theorem inr_free (x : B) (h : x ∈ d.free) : Sum.inr x ∈ (d.right A).free := by
  simpa [mem_free, right] using h

variable {d} {I : Type} [Fintype I] {E E' : IntermediateField ℚ qbar}

/-- Comparing with the arc involves exactly the same moved variables. -/
theorem same_moved (u : Inputs (d.right A) E I) (v : Inputs d E' D)
    (f : Increments W I) (g : Increments W D) :
    (u.plug f).moved = (v.plug g).moved := rfl

theorem same_kept (u : Inputs (d.right A) E I) (v : Inputs d E' D)
    (f : Increments W I) (g : Increments W D) (j : W.Var) (_ : j ∉ (u.plug f).moved) :
    (u.plug f).ι j = Sum.inr ((v.plug g).ι j) := by
  cases j <;> rfl

variable (E) (e : B → ℕ+) (δ : D → B) (hd : ∀ i, δ i ∈ d.free)

/-- The arguments at the common centre, in the chosen roots of Δ. -/
def common (hd : ∀ i, δ i ∈ d.free) : Inputs d E D where
  val i := power e (δ i)
  valid i := input_power e (hd i)

theorem common_fits (f : Increments W D) (M : MarkedChart S) (w : Ink W.Var)
    (hc : e d.cusp = M.e) (hs : e d.sigma = 1)
    (C b : Airy qbar) (n : ℕ) (T : Option Nat.Primes → Finset B)
    (hT : ∀ l i, δ i ∉ T l)
    (hf : ∀ v : Emb qbar, ∀ j ∈ moved W, ∀ a ∈ (f.val j).support,
      v.abv ((f.val j).coeff a) ≤ Real.exp (C v * ∑ i, (a i : ℝ))) :
    let s := (common E e δ hd).plug f
    s.Fits (rootOrders M W) e none w (s.after D w C b n T) := by
  refine d.change_fits f (common E e δ hd).subst rfl (Finset.Subset.refl _) M w C b n T e
    hc hs hf fun i => Or.inl ⟨δ i, hd i, fun l => hT l i, ?_⟩
  rw [rename_refl]
  rfl

namespace Inputs

variable {J : Type} [Fintype J] {r : Axes J} {E}
  (u : Inputs r E I) (f : Increments W I)
  (w : Ink W.Var) (C b : Airy qbar) (n : ℕ) (T : Option Nat.Primes → Finset J)

/-- The two additional zero-slope conditions for the storage theorem. -/
theorem plug_zero (ht : ∀ p, T p ⊆ r.free) :
    (∀ v : Emb qbar, ∀ j ∈ T v.base, ((u.plug f).after I w C b n T).h v j = 0) ∧
      ∀ p, (u.plug f).ι none ∉ T p := by
  refine ⟨(u.plug f).after_zero I w C b n T ht, fun p h => ?_⟩
  exact ((r.mem_free _).mp (ht p h)).1 rfl

end Inputs
end Axes
end SectionConjecture.LogBound.MovingGates
