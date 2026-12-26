import SectionConjecture.LogBound.MovingGates.ChartIncrement
import SectionConjecture.LogBound.MovingGates.CommonChange

/-!
# The substitution at the arc centre

Trperiod 982–1013 and trmark 119–141. The left summand of the output
indexes the roots of time and of the errors. The right summand is exactly
the common chart. All designated coordinates of the arc use the same
truncation and targets.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.MovingGates

open OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds VolumeComparison Puiseux Arith
open MarkedCharts
open CompositeHeights (Airy)

namespace Axes

open Radial Ground
open scoped Classical

variable {F V D : Type} [Field F] {φ : F →+* qbar}
  {v : Emb qbar} {p : Nat.Primes} {b : ℕ} (U : Rule φ v p b)
  [Fintype D] {a : ℕ} {H L : ℝ}
  (w : V → ℕ) (c : ℕ) (P : Chart φ V D a H L) (y : D → Small φ v U.t b)
  {A B X Y : Type} [Fintype A] [Fintype B] [Fintype X] [Fintype Y]
  {d : Axes B} (E : IntermediateField ℚ qbar) (hE : ∀ x, φ x ∈ E)
  (eA : A → ℕ+) (e : B → ℕ+) (t : A) (r : X → A) (n : ℕ) (slot : X → V)
  (δ : Y → B) (hd : ∀ i, δ i ∈ d.free)

/-- Feed the corrected designated slots and the powered common increments
into the chart series at the origin. -/
def arc (hE : ∀ x, φ x ∈ E) (hd : ∀ i, δ i ∈ d.free) :
    Inputs (d.right A) E (X ⊕ Y) where
  val := Sum.elim
    (fun i => corrected (Sum.elim eA e) (Sum.inl t) (Sum.inl (r i)) n
      (U.increment w c P y (slot i)))
    (fun i => power (Sum.elim eA e) (Sum.inr (δ i)))
  valid := by
    rintro (i | i)
    · exact U.input w c P y _ _ _ _ hE (d.inl_free t) (d.inl_free (r i)) (slot i)
    · exact input_power _ (d.inr_free _ (hd i))

variable {S : Bottom} {W : Coords S}

/-- Only the time root can have zero slope among the arguments actually
used on the arc, and only at p. All other new coordinates may be reserved
for other parts of the calculation. -/
theorem arc_fits (f : Increments W (X ⊕ Y)) (M : MarkedChart S) (q : Ink W.Var)
    (hc : e d.cusp = M.e) (hs : e d.sigma = 1)
    (C : Airy qbar) (T : Option Nat.Primes → Finset (A ⊕ B))
    (hr : ∀ l i, Sum.inl (r i) ∉ T l) (ht : ∀ l, Sum.inl t ∈ T l → l = some p)
    (hδ : ∀ l i, Sum.inr (δ i) ∉ T l) (hL : 0 ≤ L)
    (hsmall : ∀ o : Emb qbar, o.base = some p → C o + q.s o ≤ c * Real.log p.val)
    (hf : ∀ o : Emb qbar, ∀ j ∈ moved W, ∀ a ∈ (f.val j).support,
      o.abv ((f.val j).coeff a) ≤ Real.exp (C o * ∑ i, (a i : ℝ))) :
    let s := (arc U w c P y E eA e t r n slot δ hE hd).plug f
    s.Fits (rootOrders M W) (Sum.elim eA e) none q
      (s.after (X ⊕ Y) q C (slope p c (U.rate_nonneg D hL) n) n T) := by
  let u := arc U w c P y E eA e t r n slot δ hE hd
  refine (d.right A).change_fits f u.subst rfl (Finset.Subset.refl _) M q C _ n T
    (Sum.elim eA e) hc hs hf ?_
  rintro (i | i)
  · exact U.argument w c P y (Sum.elim eA e) (Sum.inl t) (Sum.inl (r i)) n
      (X ⊕ Y) (u.plug f) q C T hL (d.inl_free _) (d.inl_free _)
      (fun l => hr l i) ht hsmall (slot i)
  · refine Or.inl ⟨Sum.inr (δ i), d.inr_free _ (hd i), fun l => hδ l i, ?_⟩
    rw [rename_refl]
    rfl

end Axes
end SectionConjecture.LogBound.MovingGates
