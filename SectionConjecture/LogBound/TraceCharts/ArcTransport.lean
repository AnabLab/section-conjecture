import SectionConjecture.LogBound.MovingGates.ArcChange
import SectionConjecture.LogBound.TraceCharts.TransportReading
import SectionConjecture.LogBound.MarkedCharts.MixedNF

/-!
# Price of the corrected tape in the coordinates of the sample

Trperiod 982–1013 and trmean 316–323. Use the same coefficient map
as in `read_origins`. The numerator estimate already holds above every
embedding, and the scaling factors and integration denominators are
rational. Thus the time price and the zero at the designated prime
are unchanged.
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


variable {S : Bottom} {W : Coords S} (g : qbar →+* qbar)

private theorem transported_argument {Z : Type} (s : Subst Z (A ⊕ B) qbar)
    (q : Ink Z) (C : Airy qbar) (T : Option Nat.Primes → Finset (A ⊕ B))
    (i : X) (ht : Sum.inl t ∈ s.new) (hr : Sum.inl (r i) ∈ s.new)
    (he : ∀ l, Sum.inl (r i) ∉ T l) (hp : ∀ l, Sum.inl t ∈ T l → l = some p)
    (hL : 0 ≤ L)
    (hsmall : ∀ o : Emb qbar, o.base = some p → C o + q.s o ≤ c * Real.log p.val) :
    s.Argument (X ⊕ Y) q C (slope p c (U.rate_nonneg D hL) n) n T (Sum.elim eA e)
      (Function.Embedding.refl _) (up g (corrected (Sum.elim eA e) (.inl t) (.inl (r i)) n
        (U.increment w c P y (slot i)))) := by
  have hg := grouped_bound _ (φ ∘ U.d) (U.digits ∘ y) (by positivity : 0 ≤ L + 1)
    U.nonneg (lifted_bound φ (w (slot i)) (P.growth (slot i))) U.bound n
  let a₁ := grouped (lifted φ (w (slot i)) (P.coeff (slot i))) (φ ∘ U.d) (U.digits ∘ y)
  have hnum : Numerators (U.rate D L) n (fun m j => g (a₁ m j)) :=
    fun o m hm hmn j hj => hg (o.comap g) m hm hmn j hj
  have h := Radial.argument p c (U.rate_nonneg D hL) n (X ⊕ Y) q C s T
    (Sum.elim eA e) (Function.Embedding.refl _) (.inl t) (.inl (r i)) hnum ht hr he hp hsmall
  rw [rename_refl] at h
  rw [U.increment_eq, corrected, up_sew]
  simp only [map_add, map_sum, map_mul, map_pow, MvPowerSeries.map_X, MvPowerSeries.map_C,
    Radial.coeff, map_div₀, map_natCast] at h ⊢
  exact h

/-- The transported arguments in the lead path fit with exactly the same
costs as the original ones. The increments are already at the new centre. -/
theorem transported_arc_fits (f : Increments W (X ⊕ Y)) (M : MarkedChart S) (q : Ink W.Var)
    (hc : e d.cusp = M.e) (hs : e d.sigma = 1)
    (C : Airy qbar) (T : Option Nat.Primes → Finset (A ⊕ B))
    (hr : ∀ l i, Sum.inl (r i) ∉ T l) (ht : ∀ l, Sum.inl t ∈ T l → l = some p)
    (hδ : ∀ l i, Sum.inr (δ i) ∉ T l) (hL : 0 ≤ L)
    (hsmall : ∀ o : Emb qbar, o.base = some p → C o + q.s o ≤ c * Real.log p.val)
    (hf : ∀ o : Emb qbar, ∀ j ∈ moved W, ∀ a ∈ (f.val j).support,
      o.abv ((f.val j).coeff a) ≤ Real.exp (C o * ∑ i, (a i : ℝ))) :
    let s := ((arc U w c P y E eA e t r n slot δ hE hd).transport g).plug f
    s.Fits (rootOrders M W) (Sum.elim eA e) none q
      (s.after (X ⊕ Y) q C (slope p c (U.rate_nonneg D hL) n) n T) := by
  let u := (arc U w c P y E eA e t r n slot δ hE hd).transport g
  refine (d.right A).change_fits f u.subst rfl (Finset.Subset.refl _) M q C _ n T
    (Sum.elim eA e) hc hs hf ?_
  rintro (i | i)
  · exact transported_argument (Y := Y) U w c P y eA e t r n slot g (u.plug f) q C T i
      (d.inl_free _) (d.inl_free _) (fun l => hr l i) ht hL hsmall
  · refine Or.inl ⟨Sum.inr (δ i), d.inr_free _ (hd i), fun l => hδ l i, ?_⟩
    rw [rename_refl]
    change up g (power (Sum.elim eA e) (.inr (δ i))) = _
    rw [power, up_sew, map_pow, MvPowerSeries.map_X]
    rfl

end Axes
end SectionConjecture.LogBound.MovingGates
