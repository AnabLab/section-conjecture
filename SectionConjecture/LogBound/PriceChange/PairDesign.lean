import SectionConjecture.LogBound.PriceChange.Heat

/-!
# One design for the moving and scalar product and the reference

Trmean 53–88 and Proof-TemplateProducts §§2, 4–5. Pair occurrences of
the two menus before placing the digit chords. Both trees keep a
leading digit at zero for their unused registers. Simultaneous scaling
of all widths and the temperature preserves the entire design.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds
open LeafPlacement LeafTemplates

/-- The order is that of the moving input followed by the scalar input. -/
def pairSites (k : ℝ) (m m' : Menu) (l : Slot (layout m) × Slot (layout m')) : List ℝ :=
  sites k m l.1 ++ sites k m' l.2

variable {R : Type} {k T C ζ : ℝ} {m m' : Menu} {r : R → List ℝ}

/-- Choose the temperature before adding the leading origin digits. -/
theorem pair_temperature [Finite R] (hk : 0 ≤ k) (m m' : Menu) (r : R → List ℝ)
    (hr : ∀ l, ∀ x ∈ r l, 0 ≤ x) (T₀ : ℝ) :
    ∃ T ≥ T₀, Fits (Sum.elim (pairSites k m m') r) T := by
  apply fits
  rintro (l | l)
  · exact widths_nonneg hk (.tensor (entry m l.1) (entry m' l.2))
  · exact hr l

section Design

variable (h : Fits (Sum.elim (pairSites k m m') r) T)
    (F : SignalTerms.Tree R) (q : ℕ) (hc : 0 < C) (K : ℝ) (hz : 0 < ζ)

/-- Both geodesic trees, with one origin digit per leaf on either side. -/
def pairDesign : OperandLetters.Design where
  I := Slot (layout m) × Slot (layout m')
  J := R
  point := PlacementMean.product (tree (layout m)) (tree (layout m'))
  reference := F
  g l := (Sum.elim (pairSites k m m') r l).length + 1
  θ l := Fin.cons 0 (h.angle l)
  half := by
    intro l j
    cases j using Fin.cases with
    | zero => exact show (0 : ℝ) ≤ 1 / 2 by norm_num
    | succ j => exact h.half l j
  q := q
  C := C
  K := K
  ζ := ζ
  positive := hc
  step := hz

/-- At every occurrence the chord temperatures recover the original list
with one extra origin, including when the list itself is empty. -/
theorem pairDesign_raw (l : (Slot (layout m) × Slot (layout m')) ⊕ R)
    (j : Fin ((Sum.elim (pairSites k m m') r l).length + 1)) :
    ((pairDesign h F q hc K hz).θ l j : ℝ) * T =
      Fin.cons (α := fun _ => ℝ) 0 (Sum.elim (pairSites k m m') r l).get j := by
  cases j using Fin.cases with
  | zero => exact zero_mul T
  | succ j => exact h.raw l j

end Design

theorem pairSites_scale (k : ℝ) (m m' : Menu) (l : Slot (layout m) × Slot (layout m')) :
    pairSites k m m' l = (pairSites 1 m m' l).map (k * ·) := by
  rw [pairSites, pairSites, sites_scale k, sites_scale k, List.map_append]

private theorem lists_scale (k : ℝ) (m m' : Menu) (r : R → List ℝ)
    (l : (Slot (layout m) × Slot (layout m')) ⊕ R) :
    Sum.elim (pairSites k m m') (fun i => (r i).map (k * ·)) l =
      (Sum.elim (pairSites 1 m m') r l).map (k * ·) := by
  cases l with
  | inl i => exact pairSites_scale k m m' i
  | inr => rfl

/-- The same temperature bound in the units of the selected scale. -/
theorem scaled_pair_fits (h : Fits (Sum.elim (pairSites 1 m m') r) T) (hk : 0 < k) :
    Fits (Sum.elim (pairSites k m m') (fun i => (r i).map (k * ·))) (k * T) :=
  fits_scale h hk (lists_scale k m m' r)

private theorem cons_angles {L : Type} {g g' : L → ℕ}
    (a : ∀ l, Fin (g l) → unitInterval) (b : ∀ l, Fin (g' l) → unitInterval)
    (hg : g = g') (h : ∀ l i j, i.val = j.val → a l i = b l j) :
    HEq (fun l => Fin.cons (α := fun _ => unitInterval) 0 (a l))
      (fun l => Fin.cons (α := fun _ => unitInterval) 0 (b l)) := by
  subst g'
  have hab : a = b := funext fun l => funext fun i => h l i i rfl
  rw [hab]

/-- The placement depth, both trees and the padded chord parameters
can all be chosen at unit scale. -/
theorem scaled_pair_design (h : Fits (Sum.elim (pairSites 1 m m') r) T) (hk : 0 < k)
    (F : SignalTerms.Tree R) (q : ℕ) (hc : 0 < C) (K : ℝ) (hz : 0 < ζ) :
    pairDesign (scaled_pair_fits h hk) F q hc K hz = pairDesign h F q hc K hz := by
  have hg : (fun l => (Sum.elim (pairSites k m m') (fun i => (r i).map (k * ·)) l).length) =
      (fun l => (Sum.elim (pairSites 1 m m') r l).length) := by
    funext l
    rw [lists_scale, List.length_map]
  have ha := cons_angles (scaled_pair_fits h hk).angle h.angle hg (by
    intro l i j hij
    apply Subtype.ext
    simp only [Fits.angle, get_scale (lists_scale k m m' r l) hij, mul_div_mul_left _ _ hk.ne'])
  have hg' := congrArg (fun f => fun l => f l + 1) hg
  simp only [pairDesign, OperandLetters.Design.mk.injEq, hg', ha, heq_eq_eq, and_self]

end
end SectionConjecture.LogBound.PriceChange
