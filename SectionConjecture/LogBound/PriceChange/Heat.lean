import SectionConjecture.LogBound.LeafLinks.Design
import SectionConjecture.LogBound.PlacementMean.Average
import SectionConjecture.LogBound.PriceChange.Rate

/-!
# One temperature and placement depth for the moving menu

Trmean 53–88 and Proof-TemplateProducts §§4–5. Choose the temperature
in units of the scale. Rescaling both width lists leaves every chord
unchanged. A common format bound then gives a placement depth for all
replicas, with half the relative tolerance reserved for clipping.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds VolumeComparison
open LeafPlacement LeafTemplates LeafLinks

private theorem heat_scale (k : ℝ) (a : ResidueForm) :
    heat k a = (heat 1 a).map (k * ·) := by
  induction a <;> simp [heat, *]

theorem widths_scale (k : ℝ) (a : SeedLeafForm) :
    widths k a = (widths 1 a).map (k * ·) := by
  induction a with
  | known _ a | shot _ a => exact heat_scale k a
  | tensor a b ha hb => rw [widths, widths, ha, hb, List.map_append]
  | perm a ha => exact ha

/-- The order and multiplicities of all moving digits are fixed at unit scale. -/
theorem sites_scale (k : ℝ) (m : Menu) (l : Slot (layout m)) :
    sites k m l = (sites 1 m l).map (k * ·) :=
  widths_scale k _

variable {R : Type} {k T C ζ β : ℝ} {m : Menu} {r : R → List ℝ}

private theorem both_scale (k : ℝ) (m : Menu) (r : R → List ℝ) (l : Slot (layout m) ⊕ R) :
    Sum.elim (sites k m) (fun i => (r i).map (k * ·)) l =
      (Sum.elim (sites 1 m) r l).map (k * ·) := by
  cases l with
  | inl i => exact sites_scale k m i
  | inr => rfl

/-- Every entry of a scaled list satisfies the same relative bound. -/
theorem fits_scale {L : Type} {a b : L → List ℝ}
    (h : Fits a T) (hk : 0 < k) (hs : ∀ l, b l = (a l).map (k * ·)) : Fits b (k * T) := by
  refine ⟨mul_pos hk h.1, fun l j => ?_⟩
  have hm := List.get_mem (b l) j
  generalize (b l).get j = x at hm ⊢
  rw [hs] at hm
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hm
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hy
  rw [mul_div_assoc]
  exact ⟨mul_nonneg hk.le (h.2 l i).1, mul_le_mul_of_nonneg_left (h.2 l i).2 hk.le⟩

/-- Scale both lists and the common temperature together. -/
theorem scaled_fits (h : Fits (Sum.elim (sites 1 m) r) T) (hk : 0 < k) :
    Fits (Sum.elim (sites k m) (fun l => (r l).map (k * ·))) (k * T) :=
  fits_scale h hk (both_scale k m r)

private theorem angles_eq {L : Type} {g g' : L → ℕ}
    (a : ∀ l, Fin (g l) → unitInterval) (b : ∀ l, Fin (g' l) → unitInterval)
    (hg : g = g') (h : ∀ l i j, i.val = j.val → a l i = b l j) :
    HEq a b := by
  subst g'
  exact heq_of_eq (funext fun l => funext fun i => h l i i rfl)

theorem get_scale {x y : List ℝ} (he : x = y.map (k * ·))
    {i : Fin x.length} {j : Fin y.length} (h : i.val = j.val) :
    x.get i = k * y.get j := by
  subst x
  simp only [List.get_eq_getElem, List.getElem_map, h]

/-- For fixed lists in units of the scale, the entire operand design
can be issued at unit scale. This also identifies its padded version by
applying `padMoving` to both sides. -/
theorem scaled_design (h : Fits (Sum.elim (sites 1 m) r) T) (hk : 0 < k)
    (E : SignalTerms.Tree R) (q : ℕ) (hc : 0 < C) (K : ℝ) (hz : 0 < ζ) :
    design (scaled_fits h hk) E q hc K hz = design h E q hc K hz := by
  have hg : (fun l => (Sum.elim (sites k m) (fun i => (r i).map (k * ·)) l).length) =
      (fun l => (Sum.elim (sites 1 m) r l).length) := by
    funext l
    rw [both_scale, List.length_map]
  have ha : HEq (scaled_fits h hk).angle h.angle := by
    apply angles_eq _ _ hg
    intro l i j hij
    apply Subtype.ext
    simp only [Fits.angle, get_scale (both_scale k m r l) hij, mul_div_mul_left _ _ hk.ne']
  simp only [design, OperandLetters.Design.mk.injEq, hg, ha, heq_eq_eq, and_self]

/-- This version also permits a varying family of reference lists, as
long as its widths have a common upper bound in units of the scale. -/
theorem uniform_temperature (m : Menu) (L T₀ : ℝ) :
    ∃ T ≥ T₀, 0 < T ∧ ∀ k : ℝ, 0 < k → ∀ r : R → List ℝ,
      (∀ l, ∀ x ∈ r l, x ∈ Set.Icc 0 (k * L)) → Fits (Sum.elim (sites k m) r) (k * T) := by
  obtain ⟨T, ht, hf⟩ := temperature zero_le_one m (fun _ : Unit => []) (by simp) (max T₀ (2 * L))
  obtain ⟨ht₀, hl⟩ := max_le_iff.mp ht
  refine ⟨T, ht₀, hf.1, fun k hk r hr => ⟨mul_pos hk hf.1, ?_⟩⟩
  rintro (l | l) j
  · exact (scaled_fits hf hk).2 (.inl l) j
  · have hw := hr l _ (List.get_mem (r l) j)
    rw [mul_div_assoc]
    exact ⟨hw.1, hw.2.trans (mul_le_mul_of_nonneg_left (show L ≤ T / 2 by linarith) hk.le)⟩

/-- The rate coefficient for temperature `k * T` is already fixed at unit scale. -/
theorem rateConstant_scaled (hk : 0 < k) (T : ℝ) (D : ℕ) :
    rateConstant k (k * T) D = rateConstant 1 T D := by
  rw [rateConstant, rateConstant, mul_div_cancel_left₀ _ hk.ne', div_one]

/-- Choose the clipping tolerance and placement depth in relative units. -/
theorem placement_depth (hc : 0 < C) (hβ : 0 < β) :
    ∃ (q : ℕ) (ζ : ℝ), 0 < ζ ∧ ζ + C / √(2 ^ q) ≤ β := by
  obtain ⟨q, hq⟩ := PlacementMean.depth C (half_pos hβ)
  have h := Real.sqrt_le_sqrt hq
  rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hc.le, Real.sqrt_sq (half_pos hβ).le] at h
  exact ⟨q, β / 2, half_pos hβ, (add_le_add le_rfl h).trans_eq (add_halves β)⟩

/-- One temperature, rate coefficient, placement depth and clipping
tolerance before choosing the scale or replica. The two conclusions
at scale `k` feed the physical design and the rate estimate. -/
theorem uniform_parameters [Finite R] (m : Menu) (r : R → List ℝ)
    (hr : ∀ l, ∀ x ∈ r l, 0 ≤ x) (T₀ : ℝ) (D : ℕ) (hβ : 0 < β) :
    ∃ T ≥ T₀, 0 < T ∧ ∃ (C : ℝ) (q : ℕ) (ζ : ℝ), 0 < C ∧ 0 < ζ ∧
      ζ + C / √(2 ^ q) ≤ β ∧ Fits (Sum.elim (sites 1 m) r) T ∧
      ∀ k : ℝ, 0 < k → rateConstant k (k * T) D = C ∧
        Fits (Sum.elim (sites k m) (fun i => (r i).map (k * ·))) (k * T) := by
  obtain ⟨T, ht, hf⟩ := temperature zero_le_one m r hr T₀
  have hc := rateConstant_pos 1 T D
  obtain ⟨q, ζ, hz, he⟩ := placement_depth hc hβ
  exact ⟨T, ht, hf.1, _, q, ζ, hc, hz, he, hf,
    fun k hk => ⟨rateConstant_scaled hk T D, scaled_fits hf hk⟩⟩

end
end SectionConjecture.LogBound.PriceChange
