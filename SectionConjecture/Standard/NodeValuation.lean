import Mathlib.Data.Finset.Max
import Mathlib.Basic.NNReal.Basic
import Mathlib.RingTheory.Valuation.Basic
import SectionConjecture.Standard.NodeCorners

/-!
# Monomial valuations on a split regular node

For the skeleton of §4, `lem:stable-edge-root`, of *The p-adic section
conjecture* (6 October 2026). Give the parameters values in (0,1] and
take the largest weight of a corner. To handle ties, choose the maximizer
with least first coordinate. The sum of two corners chosen this way
survives in the product even when many terms have the same weight.
-/

noncomputable section

namespace SectionConjecture.Standard.NodeExpansion

open scoped NNReal

variable {A : Type*} [CommRing A] {u w f g : A}

/-- Two positive values of size at most one, including endpoints where
one of the parameters is a unit for the valuation. -/
structure Weights where
  x : ℝ≥0
  y : ℝ≥0
  x_pos : 0 < x
  y_pos : 0 < y
  x_le : x ≤ 1
  y_le : y ≤ 1

variable (c : Weights)

/-- Value of a monomial with exponent pair `i`. -/
def weight (i : ℕ × ℕ) : ℝ≥0 := c.x ^ i.1 * c.y ^ i.2

/-- All monomials have positive weight. -/
theorem weight_pos (i : ℕ × ℕ) : 0 < weight c i :=
  mul_pos (pow_pos c.x_pos _) (pow_pos c.y_pos _)

/-- Increasing either exponent can only decrease the weight. -/
theorem weight_antitone : Antitone (weight c) := fun _ _ h ↦
  mul_le_mul (pow_le_pow_of_le_one c.x_pos.le c.x_le h.1)
    (pow_le_pow_of_le_one c.y_pos.le c.y_le h.2) zero_le zero_le

/-- Weights multiply when exponents add. -/
theorem weight_add (i j : ℕ × ℕ) : weight c (i + j) = weight c i * weight c j := by
  simp only [weight, Prod.fst_add, Prod.snd_add, pow_add]
  ring

namespace Expansion

/-- The largest weight, or zero for an empty expansion. -/
def size (E : Expansion u w f) : ℝ≥0 := E.support.sup (weight c)

/-- Every term is bounded by the largest term. -/
theorem le_size (E : Expansion u w f) {p : ℕ × ℕ} (hp : p ∈ E.support) :
    weight c p ≤ E.size c :=
  Finset.le_sup hp

/-- The constant monomial bounds the entire expansion. -/
theorem size_le_one (E : Expansion u w f) : E.size c ≤ 1 := by
  apply Finset.sup_le_iff.mpr
  intro p _
  simpa [weight] using weight_antitone c (show (0, 0) ≤ p from ⟨Nat.zero_le _, Nat.zero_le _⟩)

/-- A nonzero element has a nonempty expansion and hence positive size. -/
theorem size_pos (E : Expansion u w f) (hf : f ≠ 0) : 0 < E.size c := by
  have hne : E.support.Nonempty := by
    by_contra! h
    exact hf (by simpa [h] using E.eq_sum)
  obtain ⟨i, hi⟩ := hne
  exact (weight_pos c i).trans_le (E.le_size c hi)

/-- Any rectangle in which the element survives gives a lower bound. -/
theorem weight_le_size (E : Expansion u w f) {p : ℕ × ℕ} (hp : f ∉ cutoff u w p) :
    weight c p ≤ E.size c := by
  by_contra! h
  apply hp
  rw [E.eq_sum]
  apply Ideal.sum_mem
  intro i hi
  exact mem_cutoff (fun hle ↦ h.not_ge ((weight_antitone c hle).trans (E.le_size c hi))) _

variable [IsDomain A] [IsLocalRing A] (H : Parameters u w)
include H

/-- For an upper bound it suffices to test the pure-power cutoffs. -/
theorem size_le (E : Expansion u w f) {r : ℝ≥0}
    (h : ∀ p, r < weight c p → f ∈ cutoff u w p) : E.size c ≤ r :=
  Finset.sup_le_iff.mpr fun i hi ↦ le_of_not_gt fun hlt ↦ E.survives H hi (h i hlt)

/-- The value is independent of the chosen expansion. -/
theorem size_eq (E F : Expansion u w f) : E.size c = F.size c :=
  le_antisymm (Finset.sup_le_iff.mpr fun _ hi ↦ F.weight_le_size c (E.survives H hi))
    (Finset.sup_le_iff.mpr fun _ hi ↦ E.weight_le_size c (F.survives H hi))

/-- The zero element survives no cutoff. -/
theorem size_zero (E : Expansion u w 0) : E.size c = 0 :=
  le_antisymm (E.size_le c H fun _ _ ↦ zero_mem _) zero_le

/-- The strong triangle inequality follows by adding inside the cutoff ideal. -/
theorem size_add_le (E : Expansion u w f) (G : Expansion u w g) (B : Expansion u w (f + g)) :
    B.size c ≤ max (E.size c) (G.size c) := by
  apply B.size_le c H
  intro i hi
  obtain ⟨h1, h2⟩ := max_lt_iff.mp hi
  exact add_mem (Classical.byContradiction fun h ↦ h1.not_ge (E.weight_le_size c h))
    (Classical.byContradiction fun h ↦ h2.not_ge (G.weight_le_size c h))

/-- Each term of the product is bounded by the product of the maxima. -/
theorem size_mul_le (E : Expansion u w f) (G : Expansion u w g) (B : Expansion u w (f * g)) :
    B.size c ≤ E.size c * G.size c := by
  apply B.size_le c H
  intro i hi
  rw [E.mul_eq_sum G]
  apply Ideal.sum_mem
  intro j hj
  apply mem_cutoff
  intro h
  apply hi.not_ge
  have hle := weight_antitone c h
  rw [weight_add] at hle
  obtain ⟨h1, h2⟩ := Finset.mem_product.mp hj
  exact hle.trans (mul_le_mul (E.le_size c h1) (G.le_size c h2) zero_le zero_le)

omit H [IsDomain A] [IsLocalRing A] in
private theorem exists_leading (E : Expansion u w f) (hf : f ≠ 0) :
    ∃ p ∈ E.support, E.size c = weight c p ∧
      ∀ i ∈ E.support, E.size c = weight c i → p.1 ≤ i.1 := by
  have hne : E.support.Nonempty := by
    by_contra! h
    exact hf (by simpa [h] using E.eq_sum)
  obtain ⟨i, hi, he⟩ := E.support.exists_mem_eq_sup hne (weight c)
  let s := E.support.filter fun j ↦ E.size c = weight c j
  obtain ⟨p, hp, hmin⟩ := s.exists_min_image Prod.fst ⟨i, Finset.mem_filter.mpr ⟨hi, he⟩⟩
  obtain ⟨hp, he⟩ := Finset.mem_filter.mp hp
  exact ⟨p, hp, he, fun j hj h ↦ hmin j (Finset.mem_filter.mpr ⟨hj, h⟩)⟩

omit H [IsDomain A] [IsLocalRing A] in
private theorem eq_of_fst (E : Expansion u w f) {i p : ℕ × ℕ}
    (hi : i ∈ E.support) (hp : p ∈ E.support) (he : i.1 = p.1) : i = p := by
  rcases le_total i.2 p.2 with h | h
  · exact E.minimal _ hi _ hp ⟨he.le, h⟩
  · exact (E.minimal _ hp _ hi ⟨he.ge, h⟩).symm

/-- Break ties in both factors by the same coordinate. At the resulting
exponent no other product term can contribute, so there is no cancellation. -/
theorem size_mul (E : Expansion u w f) (G : Expansion u w g) (B : Expansion u w (f * g)) :
    B.size c = E.size c * G.size c := by
  refine le_antisymm (size_mul_le c H E G B) ?_
  by_cases hf : f = 0
  · subst f
    rw [E.size_zero c H, zero_mul]
    exact zero_le
  by_cases hg : g = 0
  · subst g
    rw [G.size_zero c H, mul_zero]
    exact zero_le
  obtain ⟨p, hp, hep, hminp⟩ := E.exists_leading c hf
  obtain ⟨q, hq, heq, hminq⟩ := G.exists_leading c hg
  rw [hep, heq, ← weight_add]
  apply B.weight_le_size c
  apply E.mul_survives H G hp hq
  intro i hi j hj h
  have hw := weight_antitone c h
  rw [weight_add, weight_add, ← hep, ← heq] at hw
  have hpi := hminp i hi (le_antisymm (le_of_not_gt fun hlt ↦ hw.not_gt
    (mul_lt_mul_of_lt_of_le_of_pos_of_nonneg hlt (G.le_size c hj)
      (weight_pos c j) zero_le)) (E.le_size c hi))
  have hqj := hminq j hj (le_antisymm (le_of_not_gt fun hlt ↦ hw.not_gt
    (mul_lt_mul_of_le_of_lt_of_pos_of_nonneg (E.le_size c hi) hlt
      (weight_pos c i) zero_le)) (G.le_size c hj))
  have hsum : i.1 + j.1 ≤ p.1 + q.1 := h.1
  exact ⟨E.eq_of_fst hi hp (by omega), G.eq_of_fst hj hq (by omega)⟩

/-- An expansion of a single monomial with a unit coefficient has the
expected value. -/
theorem size_monomial (E : Expansion u w f) (p : ℕ × ℕ) {a : A} (ha : IsUnit a)
    (he : f = u ^ p.1 * w ^ p.2 * a) : E.size c = weight c p := by
  refine le_antisymm (E.size_le c H ?_) (E.weight_le_size c ?_)
  · intro i hi
    rw [he]
    exact mem_cutoff (fun h ↦ hi.not_ge (weight_antitone c h)) _
  · rw [he]
    exact notMem_cutoff H p ha

end Expansion

variable [IsDomain A] [IsLocalRing A] [IsNoetherianRing A]
    (H : Parameters u w) (hm : IsLocalRing.maximalIdeal A = Ideal.span {u, w})

/-- Monomial valuation with the prescribed values on the two parameters. -/
def valuation : Valuation A ℝ≥0 where
  toFun a := (Classical.choice (exists_expansion hm a)).size c
  map_zero' := Expansion.size_zero c H _
  map_one' := by
    simpa [weight] using Expansion.size_monomial c H
      (Classical.choice (exists_expansion hm 1)) (0, 0) isUnit_one (by simp)
  map_mul' _ _ := Expansion.size_mul c H _ _ _
  map_add_le_max' _ _ := Expansion.size_add_le c H _ _ _

/-- The maximum formula holds for any expansion, so its exponents can be
chosen once for a whole family of valuations. -/
theorem valuation_eq_size (E : Expansion u w f) : valuation c H hm f = E.size c :=
  Expansion.size_eq c H _ E

/-- The first parameter has the prescribed value. -/
theorem valuation_left : valuation c H hm u = c.x := by
  simpa [valuation, weight] using Expansion.size_monomial c H
    (Classical.choice (exists_expansion hm u)) (1, 0) isUnit_one (by simp)

/-- The second parameter has the prescribed value. -/
theorem valuation_right : valuation c H hm w = c.y := by
  simpa [valuation, weight] using Expansion.size_monomial c H
    (Classical.choice (exists_expansion hm w)) (0, 1) isUnit_one (by simp)

/-- The valuation ring contains the local ring. -/
theorem valuation_le_one (a : A) : valuation c H hm a ≤ 1 :=
  Expansion.size_le_one c (Classical.choice (exists_expansion hm a))

/-- The valuation has trivial support. -/
theorem valuation_pos (hf : f ≠ 0) : 0 < valuation c H hm f :=
  Expansion.size_pos c (Classical.choice (exists_expansion hm f)) hf

end SectionConjecture.Standard.NodeExpansion
