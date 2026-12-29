import Mathlib.Algebra.Prime.Lemmas
import Mathlib.Tactic.LinearCombination
import SectionConjecture.Standard.NodeExpansion

/-!
# Detecting monomials by two pure powers

At a split regular node, a corner `(i,j)` of a finite expansion
survives modulo `(u^(i+1), w^(j+1))`. This characterizes the minimal
exponents independently of the expansion. It also detects products when
a pair of corners has a unique minimal sum.
-/

namespace SectionConjecture.Standard.NodeExpansion

variable {A : Type*} [CommRing A] {u w f g : A}

/-- The ideal cutting off all exponents outside the rectangle below `p`. -/
def cutoff (u w : A) (p : ℕ × ℕ) : Ideal A :=
  Ideal.span {u ^ (p.1 + 1), w ^ (p.2 + 1)}

/-- A monomial with either exponent too large vanishes modulo the cutoff. -/
theorem mem_cutoff {p q : ℕ × ℕ} (h : ¬ q ≤ p) (a : A) :
    u ^ q.1 * w ^ q.2 * a ∈ cutoff u w p := by
  apply Ideal.mul_mem_right
  by_cases h₁ : q.1 ≤ p.1
  · have h₂ : p.2 < q.2 := lt_of_not_ge fun h₂ ↦ h ⟨h₁, h₂⟩
    apply Ideal.mul_mem_left
    exact Ideal.mem_of_dvd _ (pow_dvd_pow w h₂) (Ideal.subset_span (by simp))
  · apply Ideal.mul_mem_right
    exact Ideal.mem_of_dvd _ (pow_dvd_pow u (lt_of_not_ge h₁)) (Ideal.subset_span (by simp))

/-- The two local parameters are distinct prime elements. -/
structure Parameters (u w : A) : Prop where
  left : Prime u
  right : Prime w
  left_ndvd : ¬ u ∣ w
  right_ndvd : ¬ w ∣ u

variable [IsDomain A] [IsLocalRing A]

/-- The boundary monomial itself survives. Cancel first modulo a power
of `w`, and then modulo `u`, using the two distinct prime parameters. -/
theorem notMem_cutoff (H : Parameters u w) (p : ℕ × ℕ) {a : A} (ha : IsUnit a) :
    u ^ p.1 * w ^ p.2 * a ∉ cutoff u w p := by
  obtain ⟨hu, hw, huw, hwu⟩ := H
  intro h
  obtain ⟨b, c, he⟩ := Ideal.mem_span_pair.mp h
  have hd : w ^ (p.2 + 1) ∣ u ^ p.1 * (w ^ p.2 * a - u * b) := by
    refine ⟨c, ?_⟩
    rw [pow_succ u] at he
    linear_combination -he
  obtain ⟨d, ed⟩ := hw.pow_dvd_of_dvd_mul_left _ (fun h ↦ hwu (hw.dvd_of_dvd_pow h)) hd
  have h' : u ∣ w ^ p.2 * (a - w * d) := by
    refine ⟨b, ?_⟩
    rw [pow_succ w] at ed
    linear_combination ed
  obtain ⟨e, he⟩ := hu.pow_dvd_of_dvd_mul_left 1 (fun h ↦ huw (hu.dvd_of_dvd_pow h))
    (show u ^ 1 ∣ w ^ p.2 * (a - w * d) by rwa [pow_one])
  rw [pow_one] at he
  have hm : a ∈ IsLocalRing.maximalIdeal A := by
    rw [sub_eq_iff_eq_add.mp he]
    exact add_mem (Ideal.mul_mem_right _ _ (mem_nonunits_iff.mpr hu.not_isUnit))
      (Ideal.mul_mem_right _ _ (mem_nonunits_iff.mpr hw.not_isUnit))
  exact (mem_nonunits_iff.mp hm) ha

private theorem corner_sum (H : Parameters u w) {ι : Type*}
    {s : Finset ι} (e : ι → ℕ × ℕ) (a : ι → A) {i : ι} (hi : i ∈ s)
    (ha : IsUnit (a i)) (h : ∀ j ∈ s, e j ≤ e i → j = i) :
    ∑ j ∈ s, u ^ (e j).1 * w ^ (e j).2 * a j ∉ cutoff u w (e i) := by
  classical
  rw [← Finset.add_sum_erase _ _ hi, Ideal.add_mem_iff_left]
  · exact notMem_cutoff H _ ha
  · apply Ideal.sum_mem
    intro j hj
    obtain ⟨hne, hj⟩ := Finset.mem_erase.mp hj
    exact mem_cutoff (fun hle ↦ hne (h j hj hle)) _

namespace Expansion

/-- A minimal exponent is detected by the element itself modulo pure powers. -/
theorem survives (H : Parameters u w) (E : Expansion u w f)
    {p : ℕ × ℕ} (hp : p ∈ E.support) : f ∉ cutoff u w p := by
  exact E.eq_sum.symm ▸ (show (∑ i ∈ E.support, u ^ i.1 * w ^ i.2 * E.coeff i) ∉
    cutoff u w p from corner_sum H id E.coeff hp (E.unit p hp)
      (fun i hi h ↦ E.minimal i hi p hp h))

omit [IsDomain A] [IsLocalRing A] in
/-- Product expansion before collecting or discarding any terms. -/
theorem mul_eq_sum (E : Expansion u w f) (G : Expansion u w g) :
    f * g = ∑ i ∈ E.support ×ˢ G.support, u ^ (i.1 + i.2).1 * w ^ (i.1 + i.2).2 *
      (E.coeff i.1 * G.coeff i.2) := by
  refine (congrArg₂ (· * ·) E.eq_sum G.eq_sum).trans ?_
  rw [Finset.sum_product, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  simp only [Prod.fst_add, Prod.snd_add, pow_add]
  ring

/-- A uniquely minimal sum of two exponents survives in the product. -/
theorem mul_survives (H : Parameters u w) (E : Expansion u w f) (G : Expansion u w g)
    {p q : ℕ × ℕ} (hp : p ∈ E.support) (hq : q ∈ G.support)
    (h : ∀ i ∈ E.support, ∀ j ∈ G.support, i + j ≤ p + q → i = p ∧ j = q) :
    f * g ∉ cutoff u w (p + q) := by
  rw [E.mul_eq_sum G]
  refine corner_sum H (s := E.support ×ˢ G.support) (i := (p, q))
    (fun i : (ℕ × ℕ) × (ℕ × ℕ) ↦ i.1 + i.2)
    (fun i ↦ E.coeff i.1 * G.coeff i.2) (Finset.mem_product.mpr ⟨hp, hq⟩)
    ((E.unit p hp).mul (G.unit q hq)) ?_
  rintro ⟨i, j⟩ hij hle
  obtain ⟨hi, hj⟩ := Finset.mem_product.mp hij
  obtain ⟨rfl, rfl⟩ := h i hi j hj hle
  rfl

end Expansion

end SectionConjecture.Standard.NodeExpansion
