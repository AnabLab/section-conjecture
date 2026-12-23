import SectionConjecture.LogBound.Hubs.Cover

/-!
# Exponential separation and the grid budget

In the application of Corollary 23.5 (`cor:orduse`) the rows
have scored right inverses throughout the torus. Use the power
argument of Lemma 23.4 (`thm:actual`) at fixed positive tolerance.
Only the ratio of degree to multiplicity needs to be uniform in
the hub position. The exponential rate and the threshold at which
the exponential wins may both depend on the position.
-/

open Filter Topology

namespace SectionConjecture.LogBound.Hubs

noncomputable section

open UnitGrid

variable {p b L K : ℕ} [Fact p.Prime] {C ε : ℝ}

open MvPolynomial

/-- An exponential beats the number of monomials even after
multiplication of the degree by a fixed integer. -/
theorem eventually_small (b D : ℕ) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    ∀ᶠ m : ℕ in atTop, q ^ m ≤ 1 / (terms b (D * m) + 1 : ℝ) := by
  have t := (tendsto_pow_const_mul_const_pow_of_lt_one (b+b) hq.1.le hq.2).const_mul
    ((D + 1 : ℝ) ^ (b+b))
  have u := t.add (tendsto_pow_atTop_nhds_zero_of_lt_one hq.1.le hq.2)
  simp only [mul_zero, add_zero] at u
  filter_upwards [eventually_ge_atTop 1, u.eventually (gt_mem_nhds zero_lt_one)] with m hm h
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  rw [le_div_iff₀ (by positivity), mul_add, mul_one, mul_comm (q^m)]
  refine le_trans ?_ h.le
  apply add_le_add_left
  simp only [terms, Nat.cast_pow, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  rw [← mul_assoc, ← pow_add, ← mul_pow _ _ (b+b)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (by rw [add_mul, one_mul]; gcongr) _) (pow_nonneg hq.1.le _)

/-- At a fixed position a polynomial array with linear degree
growth detects a near-maximum. It is exponentially suppressed on
every small torus around a failing point, including after the
scalar loss in Lemma 23.3. -/
structure Probe (f : Reading (Torus p b) C) (h ε q : ℝ) (D m : ℕ) where
  n : ℕ
  F : Fin n → MvPolynomial (Fin b) ℂ_[p]
  degree : ∀ j, (F j).totalDegree ≤ D * m
  score : (Fin n → ℂ_[p]) → ℝ
  subadd : ∀ (r : ℕ) (w : Fin r → Fin n → ℂ_[p]), score (∑ i, w i) ≤ ∑ i, score (w i)
  x : Torus p b
  peak : 1 ≤ score (fun j => eval (fun i => (x i).val) (F j))
  ρ : ℂ_[p]
  radius : 0 < ‖ρ‖ ∧ ‖ρ‖ < 1
  small : ∀ z, f.value z h + ε < f.target h → ∀ y : Fin b → ℂ_[p],
    (∀ i, ‖y i - (z i).val‖ = ‖ρ‖) → ∀ c : ℂ_[p], ‖c‖ * ‖ρ‖ ^ m ≤ 1 →
      score (fun j => c * eval y (F j)) ≤ q ^ m

/-- The degree slope is chosen before the depth. -/
def Separated (f : Reading (Torus p b) C) (ε : ℝ) (D : ℕ) : Prop :=
  ∀ h : ℝ, 0 ≤ h → ∃ q ∈ Set.Ioo (0 : ℝ) 1,
    ∀ᶠ m in atTop, Nonempty (Probe f h ε q D m)
/-- Make a test from the polynomial array and charge its exact
quota. The power used to overcome interpolation cancels out. -/
theorem Separated.fixed {f : Reading (Torus p b) C} {D : ℕ}
    (hf : Separated f ε D) (g : Grid p b L) (hL : K * D < L) : Fixed g f ε K := by
  classical
  intro h hh
  obtain ⟨q, hq, he⟩ := hf h hh
  obtain ⟨m, ⟨u⟩, hm, ht⟩ :=
    (he.and ((eventually_gt_atTop 0).and (eventually_small b D hq))).exists
  let bad := Finset.univ.filter fun z => f.value (g.tuple z) h + ε < f.target h
  let t : UnitGrid.Test g := {
    D := D * m
    m := m
    pos := hm
    n := u.n
    F := u.F
    degree := u.degree
    score := u.score
    subadd := u.subadd
    x := fun i => (u.x i).val
    unit := fun i => (u.x i).property
    peak := u.peak
    ρ := u.ρ
    radius := u.radius
    bad := bad
    small := fun z hz y hy c hc =>
      (u.small (g.tuple z) (Finset.mem_filter.mp hz).2 y hy c hc).trans ht }
  refine ⟨t, ?_, fun z hz => le_of_not_gt fun e =>
    hz (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e⟩)⟩
  change K * (D * m * L ^ (b - 1) / m) < L ^ b
  rw [mul_right_comm D m, Nat.mul_div_cancel _ hm, ← mul_assoc]
  have h₁ := Nat.mul_lt_mul_of_pos_right hL (pow_pos g.size (b-1))
  rwa [← pow_succ', Nat.sub_add_cancel g.dimension] at h₁

/-- One common grid for all rows. Only the maximum of the finitely
many degree slopes is used to choose its size. -/
theorem covered_of_separated {I : Type} [Fintype I] (f : I → Reading (Torus p b) C)
    (hb : 0 < b) (hε : 0 < ε) (hf : ∀ i, ∃ D, Separated (f i) ε D) :
    Covered (fun x => ∀ i, (f i).Good (2 * ε) x) := by
  classical
  choose D hs using hf
  refine covered f hε fun K => ?_
  let L := K * Finset.univ.sup D + 1
  obtain ⟨u, hu, ha⟩ := directions ℂ_[p] L
  let g : Grid p b L := ⟨fun _ => u, fun _ => hu, fun _ => ha, hb, Nat.succ_pos _⟩
  exact ⟨L, g, fun i => (hs i).fixed g (Nat.lt_succ_of_le
    (Nat.mul_le_mul_left _ (Finset.le_sup (f := D) (Finset.mem_univ i))))⟩

end
end SectionConjecture.LogBound.Hubs
