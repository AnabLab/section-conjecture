import SectionConjecture.LogBound.PhaseTests.Averages

/-!
# Uniform cost of the complex working event

Proposition 12.1 (`prop:two`), (12.4) and §23.8.
In real period coordinates the alternatives run through the
whole translated grid, regardless of the basis used for their
labels. The event can therefore be priced before choosing a
complex embedding.
-/

namespace SectionConjecture.LogBound.JointPlan

noncomputable section

open scoped Classical

/-- A half-open period box with one corner at zero. Its side can
be fixed inside any given neighborhood of zero. -/
def box (q : ℕ) {h : ℕ} (x : UnitAddTorus (Fin h)) : Prop :=
  ∀ j, ∃ z : ℝ, z ∈ Set.Ico 0 (1 / ((q : ℝ) + 1)) ∧ (z : AddCircle (1 : ℝ)) = x j

/-- Upper bound for conditioning on the complex working event.
It does not depend on the division degree. -/
def boxCost (h q : ℕ) : ℝ := (2 * ((q : ℝ) + 1)) ^ h

/-- At one embedding the entire list of alternatives is a
translated grid. Its indexing need not respect any marking. -/
def Grid {I : Type} {h : ℕ} (D : ℕ) (x : I → UnitAddTorus (Fin h)) : Prop :=
  ∃ (a : UnitAddTorus (Fin h)) (e : I ≃ (Fin h → Fin D)), ∀ i j,
    x i j = a j + (((e i j).val / (D : ℝ) : ℝ) : AddCircle (1 : ℝ))

private theorem coordinate_box_embedding {q D : ℕ} (hD : 0 < D) (a : AddCircle (1 : ℝ)) :
    ∃ f : Fin (D / (q + 1)) ↪ Fin D, ∀ i, ∃ z : ℝ,
      z ∈ Set.Ico 0 (1 / ((q : ℝ) + 1)) ∧
        (z : AddCircle (1 : ℝ)) = a + (((f i).val / (D : ℝ) : ℝ) : AddCircle (1 : ℝ)) := by
  let m := D / (q + 1)
  let u := (AddCircle.equivIco (1 : ℝ) 0 (-a)).val
  have hu : 0 ≤ u := (AddCircle.equivIco (1 : ℝ) 0 (-a)).property.1
  have hua : (u : AddCircle (1 : ℝ)) = -a := AddCircle.coe_equivIco
  have hD₀ : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hq₀ : 0 < (q : ℝ) + 1 := by positivity
  let b := ⌈u * (D : ℝ)⌉₊
  have hb₀ : u * (D : ℝ) ≤ b := Nat.le_ceil _
  have hb₁ : (b : ℝ) < u * (D : ℝ) + 1 :=
    Nat.ceil_lt_add_one (mul_nonneg hu hD₀.le)
  let k (i : Fin m) : ℕ := b + i.val
  let f (i : Fin m) : Fin D := ⟨k i % D, Nat.mod_lt _ hD⟩
  let z (i : Fin m) : ℝ := ((k i : ℕ) : ℝ) / (D : ℝ) - u
  have hz (i : Fin m) : z i ∈ Set.Ico 0 (1 / ((q : ℝ) + 1)) := by
    have hm : (m : ℝ) * ((q : ℝ) + 1) ≤ D := by
      exact_mod_cast Nat.div_mul_le_self D (q + 1)
    have hi : (i.val : ℝ) + 1 ≤ m := by exact_mod_cast i.isLt
    have hlo : u * (D : ℝ) ≤ (k i : ℝ) := by
      dsimp only [k]
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) i.val]
    have hhi : (k i : ℝ) - u * D < (m : ℝ) := by
      dsimp only [k]
      push_cast
      linarith only [hb₁, hi]
    have hz' : z i = ((k i : ℝ) - u * D) / D := by
      dsimp only [z]
      rw [sub_div, mul_div_cancel_right₀ _ hD₀.ne']
    rw [hz']
    exact ⟨div_nonneg (sub_nonneg.mpr hlo) hD₀.le, (div_lt_div_of_pos_right hhi hD₀).trans_le
      ((div_le_div_iff₀ hD₀ hq₀).mpr (by rwa [one_mul]))⟩
  have hzf (i : Fin m) :
      (z i : AddCircle (1 : ℝ)) = a + ((((f i).val : ℝ) / D : ℝ) : AddCircle (1 : ℝ)) := by
    have hdiv : (k i : ℝ) / D = ((f i).val : ℝ) / D + ((k i / D : ℕ) : ℝ) := by
      have h : (k i : ℝ) = ((f i).val : ℝ) + (D : ℝ) * ((k i / D : ℕ) : ℝ) := by
        exact_mod_cast (Nat.mod_add_div (k i) D).symm
      rw [h, add_div, mul_div_cancel_left₀ _ hD₀.ne']
    have hzero : (((k i / D : ℕ) : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      have h : (k i / D : ℕ) • (1 : ℝ) = ((k i / D : ℕ) : ℝ) := by
        rw [nsmul_eq_mul, mul_one]
      rw [← h, AddCircle.coe_nsmul, AddCircle.coe_period, smul_zero]
    change ((↑((k i : ℝ) / D - u)) : AddCircle (1 : ℝ)) = _
    rw [hdiv, AddCircle.coe_sub, AddCircle.coe_add, hzero, add_zero, hua, sub_neg_eq_add, add_comm]
  have hunit (i : Fin m) : z i ∈ Set.Ico (0 : ℝ) (0 + 1) := by
    have hle : 1 / ((q : ℝ) + 1) ≤ 1 :=
      (div_le_iff₀ hq₀).mpr (by simp [Nat.cast_nonneg])
    exact ⟨(hz i).1, (hz i).2.trans_le (by simpa only [zero_add] using hle)⟩
  refine ⟨⟨f, ?_⟩, fun i ↦ ⟨z i, hz i, hzf i⟩⟩
  intro i j hij
  have hxy : (z i : AddCircle (1 : ℝ)) = (z j : AddCircle (1 : ℝ)) := by
    rw [hzf, hzf, hij]
  have heq := (AddCircle.coe_eq_coe_iff_of_mem_Ico (hunit i) (hunit j)).mp hxy
  change ((b + i.val : ℕ) : ℝ) / D - u = ((b + j.val : ℕ) : ℝ) / D - u at heq
  push_cast at heq
  field_simp [hD₀.ne'] at heq
  apply Fin.ext
  exact_mod_cast (show (i.val : ℝ) = j.val by linarith)

/-- Proposition 12.1 (`prop:two`), paragraph after (12.4).
Count the good alternatives at **every** translate. Each coordinate
has at least ⌊D/(q+1)⌋ choices in the half-open box, including for
a box that wraps around the end of the coordinate interval.
Multiply the counts and use the lower bound on D. -/
theorem box_count {h q D : ℕ} {I : Type} [Fintype I]
    {x : I → UnitAddTorus (Fin h)} (hx : Grid D x) (hd : 2 * (q + 1) ≤ D) :
    (Fintype.card I : ℝ) ≤ boxCost h q * Nat.card {i // box q (x i)} := by
  obtain ⟨a, e, he⟩ := hx
  let m := D / (q + 1)
  have hD : 0 < D := by omega
  choose f hf using fun j : Fin h ↦ coordinate_box_embedding (q := q) hD (a j)
  let g (u : Fin h → Fin m) : {i // box q (x i)} :=
    ⟨e.symm (fun j ↦ f j (u j)), fun j ↦ by
      rw [he, e.apply_symm_apply]
      exact hf j (u j)⟩
  have hg : Function.Injective g := by
    intro u v huv
    funext j
    apply (f j).injective
    have H := congrArg (fun y : {i // box q (x i)} ↦ e y.val j) huv
    simpa only [g, e.apply_symm_apply] using H
  have hmcard : m ^ h ≤ Nat.card {i // box q (x i)} := by
    have H := Nat.card_le_card_of_injective g hg
    simpa only [Nat.card_eq_fintype_card, Fintype.card_pi_const, Fintype.card_fin] using H
  have hm : 0 < m := Nat.div_pos (by omega : q + 1 ≤ D) (Nat.succ_pos q)
  have hnum : D ≤ (2 * (q + 1)) * m := calc
    D = D % (q + 1) + (q + 1) * m := (Nat.mod_add_div D (q + 1)).symm
    _ ≤ (q + 1) * m + (q + 1) * m :=
      Nat.add_le_add_right ((Nat.mod_lt D (by omega : 0 < q + 1)).le.trans
        (Nat.le_mul_of_pos_right _ hm)) _
    _ = _ := by ring
  have hnumR : (D : ℝ) ≤ (2 * ((q : ℝ) + 1)) * m := by exact_mod_cast hnum
  have hc : (Fintype.card I : ℝ) = (D : ℝ) ^ h := by
    rw [Fintype.card_congr e, Fintype.card_pi_const, Fintype.card_fin, Nat.cast_pow]
  rw [hc, boxCost]
  calc
    (D : ℝ) ^ h ≤ ((2 * ((q : ℝ) + 1)) * m) ^ h :=
      pow_le_pow_left₀ (by positivity) hnumR _
    _ = (2 * ((q : ℝ) + 1)) ^ h * (m : ℝ) ^ h := mul_pow ..
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast hmcard) (by positivity)

end
end SectionConjecture.LogBound.JointPlan
