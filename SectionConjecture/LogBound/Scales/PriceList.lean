import SectionConjecture.LogBound.PriceRows.RetainedWeights
import SectionConjecture.LogBound.Scales.Range

/-!
# Finite lists of exponent pairs and modes

Sections 13 and 23.8, trperiod 972–979 and trchoice 396–421. The list
depth bounds the denominators and the mode, independently of the replica.
Wait for the factorial depth of the arithmetic scale to reach that list
depth. The two depths can tend to infinity at different rates.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.Scales

noncomputable section

open Filter RowLaws

namespace Band

/-- Enumerate the exponents in the unit interval whose reduced
denominator is no larger than the list depth. -/
def fractions (n : ℕ) : Finset ℚ :=
  ((Finset.range (n + 1) ×ˢ Finset.Icc 1 n).image fun ij =>
    (ij.1 : ℚ) / ij.2).filter fun r => r.den ≤ n ∧ r ≤ 1

theorem mem_fractions {n : ℕ} {r : ℚ} (hr : (r : ℝ) ∈ Set.Icc (0 : ℝ) 1) (hd : r.den ≤ n) :
    r ∈ fractions n := by
  have hn : 0 ≤ r.num := Rat.num_nonneg.mpr (by exact_mod_cast hr.1)
  have hr' : (r : ℝ) = (r.num.toNat : ℝ) / r.den := by
    rw [Rat.cast_def, ← Int.cast_natCast r.num.toNat, Int.toNat_of_nonneg hn]
  have h₀ : 0 < (r.den : ℝ) := by exact_mod_cast r.den_pos
  have hle : r.num.toNat ≤ r.den := by
    have h := hr.2
    rw [hr', div_le_iff₀ h₀, one_mul] at h
    exact_mod_cast h
  refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(r.num.toNat, r.den), ?_, ?_⟩,
    hd, by exact_mod_cast hr.2⟩
  · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hle.trans hd)),
      Finset.mem_Icc.mpr ⟨r.den_pos, hd⟩⟩
  · change (r.num.toNat : ℚ) / r.den = r
    rw [← Int.cast_natCast r.num.toNat, Int.toNat_of_nonneg hn, Rat.num_div_den]

variable (B : Band) {n m : ℕ} {a s : ℚ}

/-- One entry for each admissible pair and each allowed dyadic mode.
Further physical choices may refine an entry. -/
def alternatives (n : ℕ) : Finset (ℚ × ℚ × ℕ) := by
  classical
  exact ((fractions n ×ˢ fractions n ×ˢ Finset.range (n + 1))).filter fun e =>
    B.admits (e.1 : ℝ) (e.2.1 : ℝ)

theorem mem_alternatives : (a, s, m) ∈ B.alternatives n ↔
    B.admits a s ∧ a.den ≤ n ∧ s.den ≤ n ∧ m ≤ n := by
  classical
  simp only [alternatives, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    Nat.lt_succ_iff]
  constructor
  · rintro ⟨⟨ha, hs, hm⟩, h⟩
    exact ⟨h, (Finset.mem_filter.mp ha).2.1, (Finset.mem_filter.mp hs).2.1, hm⟩
  · rintro ⟨h, ha, hs, hm⟩
    have h₁ := B.admitted_common h
    have h₂ : 0 < B.lower := by unfold lower upper; have := B.gamma.1; positivity
    have h₃ := h₁.ceiling.1.trans_lt (h₁.ceiling.2.1.trans h₁.ceiling.2.2)
    exact ⟨⟨mem_fractions ⟨h₂.le.trans h.1.1, (h₁.ordered.trans h₃).le⟩ ha,
      mem_fractions ⟨by linarith [h₁.floor], h₃.le⟩ hs, hm⟩, h⟩

/-- The very list used for all replicas eventually includes each fixed
prescription. No relation between the growth rates of the depths is needed. -/
theorem eventual_alternative (h : B.admits a s) (m : ℕ) :
    ∀ᶠ n in atTop, (a, s, m) ∈ B.alternatives n := by
  filter_upwards [eventually_ge_atTop a.den, eventually_ge_atTop s.den,
    eventually_ge_atTop m] with n ha hs hm
  exact B.mem_alternatives.mpr ⟨h, ha, hs, hm⟩

end Band

namespace Rounded

variable {K : ℕ → ℕ} {x : ℝ} {P : ℕ → Prop} (u : Rounded K x P) (B : Band)
  (n i : ℕ)

/-- The parameters used at all packets of the given scale. The default
before the first positive scale only makes this family total. -/
def parameters (ordinary privateDim : ℕ) : Parameters :=
  if h : 1 ≤ u.k i then
    u.levels (fun e : ↥(B.alternatives n) => e.val.1) i h ordinary privateDim
  else ⟨Empty, Empty.elim, fun e => e.elim, ordinary, privateDim⟩

/-- A sufficient starting index for all packet-wise price tests of a list. -/
def start (n : ℕ) := max 1 n

variable {u B n i} {o v : ℕ}

/-- The scale and the factorial depth both dominate the list after its start. -/
theorem after_start (u : Rounded K x P) (h : start n ≤ i) : 1 ≤ u.k i ∧ n ≤ u.depth i :=
  ⟨(le_max_left _ _).trans (h.trans (u.increasing.id_le i)),
    (le_max_right _ _).trans (h.trans (u.grows.id_le i))⟩

/-- All receiver charges are powers in the admissible band and integral.
The actual index type is identified with the retained alternatives. -/
theorem parameters_spec (h : start n ≤ i) :
    ∃ l : ↥(B.alternatives n) ≃ (u.parameters B n i o v).Λ,
      ∀ e, let w := (u.parameters B n i o v).weight (l e)
      w = (u.k i : ℝ) ^ (e.val.1 : ℝ) ∧ 1 ≤ w ∧ ∃ b : ℕ, w = b := by
  obtain ⟨hk, hd⟩ := u.after_start h
  rw [parameters, dite_eq_left hk]
  refine ⟨Equiv.refl _, fun e => ?_⟩
  have hm := B.mem_alternatives.mp e.property
  have ha : 0 ≤ e.val.1 := by
    have h₁ : 0 < B.lower := by unfold Band.lower Band.upper; have := B.gamma.1; positivity
    exact_mod_cast h₁.le.trans hm.1.1.1
  exact ⟨rfl, levels_one ha, levels_integral ha (hm.2.1.trans hd)⟩

end Rounded

end
end SectionConjecture.LogBound.Scales

namespace SectionConjecture.LogBound.RowLaws.Parameters

noncomputable section

open Scales PriceRows

/-- List the temperature levels by the original alternatives, even when
several of them give the same numerical weight. -/
def ListsPowers (v : Parameters) (B : Band) (n k : ℕ) : Prop :=
  ∃ l : ↥(B.alternatives n) ≃ v.Λ, ∀ e, let w := v.weight (l e)
    w = (k : ℝ) ^ (e.val.1 : ℝ) ∧ 1 ≤ w ∧ ∃ b : ℕ, w = b

variable {v : Parameters} {B : Band} {n k : ℕ}

/-- Common entries use powers bounded by the uniform upper endpoint.
For an H entry the assigned level uses exactly its own receiver exponent. -/
theorem ListsPowers.exponents (h : v.ListsPowers B n k) :
    ∃ a : v.Λ → ℝ, (∀ j, v.weight j = (k : ℝ) ^ a j) ∧ (∀ j, a j ≤ B.upper) ∧
      ∃ l : ↥(B.alternatives n) ≃ v.Λ, ∀ e, a (l e) = (e.val.1 : ℝ) := by
  obtain ⟨l, hl⟩ := h
  refine ⟨fun j => ((l.symm j).val.1 : ℝ), fun j => ?_, fun j => ?_, l, fun e => ?_⟩
  · simpa only [l.apply_symm_apply] using (hl (l.symm j)).1
  · exact (B.mem_alternatives.mp (l.symm j).property).1.1.2
  · simp only [l.symm_apply_apply]

/-- Retain the actual position of a triple on the power list. -/
def HasMode (v : Parameters) (B : Band) (n k : ℕ) (a s : ℚ) (m : ℕ) : Prop :=
  ∃ l : ↥(B.alternatives n) ≃ v.Λ,
    (∀ e, v.weight (l e) = (k : ℝ) ^ (e.val.1 : ℝ)) ∧
    ∃ e : ↥(B.alternatives n), e.val = (a, s, m) ∧ 1 ≤ v.weight (l e) ∧
      ∃ b : ℕ, v.weight (l e) = b

theorem ListsPowers.hasMode (h : v.ListsPowers B n k) {a s : ℚ} {m : ℕ}
    (he : (a, s, m) ∈ B.alternatives n) : v.HasMode B n k a s m := by
  obtain ⟨l, hl⟩ := h
  exact ⟨l, fun e => (hl e).1, ⟨_, he⟩, rfl, (hl _).2⟩

/-- The position selected by the retained prescription works for every
replica, normalized mesh and strike. -/
theorem HasMode.level {a s : ℚ} {m : ℕ} (h : v.HasMode B n k a s m) :
    ∃ j : v.Λ, v.weight j = (k : ℝ) ^ (a : ℝ) ∧ 1 ≤ v.weight j ∧
      ∀ (p : ℕ) {M ε R : ℝ} (t : StrikeMesh p M ε R), ∀ x ∈ t.mesh.Q,
        R * x ∈ scoreGrid p (v.weight j) := by
  obtain ⟨l, hl, e, he, h₁, h₂⟩ := h
  refine ⟨l e, ?_, h₁, fun p _ _ _ t x hx => scoreGrid_of_integral
    (t.exact x hx) (v.positive _) h₂⟩
  rw [hl e, he]

end
end SectionConjecture.LogBound.RowLaws.Parameters
