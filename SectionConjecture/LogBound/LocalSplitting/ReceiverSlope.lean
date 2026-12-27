import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights.Press
import SectionConjecture.LogBound.InverseChart.Arithmetic
import SectionConjecture.LogBound.LocalSplitting.ReceiverSystem

/-!
# Growth and denominators for the implicit system

Trperiod 779–795. A finite list of coefficients controls the mass
estimate at the archimedean places. At the other places we use a
single clearing integer for the system, so the slope is light.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.LocalSplitting.Receiver

open InverseChart MvPowerSeries Real
open OAI.NumberTheory.Transcendence Arith
open PeriodBounds HodgeBounds CompositeHeights
open scoped Classical

variable {Z T : Type} [Fintype Z] [Fintype T]
    {S : InverseChart.System qbar Z T} {y : T → MvPowerSeries Z qbar}

private theorem bounded_cost (S : InverseChart.System qbar Z T) :
    ∃ B : ℝ, ∀ v : Emb qbar, ∀ i, System.cost v.abv S i ≤ B := by
  have : Finite S.data := S.finite.to_subtype
  obtain ⟨L, hL⟩ := (Emb.light_logsAff (Set.finite_range (fun x : S.data => x.val))).bounded
  have hb (v : Emb qbar) (x : qbar) (hx : x ∈ S.data) : v.abv x ≤ exp L :=
    (v.abv_le_exp_logsAff (Set.finite_range (fun x : S.data => x.val)) ⟨x, hx⟩).trans
      (exp_le_exp.mpr ((le_abs_self _).trans (hL v)))
  obtain ⟨B, hB⟩ := Finite.exists_le fun i : T =>
    (∑ _j : Z, exp L) + ∑ e, ∑ _d ∈ (S.P i e).support, exp L
  refine ⟨B, fun v i => le_trans ?_ (hB i)⟩
  exact add_le_add (Finset.sum_le_sum fun j _ => hb v _ (S.linear_mem i j))
    (Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun d hd => hb v _ (S.poly_mem i e hd))

private theorem growth (h : S.Solves X y) (h₀ : ∀ i, constantCoeff (y i) = 0) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ v : Emb qbar, ∀ i d,
      v.abv (coeff d (y i)) ≤ exp (L * d.degree) := by
  obtain ⟨B, hB⟩ := bounded_cost S
  let δ := (max 1 B)⁻¹
  have hp : 0 < max 1 B := zero_lt_one.trans_le (le_max_left ..)
  have hδ : 0 < δ := inv_pos.mpr hp
  have hd : δ ≤ 1 := inv_le_one_of_one_le₀ (le_max_left ..)
  let r := δ ^ 2
  have hr : 0 < r := pow_pos hδ _
  refine ⟨max (log r⁻¹) 0, le_max_right .., fun v i d => ?_⟩
  have hm : mass v.abv r d.degree (y i) ≤ δ := by
    refine h.majorant v.abv h₀ hr.le hδ.le hd (fun n j => mass_X _ hr.le n j)
      (fun j => ?_) _ _
    apply (mul_inv_le_iff₀ hp).mpr
    exact (hB _ _).trans (by rw [one_mul]; exact le_max_right ..)
  have hh := (term_le v.abv hr.le (y i) d).trans (hm.trans hd)
  refine ((le_div_iff₀ (pow_pos hr _)).mpr hh).trans ?_
  conv_lhs => rw [one_div, ← inv_pow, ← exp_log (inv_pos.mpr hr), ← exp_nat_mul]
  rw [mul_comm (max _ _)]
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg _))

private theorem denominators (h : S.Solves X y) (h₀ : ∀ i, constantCoeff (y i) = 0) :
    ∃ (K : IntermediateField ℚ qbar) (m : ℕ), FiniteDimensional ℚ K ∧ 0 < m ∧
      ∀ i d, coeff d (y i) ∈ K ∧ IsIntegral ℤ (((m : qbar) ^ 2) ^ d.degree * coeff d (y i)) := by
  obtain ⟨G⟩ := Complexity.Ground.exists_for S.finite
  let m := G.den
  have hm : (m : qbar) ≠ 0 := Nat.cast_ne_zero.mpr G.pos.ne'
  refine ⟨G.field, m, G.finite, G.pos, fun i d => ?_⟩
  have hi := h.integral h₀ G (Set.Subset.refl _) le_rfl G.pos (dvd_refl m) i d
  have hi' := (integers G.field).mul_mem (integers_nat G.field m) hi
  rw [map_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hm, one_mul, scale_coeff,
    mem_integers] at hi'
  refine ⟨?_, hi'.2⟩
  have hx := G.field.mul_mem (G.field.inv_mem (G.field.toSubfield.toSubring.pow_mem
    (G.field.toSubfield.toSubring.pow_mem (G.field.natCast_mem m) 2) d.degree)) hi'.1
  change (((m : qbar) ^ 2) ^ d.degree)⁻¹ * (((m : qbar) ^ 2) ^ d.degree * coeff d (y i)) ∈ G.field at hx
  rwa [inv_mul_cancel_left₀ (pow_ne_zero _ (pow_ne_zero 2 hm))] at hx

/-- The centred tuple uses a single number field and a single
adelic slope for all its coefficients. -/
theorem system_bound (h : S.Solves X y) (h₀ : ∀ i, constantCoeff (y i) = 0) :
    ∃ (K : IntermediateField ℚ qbar) (C : Airy qbar), FiniteDimensional ℚ K ∧
      (∀ i d, coeff d (y i) ∈ K) ∧
      ∀ (v : Emb qbar) i d, v.abv (coeff d (y i)) ≤ exp (C v * d.degree) := by
  obtain ⟨K, m, hK, hm, hd⟩ := denominators h h₀
  obtain ⟨L, hL, hb⟩ := growth h h₀
  let c := ((m : qbar) ^ 2)⁻¹
  let D : Airy qbar := ⟨fun v => |log (v.abv c)|, fun _ => abs_nonneg _, (Emb.light_log c).abs⟩
  refine ⟨K, Airy.arch L hL + D, hK, fun i d => (hd i d).1, fun v i d => ?_⟩
  change _ ≤ exp ((v.arch L + D v) * d.degree)
  by_cases hv : v.base = none
  · rw [Emb.arch, ite_eq_left hv]
    exact (hb v i d).trans (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (D.nonneg _)) (Nat.cast_nonneg _)))
  rw [Emb.arch, ite_eq_right hv, zero_add, mul_comm]
  have hi := (Emb.isIntegral_iff _).mp (hd i d).2 v hv
  have hc : c ≠ 0 := inv_ne_zero (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hm.ne'))
  have he : v.abv c ≤ exp (D v) := by
    apply (log_le_iff_le_exp (v.abv.pos hc)).mp
    exact le_abs_self _
  have ha := mul_le_mul (v.abv_pow_le he d.degree) hi (v.abv.nonneg _) (exp_pos _).le
  rw [mul_one, ← map_mul, ← mul_assoc, ← mul_pow,
    show c * (m : qbar) ^ 2 = 1 from inv_mul_cancel₀ (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hm.ne')),
    one_pow, one_mul] at ha
  exact ha

end SectionConjecture.LogBound.LocalSplitting.Receiver
