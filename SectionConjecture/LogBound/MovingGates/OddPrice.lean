import SectionConjecture.LogBound.MovingGates.SharedOddPrice

/-!
# The route price at odd primes

Trmark 189–209 and trchoice 46–60. For the root order equal to the
level group order, both the inverse-order fee and the binomial cost
reduce to the bottom fee away from 2. The bottom order itself can be
divisible by the chosen prime. The bound is simultaneous in the odd
prime, the embeddings and the frame torsor.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.MovingGates.LocalPrice

open OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds VolumeComparison Puiseux Arith
open CompositeHeights (arcSlope light_arcSlope)
open MarkedCharts
open scoped Classical

variable {S : Bottom} {L : Type}

/-- At an odd prime the two order contributions are both the fee
of the bottom level, including its full prime part. -/
theorem level_odd (M : MarkedChart S) (he : (M.e : ℕ) = Nat.card M.G)
    {p : Nat.Primes} (hp : p.val ≠ 2) {v : Emb qbar} (hv : v.base = some p) :
    fee v ((Nat.card M.G : qbar)⁻¹) = fee v ((Nat.card S.G₀ : qbar)⁻¹) ∧
      wild v.base M.e = fee v ((Nat.card S.G₀ : qbar)⁻¹) := by
  have hn : v.base ≠ none := by simp [hv]
  have eq := frame_fee_odd M hp hv
  refine ⟨eq, ?_⟩
  rw [he, ← eq, ← levy, levy_fin Nat.card_pos hn, ← Emb.norm_cHom, map_natCast,
    wild, ite_eq_right hn]

variable {k : Type} [Field k] [CharZero k]

/-- Varying the ground embedding can be absorbed in the upper place. -/
private theorem fee_over (x : k) :
    ∃ C : ℝ, ∀ (χ : k →+* qbar) (v : Emb qbar), fee v (χ x) ≤ C := by
  by_cases h : Nonempty (k →+* qbar)
  · obtain ⟨φ⟩ := h
    obtain ⟨C, hC⟩ := (budget_toll (φ x)).light.bounded
    refine ⟨C, fun χ v => ?_⟩
    obtain ⟨w, hw⟩ := Emb.comap_surjective φ (v.comap χ)
    have eq : fee v (χ x) = fee w (φ x) := by
      rw [fee, fee, ← Emb.abv_comap, ← Emb.abv_comap, hw]
    exact eq.trans_le ((le_abs_self _).trans (hC w))
  · exact ⟨0, fun χ => (h ⟨χ⟩).elim⟩

private theorem fixed_part (r : Route S L) (F : Finset S.A) (q : S.A →+* k) :
    ∃ C : ℝ, ∀ (χ : k →+* qbar) (v : Emb qbar),
      start F (χ.comp q) v + ∑ i, chord S.C (r.centre i) (χ.comp q) v ≤ C := by
  choose b hb using fun x : k => fee_over x
  refine ⟨1 + ∑ a ∈ F, b (q a) +
    ∑ i, ∑ a ∈ S.C.holes, b ((q (r.centre i) - q a)⁻¹), fun χ v => ?_⟩
  refine add_le_add (add_le_add (Emb.arch_le _ zero_le_one)
    (Finset.sum_le_sum fun a _ => hb _ χ v)) (Finset.sum_le_sum fun i _ => ?_)
  exact Finset.sum_le_sum fun a _ => by
    simpa only [map_inv₀, map_sub, RingHom.comp_apply] using
      hb ((q (r.centre i) - q a)⁻¹) χ v

/-- A finite family of centres over the ground field. Any price with
the exact formula of `lit_route` obeys one bound, before specifying
the level, root order with odd part dividing C, embedding of the
ground field, centre, prime or place. -/
theorem odd_bound_of_dvd (r : Route S L) {K : ℝ} (hK : 1 ≤ K) (F : Finset S.A)
    {Z : Type} [Finite Z] (q : Z → S.A →+* k) (C : ℕ) (hC : 0 < C) :
    ∃ D ≥ (0 : ℝ), ∀ M : MarkedChart S, (∃ a : ℕ, (M.e : ℕ) ∣ C * 2 ^ a) →
      ∀ (χ : k →+* qbar) z, M.q = χ.comp (q z) →
      ∀ {J : Type} (w : Ink J),
        (∀ v, w.s v = K * (start F M.q v + ∑ i, chord S.C (r.centre i) M.q v +
          fee v ((Nat.card M.G : qbar)⁻¹) + wild v.base M.e + arcSlope r.arc v)) →
      ∀ p : Nat.Primes, p.val ≠ 2 → ∀ o : Emb qbar, o.base = some p → w.s o ≤ D := by
  choose b hb using fun z => fixed_part r F (q z)
  obtain ⟨A, hA⟩ := (Set.finite_range b).bddAbove
  obtain ⟨B, hB⟩ := (budget_toll ((Nat.card S.G₀ : qbar)⁻¹)).light.bounded
  obtain ⟨D, hD⟩ := (light_arcSlope r.arc).bounded
  obtain ⟨W, hW⟩ := (budget_toll ((C : qbar)⁻¹)).light.bounded
  refine ⟨max 0 (K * (A + B + W + D)), le_max_left .., ?_⟩
  intro M he χ z hq J w hw p hp o ho
  have hwild := wild_odd_of_dvd hC he hp ho
  have h := (le_abs_self _).trans (hB o)
  rw [hw, frame_fee_odd M hp ho, hq]
  refine le_trans ?_ (le_max_right ..)
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add
    ((hb z χ o).trans (hA (Set.mem_range_self z))) h)
    (hwild.trans ((le_abs_self _).trans (hW o)))) ((le_abs_self _).trans (hD o)))
    (zero_le_one.trans hK)

/-- A finite family of centres over the ground field. Any price with
the exact formula of `lit_route` obeys one bound, before specifying
the level, embedding of the ground field, centre, prime or place. -/
theorem odd_bound (r : Route S L) {K : ℝ} (hK : 1 ≤ K) (F : Finset S.A)
    {Z : Type} [Finite Z] (q : Z → S.A →+* k) :
    ∃ D ≥ (0 : ℝ), ∀ M : MarkedChart S, (M.e : ℕ) = Nat.card M.G →
      ∀ (χ : k →+* qbar) z, M.q = χ.comp (q z) →
      ∀ {J : Type} (w : Ink J),
        (∀ v, w.s v = K * (start F M.q v + ∑ i, chord S.C (r.centre i) M.q v +
          fee v ((Nat.card M.G : qbar)⁻¹) + wild v.base M.e + arcSlope r.arc v)) →
      ∀ p : Nat.Primes, p.val ≠ 2 → ∀ o : Emb qbar, o.base = some p → w.s o ≤ D := by
  obtain ⟨D, hD, h⟩ := odd_bound_of_dvd r hK F q (Nat.card S.G₀) Nat.card_pos
  refine ⟨D, hD, fun M he => h M ?_⟩
  obtain ⟨a, ha⟩ := M.card_eq_mul_two_pow
  exact ⟨a, dvd_of_eq (he.trans ha)⟩

/-- At infinity, the inverse group order is free and the binomial cost
is one. The same depth works for a finite family of reference centres,
at all levels and all complex embeddings of the seed. -/
theorem arch_bound (r : Route S L) {K : ℝ} (hK : 1 ≤ K) (F : Finset S.A)
    {Z : Type} [Finite Z] (q : Z → S.A →+* k) :
    ∃ D ≥ (0 : ℝ), ∀ M : MarkedChart S, ∀ (χ : k →+* qbar) z, M.q = χ.comp (q z) →
      ∀ {J : Type} (w : Ink J),
        (∀ v, w.s v = K * (start F M.q v + ∑ i, chord S.C (r.centre i) M.q v +
          fee v ((Nat.card M.G : qbar)⁻¹) + wild v.base M.e + arcSlope r.arc v)) →
      ∀ τ : qbar →+* ℂ, w.s (Emb.ofCompleted none τ) ≤ D := by
  choose b hb using fun z => fixed_part r F (q z)
  obtain ⟨A, hA⟩ := (Set.finite_range b).bddAbove
  obtain ⟨C, hC⟩ := (light_arcSlope r.arc).bounded
  refine ⟨max 0 (K * (A + 1 + C)), le_max_left .., ?_⟩
  intro M χ z hq J w hw τ
  rw [hw, group_fee, add_zero, show wild (Emb.ofCompleted none τ).base M.e = 1 by
    change wild none _ = 1
    simp [wild], hq]
  refine le_trans ?_ (le_max_right ..)
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add
    ((hb z χ _).trans (hA (Set.mem_range_self z))) le_rfl)
    ((le_abs_self _).trans (hC _))) (zero_le_one.trans hK)

end SectionConjecture.LogBound.MovingGates.LocalPrice
