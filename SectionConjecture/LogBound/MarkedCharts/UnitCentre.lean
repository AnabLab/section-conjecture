import SectionConjecture.LogBound.MarkedCharts.LineSheet
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.PuiseuxBounds.LowerBounds

/-!
# Centres of the line chart in unit directions

The mixed coefficients of (20.1) (`trmark.tex` l.222–256) are recovered from
the restrictions to the lines `u = q + (1, ξ) t` with `ξ` a tuple of roots of
unity. At such a centre of the universal line chart the local costs of
openai/math are those of the centre `q` of `U′`, up to a constant factor that
depends only on the finite set of functions used: the base cost `start` of a
polynomial value at a point with coordinates of absolute value at most one is
controlled by its coefficients, and the distances to the punctures (`chord`)
are unchanged, since the punctures come from `U′`.
-/

namespace SectionConjecture.LogBound.MarkedCharts

noncomputable section

open OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds Arith MvPolynomial

/-- A finite sum of numbers bounded by `exp (f a)`, with `f ≥ 0`, is at most
`exp` of the sum of the `f a`, plus the number of terms at an archimedean
place. -/
theorem abv_sum_le {α : Type} (v : Emb qbar) (s : Finset α) (x : α → qbar) (f : α → ℝ)
    (hf : ∀ a ∈ s, 0 ≤ f a) (hx : ∀ a ∈ s, v.abv (x a) ≤ Real.exp (f a)) :
    v.abv (∑ a ∈ s, x a) ≤ Real.exp (v.arch s.card + ∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hxa := hx a (Finset.mem_insert_self a s)
    have ih' := ih (fun b hb => hf b (Finset.mem_insert_of_mem hb))
      (fun b hb => hx b (Finset.mem_insert_of_mem hb))
    have hs : 0 ≤ ∑ b ∈ s, f b := Finset.sum_nonneg fun b hb => hf b (Finset.mem_insert_of_mem hb)
    have harch : 0 ≤ v.arch (s.card : ℝ) := v.arch_nonneg (Nat.cast_nonneg _)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    by_cases hv : v.base = none
    · have e1 : v.arch ((s.card + 1 : ℕ) : ℝ) = v.arch (s.card : ℝ) + 1 := by
        simp [Emb.arch, hv]
      rw [e1]
      calc v.abv (x a + ∑ b ∈ s, x b) ≤ v.abv (x a) + v.abv (∑ b ∈ s, x b) := v.abv.add_le _ _
        _ ≤ Real.exp (f a) + Real.exp (v.arch s.card + ∑ b ∈ s, f b) := add_le_add hxa ih'
        _ ≤ 2 * Real.exp (v.arch s.card + (f a + ∑ b ∈ s, f b)) := by
          rw [two_mul]
          gcongr <;> linarith
        _ ≤ Real.exp 1 * Real.exp (v.arch s.card + (f a + ∑ b ∈ s, f b)) := by
          gcongr
          linarith [Real.add_one_le_exp (1 : ℝ)]
        _ = Real.exp (v.arch s.card + 1 + (f a + ∑ b ∈ s, f b)) := by
          rw [← Real.exp_add]; ring_nf
    · have hna := v.isNonarchimedean hv
      have e1 : v.arch ((s.card + 1 : ℕ) : ℝ) = 0 := by simp [Emb.arch, hv]
      have e0 : v.arch (s.card : ℝ) = 0 := by simp [Emb.arch, hv]
      rw [e1, zero_add]
      rw [e0, zero_add] at ih'
      refine (hna _ _).trans (max_le ?_ ?_)
      · exact hxa.trans (Real.exp_le_exp.mpr (by linarith))
      · exact ih'.trans (Real.exp_le_exp.mpr (by linarith))

/-- At a point whose coordinates have absolute value at most one, the cost
of the value of a polynomial is at most the sum of the costs of its
coefficients, plus the number of its terms at an archimedean place. -/
theorem fee_eval_le {σ : Type} (v : Emb qbar) (p : MvPolynomial σ qbar) {ξ : σ → qbar}
    (hξ : ∀ j, v.abv (ξ j) ≤ 1) :
    fee v (eval ξ p) ≤ v.arch p.support.card + ∑ a ∈ p.support, fee v (p.coeff a) := by
  classical
  have hmon (a : σ →₀ ℕ) : v.abv (∏ j ∈ a.support, ξ j ^ a j) ≤ 1 := by
    rw [map_prod]
    exact Finset.prod_le_one₀ (fun _ _ => v.abv.nonneg _) fun j _ => by
      rw [map_pow]; exact pow_le_one₀ (v.abv.nonneg _) (hξ j)
  refine (CompositeHeights.fee_le _ _ _).mpr ⟨add_nonneg (v.arch_nonneg (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ => CompositeHeights.fee_nonneg _ _), ?_⟩
  rw [eval_eq]
  refine abv_sum_le v _ _ _ (fun _ _ => CompositeHeights.fee_nonneg _ _) fun a _ => ?_
  rw [map_mul]
  calc v.abv (p.coeff a) * v.abv (∏ j ∈ a.support, ξ j ^ a j) ≤ v.abv (p.coeff a) * 1 :=
        mul_le_mul_of_nonneg_left (hmon a) (v.abv.nonneg _)
    _ ≤ Real.exp (fee v (p.coeff a)) := by rw [mul_one]; exact CompositeHeights.fee_ok _ _

namespace Coords

variable {S : Bottom} (U : Coords S)

/-- The coefficients of a finite set of functions on the line chart. -/
def coefficients [DecidableEq S.A] (T : Finset U.lineBase) : Finset S.A :=
  T.biUnion fun x => x.support.image x.coeff

/-- The constant of `start_centre_le`. -/
def startFactor (T : Finset U.lineBase) : ℝ :=
  1 + ∑ x ∈ T, 2 * (x.support.card : ℝ)

theorem one_le_startFactor (T : Finset U.lineBase) : 1 ≤ U.startFactor T :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by positivity)

/-- At a centre of the line chart in a direction with coordinates of
absolute value at most one, the base cost of finitely many functions is at
most a constant times the base cost of their coefficients at the centre of
`U′`. The constant depends only on the functions. -/
theorem start_centre_le [DecidableEq S.A] (T : Finset U.lineBase) (q : S.A →+* qbar)
    {ξ : Fin U.g → qbar} (v : Emb qbar) (hξ : ∀ j, v.abv (ξ j) ≤ 1) :
    start T (U.centre q ξ) v ≤ U.startFactor T * start (U.coefficients T) q v := by
  classical
  set T' := U.coefficients T
  set s := start T' q v
  have hs0 : 0 ≤ s := start_nn
  have hlamp : v.arch 1 ≤ s := warm
  have hfee : ∀ a ∈ T', fee v (q a) ≤ s := fun a ha =>
    (Finset.single_le_sum (f := fun a => fee v (q a)) (fun _ _ => toll ..) ha).trans
      (le_add_of_nonneg_left (lamp v))
  have hx : ∀ x ∈ T, fee v (U.centre q ξ x) ≤ 2 * (x.support.card : ℝ) * s := by
    intro x hxT
    have hc : U.centre q ξ x = eval ξ (map q x) := (eval_map q ξ x).symm
    rw [hc]
    refine (fee_eval_le v (map q x) hξ).trans ?_
    have hsupp : (map q x).support ⊆ x.support := support_map_subset q x
    have hcard : ((map q x).support.card : ℝ) ≤ x.support.card :=
      Nat.cast_le.mpr (Finset.card_le_card hsupp)
    have h1 : v.arch ((map q x).support.card : ℝ) ≤ (x.support.card : ℝ) * s := by
      calc v.arch ((map q x).support.card : ℝ) ≤ v.arch (x.support.card : ℝ) :=
            v.arch_mono hcard
        _ = (x.support.card : ℝ) * v.arch 1 := by
            unfold Emb.arch; split_ifs <;> simp
        _ ≤ (x.support.card : ℝ) * s := by gcongr
    have h2 : ∑ a ∈ (map q x).support, fee v ((map q x).coeff a) ≤
        (x.support.card : ℝ) * s := by
      calc ∑ a ∈ (map q x).support, fee v ((map q x).coeff a)
          ≤ ∑ a ∈ x.support, fee v ((map q x).coeff a) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsupp fun _ _ _ => toll ..
        _ ≤ ∑ _a ∈ x.support, s := by
            refine Finset.sum_le_sum fun a ha => ?_
            have hm := MvPolynomial.coeff_map q x a
            refine (congrArg (fee v) hm).trans_le ?_
            exact hfee _ (Finset.mem_biUnion.mpr ⟨x, hxT, Finset.mem_image_of_mem _ ha⟩)
        _ = (x.support.card : ℝ) * s := by rw [Finset.sum_const, nsmul_eq_mul]
    linarith
  calc start T (U.centre q ξ) v = v.arch 1 + ∑ x ∈ T, fee v (U.centre q ξ x) := rfl
    _ ≤ s + ∑ x ∈ T, 2 * (x.support.card : ℝ) * s := add_le_add hlamp (Finset.sum_le_sum hx)
    _ = U.startFactor T * s := by
        rw [startFactor, add_mul, one_mul, Finset.sum_mul]

/-- The distances to the punctures at a centre of the line chart are those at
the centre of `U′`. -/
theorem chord_centre (q : S.A →+* qbar) (ξ : Fin U.g → qbar) (v : Emb qbar) :
    chord U.lineBottom.C U.lineBottom.c (U.centre q ξ) v = chord S.C S.c q v := by
  change chord (S.C.map U.ι) (U.ι S.c) (U.centre q ξ) v = _
  rw [chord_pull S.C U.ι_injective, U.centre_comp_ι]

/-- The centres of the line chart over a centre of `U′` that avoids the
punctures avoid them too. -/
theorem clear_centre {q : S.A →+* qbar} (hq : Clear S.C S.c q) (ξ : Fin U.g → qbar) :
    Clear U.lineBottom.C U.lineBottom.c (U.centre q ξ) := by
  change Clear (S.C.map U.ι) (U.ι S.c) (U.centre q ξ)
  rw [clear_pull_iff S.C U.ι_injective, U.centre_comp_ι]
  exact hq

/-- The rate at a centre of the line chart in a direction with coordinates of
absolute value at most one, compared with the rate data at the centre of
`U′`. -/
theorem rate_centre_le [DecidableEq S.A] (T : Finset U.lineBase) (q : S.A →+* qbar)
    {ξ : Fin U.g → qbar} (G : Type) (v : Emb qbar) (hξ : ∀ j, v.abv (ξ j) ≤ 1) :
    rate U.lineBottom.m U.lineBottom.C U.lineBottom.c T (U.centre q ξ) G v ≤
      U.startFactor T * (start (U.coefficients T) q v + chord S.C S.c q v +
        fee v ((Nat.card G : qbar)⁻¹)) := by
  have hF := U.one_le_startFactor T
  have hst := U.start_centre_le T q v hξ
  have hc : 0 ≤ chord S.C S.c q v := chord_nn
  have hf : 0 ≤ fee v ((Nat.card G : qbar)⁻¹) := toll ..
  change (if (some U.sheet).isNone && v.base.isNone then v.arch 1
      else start T (U.centre q ξ) v) + chord (S.C.map U.ι) (U.ι S.c) (U.centre q ξ) v +
      fee v ((Nat.card G : qbar)⁻¹) ≤ _
  rw [chord_pull S.C U.ι_injective, U.centre_comp_ι]
  simp only [Option.isNone_some, Bool.false_and, Bool.false_eq_true, ite_false]
  nlinarith

end Coords

end

end SectionConjecture.LogBound.MarkedCharts
