import SectionConjecture.LogBound.MovingGates.Displacement

/-!
# The global price after substitution of the base increments

§23.4, trchoice 46–60 and Proof-Displacement §§2–4. Retain the original
slopes on the kept variables. All new variables use one majorant except
those assigned zero at the specified places. The archimedean cost depends
on the dimension of the unrooted displacement and on the arc length.
-/

namespace SectionConjecture.LogBound.MovingGates

noncomputable section

open OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds VolumeComparison Puiseux Arith Real
open CompositeHeights (Airy)
open scoped Classical

variable {A J : Type} (I : Type) [Fintype I] (w : Ink A) (C B : Airy qbar) (n : ℕ)

private theorem log_nonneg (n : ℕ) : 0 ≤ log ((n : ℝ) + 2) :=
  Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) n; linarith)

/-- The same slope pays for the original inverse series and the substituted
arguments at every place. C bounds the coefficients of the former and B
bounds the positive-degree coefficients of the arc. -/
def newRate : Airy qbar where
  val v := B v + (displacementSlope I v (C v) (w.s v) + v.arch (log ((n : ℝ) + 2)))
  nonneg v := add_nonneg (B.nonneg v)
    (add_nonneg (displacementSlope_nonneg v (C.nonneg v) (w.s.nonneg v))
      (v.arch_nonneg (log_nonneg n)))
  light := B.light.add (((C.light.add (Emb.light_arch 1)).add
    ((Emb.light_arch (geo (fun _ : I => 1) (fun _ => 1))).add w.s.light)).add
      (Emb.light_arch _))

/-- The height estimate for the new main slope has no multiplicity from the
number of labels, the roots or the number of embeddings. -/
theorem newRate_budget {d b c : ℝ} (hw : Emb.Budget w.s.val d)
    (hb : Emb.Budget B.val b) (hc : Emb.Budget C.val c) :
    Emb.Budget (newRate I w C B n).val
      (b + (c + 1 + (geo (fun _ : I => 1) (fun _ => 1) + d) + log ((n : ℝ) + 2))) :=
  hb.add (((hc.add (Emb.budget_arch zero_le_one)).add
    ((Emb.budget_arch (geo_nonneg _ (fun _ => one_pos))).add hw)).add
      (Emb.budget_arch (log_nonneg n)))

theorem le_newRate (v : Emb qbar) : w.s v ≤ newRate I w C B n v := by
  change _ ≤ B v + (C v + infinity v.base + (v.arch _ + w.s v) + v.arch _)
  exact le_add_of_nonneg_left (B.nonneg v) |>.trans' <|
    (le_add_of_nonneg_left (v.arch_nonneg (geo_nonneg _ (fun _ => one_pos)))).trans <|
      (le_add_of_nonneg_left (add_nonneg (C.nonneg v) (infinity_nonneg _))).trans
        (le_add_of_nonneg_right (v.arch_nonneg (log_nonneg n)))

namespace Subst

variable (s : Subst A J qbar) (T : Option Nat.Primes → Finset J)

/-- Extend the slopes through the possibly partial renaming, leaving the
specified coordinates at zero away from the kept variables. -/
def after : Ink J where
  s := newRate I w C B n
  h v j := if hj : ∃ i, i ∉ s.moved ∧ s.ι i = j then w.h v hj.choose
    else if j ∈ T v.base then 0 else newRate I w C B n v
  h_nonneg v j := by
    split
    · exact w.h_nonneg _ _
    split
    · exact le_rfl
    · exact (newRate I w C B n).nonneg _
  hs v j := by
    split
    · exact (w.hs v _).trans (le_newRate I w C B n v)
    split
    · exact (newRate I w C B n).nonneg _
    · exact le_rfl
  lamp v := (w.lamp v).trans (le_newRate I w C B n v)

theorem after_kept (v : Emb qbar) (j : A) (hj : j ∉ s.moved) :
    (s.after I w C B n T).h v (s.ι j) = w.h v j := by
  have h : ∃ i, i ∉ s.moved ∧ s.ι i = s.ι j := ⟨j, hj, rfl⟩
  simp only [after, dite_eq_left h]
  rw [s.ι_inj _ j h.choose_spec.1 hj h.choose_spec.2]

theorem after_new (v : Emb qbar) (j : J) (hj : j ∈ s.new) :
    (s.after I w C B n T).h v j =
      if j ∈ T v.base then 0 else newRate I w C B n v := by
  have h : ¬ ∃ i, i ∉ s.moved ∧ s.ι i = j := by
    rintro ⟨i, hi, rfl⟩
    exact s.new_ι i hi hj
  simp only [after, dite_eq_right h]

theorem after_zero (ht : ∀ p, T p ⊆ s.new) (v : Emb qbar) (j : J) (hj : j ∈ T v.base) :
    (s.after I w C B n T).h v j = 0 := by
  rw [s.after_new I w C B n T v j (ht _ hj), ite_eq_left hj]

open MarkedCharts

variable {Z : Type} [Fintype J] [Fintype Z] (e' : J → ℕ+) (φ : Z ↪ J)

/-- The argument is either an independent coordinate or the arc truncated
at n with its error coordinate. Subtract the centre before taking coefficients.
At the places with zero time slope the positive-degree coefficients must
already be small at *every* embedding above the place. -/
def Argument (f : Puiseux J qbar) : Prop :=
  (∃ b, φ b ∈ s.new ∧ (∀ p, φ b ∉ T p) ∧
    f = Puiseux.rename φ (sew Z qbar (MvPowerSeries.X b ^ (e' (φ b) : ℕ)))) ∨
  ∃ (t b : Z) (c : ℕ → qbar), φ t ∈ s.new ∧ φ b ∈ s.new ∧ (∀ p, φ b ∉ T p) ∧
    f = Puiseux.rename φ (sew Z qbar
      ((∑ m ∈ Finset.range (n + 1), MvPowerSeries.C (c m) *
        (MvPowerSeries.X t ^ (e' (φ t) : ℕ)) ^ m) +
        MvPowerSeries.X b ^ (e' (φ b) : ℕ))) ∧
    c 0 = 0 ∧ ∀ v : Emb qbar,
      if φ t ∈ T v.base then
        v.base ≠ none ∧ ∀ m : ℕ, 0 < m → m ≤ n →
          v.abv (c m) ≤ exp (-(displacementSlope I v (C v) (w.s v)))
      else ∀ m : ℕ, 0 < m → m ≤ n → v.abv (c m) ≤ exp (B v * m)

theorem bill_argument {f : Puiseux J qbar} (hf : s.Argument I w C B n T e' φ f) (v : Emb qbar) :
    Bill e' v.base v.cHom ((s.after I w C B n T).h v) 0
      (-(displacementSlope I v (C v) (w.s v))) f := by
  let D := displacementSlope I v (C v) (w.s v)
  have he (b : Z) (hb : φ b ∈ s.new) (ht : ∀ p, φ b ∉ T p) :
      D + v.arch (log ((n : ℝ) + 2)) ≤ (s.after I w C B n T).h v (φ b) := by
    rw [s.after_new I w C B n T v _ hb, ite_eq_right (ht _)]
    exact le_add_of_nonneg_left (B.nonneg v)
  rcases hf with ⟨b, hb, ht, rfl⟩ | ⟨t, b, c, ht, hb, hbt, rfl, hc, h⟩
  · apply bill_powered_coordinate
    have hle : D ≤ (s.after I w C B n T).h v (φ b) :=
      (le_add_of_nonneg_right (v.arch_nonneg (log_nonneg n))).trans (he b hb ht)
    change 0 ≤ -D + _
    linarith only [hle]
  · refine bill_powered_arc_pay φ t b n c (displacementSlope_nonneg v (C.nonneg v)
      (w.s.nonneg v)) hc (he b hb hbt) ?_
    specialize h v
    by_cases ht' : φ t ∈ T v.base
    · rw [ite_eq_left ht'] at h
      exact Or.inl ⟨h.1, (s.after I w C B n T).h_nonneg v _, fun m hm hm' => by
        rw [Emb.norm_cHom]
        exact h.2 m hm hm'⟩
    · rw [ite_eq_right ht'] at h
      refine Or.inr ⟨B v, ?_, fun m hm hm' => ?_⟩
      · rw [s.after_new I w C B n T v _ ht, ite_eq_right ht']
        exact le_rfl
      · rw [Emb.norm_cHom]
        exact h m hm hm'

/-- Obtain all the hypotheses for `Lights.subst` from the original chart
increments, their coefficient estimates, and the common arguments. -/
theorem fits_after [Fintype A] [DecidableEq A] (y : Subst I J qbar)
    (hy : y.moved = Finset.univ) {e : A → ℕ+} {j₀ : A}
    (hk : j₀ ∉ s.moved) (he : ∀ j, j ∉ s.moved → e' (s.ι j) = e j)
    (he₁ : ∀ j ∈ s.moved, e j = 1)
    (f : A → Puiseux I qbar) (hU : ∀ j ∈ s.moved, s.U j = y.run (f j))
    (hp : ∀ j ∈ s.moved, ∀ a ∈ (f j).support, 0 ≤ a)
    (hz : ∀ j ∈ s.moved, (f j).coeff 0 = 0)
    (hf : ∀ v : Emb qbar, ∀ j ∈ s.moved, ∀ a ∈ (f j).support,
      v.abv ((f j).coeff a) ≤ exp (C v * ∑ i, (a i : ℝ)))
    (harg : ∀ i, s.Argument I w C B n T e' φ (y.U i)) :
    s.Fits e e' j₀ w (s.after I w C B n T) :=
  s.fits_of_displacements y hy hk he he₁ (s.after_kept I w C B n T)
    (le_newRate I w C B n) f hU hp hz C.nonneg hf
    (fun v i => s.bill_argument I w C B n T e' φ (harg i) v)

end Subst
end
end SectionConjecture.LogBound.MovingGates
