import OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.Ultralimit
import OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.PadicInstance

/-!
# Perturbations of the column operator

Lemma 23.4 (`thm:actual`), the disk-to-centre step (23.8).
For Corollary 23.5 we need a radius for a fixed positive
tolerance. Contract the column operation against the row tensor.
Only continuity at the identity on the fixed cloud is needed,
regardless of the position of the hub.
-/

open Filter Topology

namespace SectionConjecture.LogBound.Hubs

noncomputable section

open OAI.NumberTheory.Transcendence
open Schanuel.ThermalPrice PadicSchanuel.LocalWeights
open Tensor Tensor.Flat UltrametricAbsoluteValue
open scoped Matrix

variable {D X Y : Type} [Fintype D] [Nonempty D] [Fintype X] [Nonempty X]
  [Fintype Y] [Nonempty Y] {θ : ℝ}

/-- Contract over the middle index with a pure integral kernel.
The two other indices keep their layouts. -/
theorem price_mul {F : Type} [Field F] [UltrametricAbsoluteValue F]
    (P : NonarchimedeanPrice F θ) (H : Layout Plane D)
    (A : Layout Plane X) (B : Layout Plane Y) (T : Matrix D X F) (M : Matrix X Y F) :
    P.ρ (H.prod B) (vec (T * M)) ≤
      P.ρ (H.prod A) (vec T) * P.ρ (A.prod B) (vec M) := by
  classical
  rw [← P.mul]
  let Z := (D × X) × (X × Y)
  let L := (H.prod A).prod (A.prod B)
  let f : (D × Y) × Z → (D × X) × Y := fun (_, (dx, (_, y))) => (dx, y)
  let g : (D × Y) × Z → (D × X) × Y := fun ((d, y), (_, (x, _))) => ((d, x), y)
  have hf : ((H.prod B).prod L).Local ((H.prod A).prod B) f :=
    fun _ _ _ h => ⟨h.2.1, h.2.2.2⟩
  have hg : ((H.prod B).prod L).Local ((H.prod A).prod B) g :=
    fun _ _ _ h => ⟨⟨h.1.1, h.2.2.1⟩, h.1.2⟩
  let N : Matrix (D × Y) Z F := Matrix.of fun i j => if f (i,j) = g (i,j) then 1 else 0
  have pure : ((H.prod B).prod L).Pure (vec N) := Layout.pure_eq hf hg
  have op : EntrywiseNormBound N 1 := by
    refine ⟨zero_le_one, fun i j => ?_⟩
    simp only [N, Matrix.of_apply]
    split <;> simp
  have act : N *ᵥ tmul (vec T) (vec M) = vec (T * M) := by
    ext ⟨i,j⟩
    change ∑ k : (D × X) × (X × Y), _ = _
    simp [Fintype.sum_prod_type, N, f, g, ite_and, tmul, vec, Matrix.mul_apply]
  rw [← act]
  exact P.pure_mono pure op _

/-- Supplying the identity on the cloud costs nothing. -/
theorem price_one {F : Type} [Field F] [UltrametricAbsoluteValue F] [DecidableEq X]
    (P : NonarchimedeanPrice F θ) (A : Layout Plane X) :
    P.ρ (A.prod A) (vec (1 : Matrix X X F)) = 1 := by
  have hp : (A.prod A).Pure (vec (1 : Matrix X X F)) := by
    unfold vec
    simp only [Matrix.one_apply]
    exact Layout.pure_eq (A.local_fst A) (A.local_snd A)
  rw [P.pure hp, show vectorSupNorm (vec (1 : Matrix X X F)) = 1 from matrixMaxNorm_one,
    Real.one_rpow]
variable {p : ℕ} [Fact p.Prime]

/-- If each entry of a perturbation is small, the perturbed
identity has price arbitrarily close to 1 from above. -/
theorem price_near_one [DecidableEq X] (P : NonarchimedeanPrice ℂ_[p] θ)
    (A : Layout Plane X) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ E : Matrix X X ℂ_[p], EntrywiseNormBound E δ →
      P.ρ (A.prod A) (vec (1 + E)) ≤ Real.exp ε := by
  have ho := (P.continuous (A.prod A)).isOpen_preimage _ (isOpen_Iio (a := Real.exp ε))
  have hi : P.ρ (A.prod A) (vec (1 : Matrix X X ℂ_[p])) < Real.exp ε := by
    rw [price_one, Real.one_lt_exp_iff]
    exact hε
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hi)
  refine ⟨r / 2, half_pos hr, fun E hE => le_of_lt (h ?_)⟩
  rw [Metric.mem_ball, dist_eq_norm]
  rw [show vec (1 + E) - vec (1 : Matrix X X ℂ_[p]) = vec E by
    ext ⟨i,j⟩; simp [vec]]
  rw [← vectorSupNorm_eq_norm]
  exact hE.le.trans_lt (half_lt_self hr)

/-- At a full-row-rank matrix, bound the increase in price under
a small entrywise perturbation. The radius is uniform over *all*
hub layouts and all matrices with the given inverse bound. -/
theorem price_near [DecidableEq D] (P : NonarchimedeanPrice ℂ_[p] θ)
    (A : Layout Plane X) {ε B : ℝ} (hε : 0 < ε) (hB : 0 < B) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (H : Layout Plane D) (T S : Matrix D X ℂ_[p])
      (R : Matrix X D ℂ_[p]), T * R = 1 → EntrywiseNormBound R B →
      EntrywiseNormBound (S - T) δ →
      P.ρ (H.prod A) (vec S) ≤ P.ρ (H.prod A) (vec T) * Real.exp ε := by
  classical
  obtain ⟨r, hr, hu⟩ := price_near_one P A hε
  refine ⟨r / B, div_pos hr hB, ?_⟩
  intro H T S R hTR hR h
  have hn := hR.mul h
  rw [mul_div_cancel₀ _ hB.ne'] at hn
  have ht := price_mul P H A A T (1 + R * (S - T))
  rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, hTR, Matrix.one_mul,
    add_sub_cancel] at ht
  exact ht.trans (mul_le_mul_of_nonneg_left (hu _ hn) (P.nonneg ..))

end
end SectionConjecture.LogBound.Hubs
