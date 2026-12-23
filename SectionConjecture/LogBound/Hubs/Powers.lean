import SectionConjecture.LogBound.Hubs.Exponential
import SectionConjecture.LogBound.Hubs.Operator

/-!
# A polynomial test from the local price law

Lemma 23.4 (`thm:actual`), multiplicity argument. With a fixed
tolerance one can first approximate the single row at that
tolerance. Take its polynomial array to tensor power `k*m`, where
`k` pays for the disk radius. The sum law uses a width chosen at
the current hub position and the power law is exact.
-/

open Filter Topology

namespace SectionConjecture.LogBound.Hubs

noncomputable section

open OAI.NumberTheory.Transcendence
open Schanuel.ThermalPrice PadicSchanuel.LocalWeights
open Tensor Tensor.Flat UltrametricAbsoluteValue
open scoped Matrix

open UnitGrid MvPolynomial

variable {p b : ℕ} [Fact p.Prime] {θ ε C : ℝ}
  {X : Type} [Fintype X] [Nonempty X]

/-- Pay for the loss of one inverse radius per multiplicity by a
fixed multiple of the tensor exponent. -/
theorem pay_radius {r d : ℝ} (hr : 0 < r) (hd : d ∈ Set.Ioo (0 : ℝ) 1) (θ : ℝ) :
    ∃ k : ℕ, r⁻¹ ^ θ * d ^ k ∈ Set.Ioo (0 : ℝ) 1 := by
  have hu := (tendsto_pow_atTop_nhds_zero_of_lt_one hd.1.le hd.2).const_mul (r⁻¹ ^ θ)
  rw [mul_zero] at hu
  obtain ⟨k, hk⟩ := (hu.eventually (gt_mem_nhds zero_lt_one)).exists
  exact ⟨k, mul_pos (Real.rpow_pos_of_pos (inv_pos.mpr hr) _) (pow_pos hd.1 _), hk⟩

private theorem scale_power {r d a s c : ℝ} {k m : ℕ} (ht : 0 < θ)
    (hr : 0 < r) (hc : 0 ≤ c) (hcr : c * r ^ m ≤ 1)
    (hs : 0 ≤ s) (hsa : s ≤ d * a) :
    c ^ θ * s ^ (k*m) ≤ (r⁻¹ ^ θ * d ^ k) ^ m * a ^ (k*m) := by
  have h : c ≤ r⁻¹ ^ m := by
    rw [inv_pow, ← one_div, le_div_iff₀ (pow_pos hr _)]
    exact hcr
  calc
    _ ≤ (r⁻¹ ^ m) ^ θ * (d * a) ^ (k*m) :=
      mul_le_mul (Real.rpow_le_rpow hc h ht.le) (pow_le_pow_left₀ hs hsa _)
        (pow_nonneg hs _) (Real.rpow_nonneg (pow_nonneg (by positivity) _) _)
    _ = _ := by
      rw [mul_pow d a, mul_pow (r⁻¹ ^ θ) (d ^ k), Real.rpow_pow_comm (inv_nonneg.mpr hr.le),
        ← pow_mul,
        mul_assoc]

variable (P : NonarchimedeanPrice ℂ_[p] θ) (L : Layout Plane X)

/-- Use the sum law above the width of the current layout. The
same width works for every tensor power, including power zero. -/
theorem common_width : ∃ u : ℝ, 0 < u ∧ ∀ (l n : ℕ)
    (z : Fin n → (Fin l → X) → ℂ_[p]),
    P.ρ (L.pow l) (∑ i, z i) ^ u⁻¹ ≤ ∑ i, P.ρ (L.pow l) (z i) ^ u⁻¹ := by
  let s := insert 0 L.finite_supp.toFinset
  have hs : L.supp ⊆ s := by
    intro i hi
    simp [s, hi]
  have h : 0 < max 1 (width s) := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  exact ⟨_, h, fun l _ z => P.sum (Finset.insert_nonempty ..) ((L.supp_pow l).trans hs)
    h (le_max_right ..) z⟩

omit [Fintype X] [Nonempty X] in
private theorem array_degree {D : ℕ} {F : X → MvPolynomial (Fin b) ℂ_[p]}
    (hF : ∀ i, (F i).totalDegree ≤ D) (l : ℕ) (j : Fin l → X) :
    (tpow F l j).totalDegree ≤ D * l := by
  calc
    _ ≤ ∑ i : Fin l, (F (j i)).totalDegree := totalDegree_finsetProd _ _
    _ ≤ ∑ _i : Fin l, D := Finset.sum_le_sum fun _ _ => hF _
    _ = _ := by simp [Nat.mul_comm]

omit [Fintype X] [Nonempty X] in
private theorem array_eval (F : X → MvPolynomial (Fin b) ℂ_[p])
    (l : ℕ) (y : Fin b → ℂ_[p]) :
    (fun j => eval y (tpow F l j)) = tpow (fun i => eval y (F i)) l := by
  ext j
  simp [tpow]
/-- Suppression of the local price on the bad disks gives the
required polynomial probes, using the exact tensor power law.
The centre of the peak and the polynomial itself may depend on
the hub position. -/
theorem price_probes {f : Reading (Torus p b) C} {h d : ℝ} {ρ : ℂ_[p]}
    {D k : ℕ} (hr : 0 < ‖ρ‖ ∧ ‖ρ‖ < 1)
    (hk : ‖ρ‖⁻¹ ^ θ * d ^ k ∈ Set.Ioo (0 : ℝ) 1)
    (x : Torus p b) (F : X → MvPolynomial (Fin b) ℂ_[p])
    (hF : ∀ i, (F i).totalDegree ≤ D)
    (hx : 0 < P.ρ L (fun i => eval (fun j => (x j).val) (F i)))
    (hb : ∀ z, f.value z h + ε < f.target h → ∀ y : Fin b → ℂ_[p],
      (∀ i, ‖y i - (z i).val‖ = ‖ρ‖) →
        P.ρ L (fun i => eval y (F i)) ≤
          d * P.ρ L (fun i => eval (fun j => (x j).val) (F i))) :
    ∃ q ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ m in atTop, Nonempty (Probe f h ε q (D*k) m) := by
  classical
  obtain ⟨u, hu, ha⟩ := common_width P L
  let r := ‖ρ‖⁻¹ ^ θ * d ^ k
  exact ⟨r ^ u⁻¹, ⟨Real.rpow_pos_of_pos hk.1 _,
    Real.rpow_lt_one hk.1.le hk.2 (inv_pos.mpr hu)⟩, Eventually.of_forall (by
    intro m
    let l := k * m
    let e := Fintype.equivFin (Fin l → X)
    let V (y : Fin b → ℂ_[p]) := fun i => eval y (F i)
    let a := P.ρ L (V (fun j => (x j).val))
    have hp : 0 < (a ^ l) ^ u⁻¹ := Real.rpow_pos_of_pos (pow_pos hx _) _
    let G := tpow F l ∘ e.symm
    let cost (w : Fin (Fintype.card (Fin l → X)) → ℂ_[p]) :=
      P.ρ (L.pow l) (w ∘ e) ^ u⁻¹ / (a ^ l) ^ u⁻¹
    have ev (y : Fin b → ℂ_[p]) :
        (fun j => eval y (G j)) ∘ e = tpow (V y) l := by
      rw [← array_eval F l]
      ext i
      simp [G]
    refine ⟨⟨_, G, fun j => ?_, cost, ?_, x, ?_, ρ, hr, ?_⟩⟩
    · rw [mul_assoc]
      exact array_degree hF l _
    · intro n w
      unfold cost
      rw [← Finset.sum_div, show (∑ i, w i) ∘ e = ∑ i, w i ∘ e by
        ext j; simp]
      exact div_le_div_of_nonneg_right (ha l n _) hp.le
    · unfold cost
      rw [ev, P.pow, div_self hp.ne']
    · intro z hz y hy c hc
      have hh := scale_power (k := k) P.tpos hr.1 (norm_nonneg _) hc (P.nonneg ..) (hb z hz y hy)
      have eq : (fun j => c * eval y (G j)) ∘ e = c • tpow (V y) l := by
        rw [← ev]; rfl
      unfold cost
      rw [eq, P.smul, P.pow, div_le_iff₀ hp, Real.rpow_pow_comm hk.1.le,
        ← Real.mul_rpow (pow_nonneg hk.1.le m) (pow_nonneg hx.le l)]
      exact Real.rpow_le_rpow
        (mul_nonneg (Real.rpow_nonneg (ν.nonneg _) _) (pow_nonneg (P.nonneg ..) _))
        hh (inv_pos.mpr hu).le)⟩

end
end SectionConjecture.LogBound.Hubs
