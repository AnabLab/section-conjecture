import SectionConjecture.LogBound.SmallDivision.Variation
import SectionConjecture.LogBound.Division.Tower
import SectionConjecture.LogBound.Division.Relift

/-!
# The vertical discrepancy of dyadic division is Lipschitz on a disk

Proof-Bands §15 and (12.5)–(12.6). Divide a point `x` of a fixed disk by `2 ^ N` inside the
disk. The vertical entries of the divided tuple involve the discrepancy
`s.values (2 ^ N • V.map (root N x) s - V.map x s)` of the section through zero.

Telescoping over the intermediate roots writes it as a sum of one doubling step of the fixed
law, at each root:
`-∑ l < N, 2 ^ l • doubling (root (l + 1) x)` (`Disk.values_eq`). Each step is a quotient of
regular functions, whose denominator is the fixed doubling denominator. Assume it is bounded below
on the disk. Then every step is Lipschitz with one constant. Division by `2 ^ l` is an isometry
(`Disk.near_roots`), and `‖2 ^ l‖ ≤ 1` in an ultrametric field. So the discrepancy is Lipschitz
in the undivided point, uniformly in the depth `N` (`Disk.values_lipschitz`).
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SmallDivision

noncomputable section

open SAV AV AV.Local Vertical Division MvPolynomial

variable {k : Type} [Field k] {L : Type} [NormedField L] [Algebra k L]
  {G : AbVar k} {O : OriginChart G}

/-- The correction of one doubling step of the fixed law at a point. On the open where the
doubling denominator is a unit, it is the vector `w` of `Computes`. -/
def doubling {n : ℕ} {V : Family G n} {s : V.Normalized O} {σ : Type} {u : σ → O.R}
    (T : Tower s u) (y : O.R →ₐ[k] L) : Fin n → L :=
  fun i => aeval (y ∘ u) (T.law.shift i) / aeval (y ∘ u) T.law.den

namespace Disk

variable (B : Disk O L)

/-- Every regular function is bounded on the disk. -/
theorem bounded (f : O.R) : ∃ M : ℝ, 0 ≤ M ∧ ∀ y : B.Point, ‖y.val f‖ ≤ M := by
  obtain ⟨K, hK, h⟩ := regular_bound (O.atZero L) B.spans f
  refine ⟨‖O.atZero L f‖ + K * B.r, add_nonneg (norm_nonneg _) (mul_nonneg hK B.pos.le),
    fun y => ?_⟩
  have hy := h B.r B.pos.le B.small y.val y.property
  calc ‖y.val f‖ = ‖(y.val f - O.atZero L f) + O.atZero L f‖ := by rw [sub_add_cancel]
    _ ≤ ‖y.val f - O.atZero L f‖ + ‖O.atZero L f‖ := norm_add_le _ _
    _ ≤ ‖O.atZero L f‖ + K * B.r := by linarith

/-- Every regular function is Lipschitz on the disk, with one constant for all pairs of points. -/
theorem regular_lipschitz (f : O.R) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 0 ≤ t → ∀ y y' : B.Point, Near B.s y.val y'.val t →
      ‖y'.val f - y.val f‖ ≤ K * t := by
  have hf : f ∈ Algebra.adjoin k (B.s : Set O.R) := by simp [B.spans]
  induction hf using Algebra.adjoin_induction with
  | mem x hx => exact ⟨1, zero_le_one, fun t _ y y' h => by rw [one_mul]; exact h x hx⟩
  | algebraMap a => exact ⟨0, le_rfl, fun t _ y y' _ => by simp⟩
  | add x z _ _ hx hz =>
    obtain ⟨K₁, h₁, hk₁⟩ := hx
    obtain ⟨K₂, h₂, hk₂⟩ := hz
    refine ⟨K₁ + K₂, add_nonneg h₁ h₂, fun t ht y y' h => ?_⟩
    rw [map_add, map_add, add_sub_add_comm, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hk₁ t ht y y' h) (hk₂ t ht y y' h))
  | mul x z _ _ hx hz =>
    obtain ⟨K₁, h₁, hk₁⟩ := hx
    obtain ⟨K₂, h₂, hk₂⟩ := hz
    obtain ⟨M₁, hM₁, hm₁⟩ := B.bounded x
    obtain ⟨M₂, hM₂, hm₂⟩ := B.bounded z
    refine ⟨K₁ * M₂ + M₁ * K₂, add_nonneg (mul_nonneg h₁ hM₂) (mul_nonneg hM₁ h₂),
      fun t ht y y' h => ?_⟩
    have he : y'.val (x * z) - y.val (x * z) =
        (y'.val x - y.val x) * y'.val z + y.val x * (y'.val z - y.val z) := by
      rw [map_mul, map_mul]
      ring
    rw [he]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    calc ‖y'.val x - y.val x‖ * ‖y'.val z‖ + ‖y.val x‖ * ‖y'.val z - y.val z‖
        ≤ K₁ * t * M₂ + M₁ * (K₂ * t) :=
          add_le_add (mul_le_mul (hk₁ t ht y y' h) (hm₂ y') (norm_nonneg _)
            (mul_nonneg h₁ ht)) (mul_le_mul (hm₁ y) (hk₂ t ht y y' h) (norm_nonneg _) hM₁)
      _ = (K₁ * M₂ + M₁ * K₂) * t := by ring

/-- A quotient of regular functions is Lipschitz on the disk if its denominator is bounded below
there. -/
theorem div_lipschitz (S Q : O.R) {c : ℝ} (hc : 0 < c) (hQ : ∀ y : B.Point, c ≤ ‖y.val Q‖) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 0 ≤ t → ∀ y y' : B.Point, Near B.s y.val y'.val t →
      ‖y'.val S / y'.val Q - y.val S / y.val Q‖ ≤ K * t := by
  obtain ⟨K₁, h₁, hk₁⟩ := B.regular_lipschitz S
  obtain ⟨K₂, h₂, hk₂⟩ := B.regular_lipschitz Q
  obtain ⟨M₁, hM₁, hm₁⟩ := B.bounded S
  obtain ⟨M₂, hM₂, hm₂⟩ := B.bounded Q
  refine ⟨(K₁ * M₂ + M₁ * K₂) / c ^ 2, by positivity, fun t ht y y' h => ?_⟩
  have hy := norm_pos_iff.mp (hc.trans_le (hQ y))
  have hy' := norm_pos_iff.mp (hc.trans_le (hQ y'))
  have he : y'.val S * y.val Q - y'.val Q * y.val S =
      (y'.val S - y.val S) * y.val Q - y.val S * (y'.val Q - y.val Q) := by ring
  have hn : ‖y'.val S * y.val Q - y'.val Q * y.val S‖ ≤ (K₁ * M₂ + M₁ * K₂) * t := by
    rw [he]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    calc ‖y'.val S - y.val S‖ * ‖y.val Q‖ + ‖y.val S‖ * ‖y'.val Q - y.val Q‖
        ≤ K₁ * t * M₂ + M₁ * (K₂ * t) :=
          add_le_add (mul_le_mul (hk₁ t ht y y' h) (hm₂ y) (norm_nonneg _)
            (mul_nonneg h₁ ht)) (mul_le_mul (hm₁ y) (hk₂ t ht y y' h) (norm_nonneg _) hM₁)
      _ = (K₁ * M₂ + M₁ * K₂) * t := by ring
  have hd : c ^ 2 ≤ ‖y'.val Q‖ * ‖y.val Q‖ := by
    rw [sq]
    exact mul_le_mul (hQ y') (hQ y) hc.le (norm_nonneg _)
  rw [div_sub_div _ _ hy' hy, norm_div, norm_mul, div_le_iff₀ (by positivity)]
  calc ‖y'.val S * y.val Q - y'.val Q * y.val S‖ ≤ (K₁ * M₂ + M₁ * K₂) * t := hn
    _ = (K₁ * M₂ + M₁ * K₂) / c ^ 2 * t * c ^ 2 := by field_simp
    _ ≤ (K₁ * M₂ + M₁ * K₂) / c ^ 2 * t * (‖y'.val Q‖ * ‖y.val Q‖) :=
      mul_le_mul_of_nonneg_left hd (by positivity)

variable [IsUltrametricDist L] [CharZero L] (hc : B.CompleteMultiples) {p : ℕ} (ho : Odd p)
  (hv : ‖(p : L)‖ < 1)

theorem root_zero (x : B.Point) : B.root hc ho hv 0 x = x := by
  have h := B.mult_root hc ho hv 0 x
  rwa [pow_zero, B.mult_one] at h

variable {n : ℕ} {V : Family G n} (s : V.Normalized O) {σ : Type} {u : σ → O.R}
  (T : Tower s u)

/-- One doubling step from the root at depth `l + 1` to the root at depth `l`. -/
theorem doubling_step (x : B.Point) (l : ℕ)
    (hu : IsUnit (aeval ((B.root hc ho hv (l + 1) x).val ∘ u) T.law.den)) :
    V.ι L (doubling T (B.root hc ho hv (l + 1) x).val) =
      V.map (B.root hc ho hv l x).val s.val - 2 • V.map (B.root hc ho hv (l + 1) x).val s.val := by
  obtain ⟨p', w, hp, hw, -, hsh⟩ := T.computes.apply (B.root hc ho hv (l + 1) x).val hu
  have h2 : 2 • O.toChart.point (B.root hc ho hv (l + 1) x).val =
      O.toChart.point (B.root hc ho hv l x).val := by
    have h := B.point_root hc ho hv 1 (B.root hc ho hv l x)
    rwa [← B.root_add, pow_one] at h
  have hpt : p' = (B.root hc ho hv l x).val := O.toChart.point_injective (hp.symm.trans h2)
  have hwe : doubling T (B.root hc ho hv (l + 1) x).val = w := by
    funext i
    rw [doubling, hsh i]
    exact mul_div_cancel_left₀ _ hu.ne_zero
  rw [hwe, hw, hpt]

/-- Telescoping over the intermediate roots. -/
theorem doubling_sum (hu : ∀ y : B.Point, IsUnit (aeval (y.val ∘ u) T.law.den))
    (x : B.Point) (N : ℕ) :
    V.ι L (∑ l ∈ Finset.range N, ((2 ^ l : ℕ) : L) • doubling T (B.root hc ho hv (l + 1) x).val) =
      V.map x.val s.val - 2 ^ N • V.map (B.root hc ho hv N x).val s.val := by
  induction N with
  | zero => simp [B.root_zero hc ho hv]
  | succ N ih =>
    rw [Finset.sum_range_succ, map_add, ih, Nat.cast_smul_eq_nsmul, map_nsmul,
      B.doubling_step hc ho hv s T x N (hu _), smul_sub, ← mul_smul, ← pow_succ]
    abel

/-- The discrepancy of division by `2 ^ N` is minus the weighted sum of the doubling steps. -/
theorem values_eq (hu : ∀ y : B.Point, IsUnit (aeval (y.val ∘ u) T.law.den))
    (x : B.Point) (N : ℕ) :
    s.values (2 ^ N • V.map (B.root hc ho hv N x).val s.val - V.map x.val s.val) =
      -∑ l ∈ Finset.range N, ((2 ^ l : ℕ) : L) • doubling T (B.root hc ho hv (l + 1) x).val := by
  rw [← neg_sub, ← B.doubling_sum hc ho hv s T hu x N, ← map_neg, s.on_kernel]

/-- **The discrepancy is Lipschitz.** If the doubling denominator is bounded below on the disk,
the discrepancy of division by `2 ^ N` is Lipschitz in the undivided point, with one constant
for every depth `N`. -/
theorem values_lipschitz {c : ℝ} (hc' : 0 < c)
    (hden : ∀ y : B.Point, c ≤ ‖aeval (y.val ∘ u) T.law.den‖) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 0 < t → ∀ (N : ℕ) (x x' : B.Point),
      Near B.s x.val x'.val t → ∀ i,
      ‖s.values (2 ^ N • V.map (B.root hc ho hv N x').val s.val - V.map x'.val s.val) i -
        s.values (2 ^ N • V.map (B.root hc ho hv N x).val s.val - V.map x.val s.val) i‖ ≤
          K * t := by
  have hu (y : B.Point) : IsUnit (aeval (y.val ∘ u) T.law.den) :=
    (norm_pos_iff.mp (hc'.trans_le (hden y))).isUnit
  have hq (y : B.Point) (P : MvPolynomial σ k) : aeval (y.val ∘ u) P = y.val (aeval u P) :=
    (comp_aeval_apply u y.val P).symm
  have hd (y : B.Point) : c ≤ ‖y.val (aeval u T.law.den)‖ := by
    rw [← hq]
    exact hden y
  choose K hK hk using fun i : Fin n =>
    B.div_lipschitz (aeval u (T.law.shift i)) (aeval u T.law.den) hc' hd
  refine ⟨∑ i, K i, Finset.sum_nonneg fun i _ => hK i, fun t ht N x x' h i => ?_⟩
  rw [B.values_eq hc ho hv s T hu, B.values_eq hc ho hv s T hu, Pi.neg_apply, Pi.neg_apply,
    neg_sub_neg, Finset.sum_apply, Finset.sum_apply, ← Finset.sum_sub_distrib]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (mul_nonneg (Finset.sum_nonneg fun i _ => hK i) ht.le) fun l _ => ?_
  rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_sub, norm_mul]
  have hl := (B.near_roots hc ho hv (l + 1) x x' ht).mpr h
  have h1 := hk i t ht.le _ _ hl
  have h2 : ‖doubling T (B.root hc ho hv (l + 1) x).val i -
      doubling T (B.root hc ho hv (l + 1) x').val i‖ ≤ K i * t := by
    rw [norm_sub_rev]
    simp only [doubling, hq]
    exact h1
  calc ‖((2 ^ l : ℕ) : L)‖ * ‖doubling T (B.root hc ho hv (l + 1) x).val i -
        doubling T (B.root hc ho hv (l + 1) x').val i‖ ≤ 1 * (K i * t) :=
        mul_le_mul (IsUltrametricDist.norm_natCast_le_one L _) h2 (norm_nonneg _) zero_le_one
    _ ≤ (∑ i, K i) * t := by
      rw [one_mul]
      exact mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun j _ => hK j) (Finset.mem_univ i)) ht.le

end Disk

end
end SectionConjecture.LogBound.SmallDivision
