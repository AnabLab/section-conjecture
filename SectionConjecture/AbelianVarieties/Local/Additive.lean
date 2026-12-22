import SectionConjecture.AbelianVarieties.Local.Addition

/-!
# Additivity of the graph of the local logarithm

The normalized mixed difference tends to zero on each pure tensor.
This proves additivity over arbitrary normed fields, including the
noncomplete field of algebraic p-adic numbers in Proposition 7.4
(`prop:omit`).
-/

open SAV Filter Topology
open scoped TensorProduct

namespace SectionConjecture.AV

noncomputable section

variable {k : Type} [Field k] {L : Type} [NormedField L] [Algebra k L]
  {R : Type} [CommRing R] [Algebra k R] {G : AbVar k}
  {O : OriginChart G} {P Q : G.Point L} {z w : O.R → L}

open Local

theorem Local.mixed_limit {x y : ℕ → R →ₐ[k] L} {a : R →ₐ[k] L} {b : R → L}
    (hx : ∀ r, Tendsto (fun n => (x n r - a r) / (n.factorial : L)) atTop (𝓝 (b r)))
    (hy : ∀ r, Tendsto (fun n => y n r) atTop (𝓝 (a r))) (t : R ⊗[k] R) :
    Tendsto (fun n =>
      (pair (x n) (y n) t - pair (x n) a t - pair a (y n) t + pair a a t) / (n.factorial : L))
      atTop (𝓝 0) := by
  induction t using TensorProduct.inductionOn with
  | tmul r s =>
    have h := (hx r).mul ((hy s).sub (tendsto_const_nhds (x := a s)))
    rw [sub_self, mul_zero] at h
    refine h.congr' (Eventually.of_forall fun n => ?_)
    simp only [pair_tmul]
    ring
  | add s t hs ht =>
    have h := hs.add ht
    rw [zero_add] at h
    refine h.congr' (Eventually.of_forall fun n => ?_)
    simp only [map_add]
    ring

namespace OriginChart

theorem HasLog.add_point (h : O.HasLog P z) (h' : O.HasLog Q w) :
    O.HasLog (P + Q) (z + w) := by
  obtain ⟨x, hP, hx⟩ := h
  obtain ⟨y, hQ, hy⟩ := h'
  obtain ⟨F⟩ := addition_exists O L
  let a := O.atZero L
  have hx₀ (r) := (hx r).1
  have hy₀ (r) := (hy r).1
  have h₀ (r) : Tendsto (fun _ : ℕ => a r) atTop (𝓝 (a r)) := tendsto_const_nhds
  have hxy := pair_tendsto hx₀ hy₀
  have hden := (hxy F.den).eventually (eventually_ne_nhds F.nonzero)
  have hden₁ := (pair_tendsto hx₀ h₀ F.den).eventually (eventually_ne_nhds F.nonzero)
  have hden₂ := (pair_tendsto h₀ hy₀ F.den).eventually (eventually_ne_nhds F.nonzero)
  refine ⟨fun n => F.get (pair (x n) (y n)), ?_, fun r => ⟨?_, ?_⟩⟩
  · filter_upwards [hden, hP, hQ] with n hn hp hq
    rw [F.point_sum _ _ hn, hp, hq, smul_add]
  · have h := F.tendsto hxy r
    rw [F.right_zero _ F.nonzero] at h
    exact h
  · obtain ⟨m, v, hv⟩ := F.numerator r
    have he := (mixed_limit (fun t => (hx t).2) hy₀ v).div ((hxy F.den).pow m)
      (pow_ne_zero _ F.nonzero)
    have ht := he.add ((hx r).2.add (hy r).2)
    rw [zero_div, zero_add] at ht
    refine ht.congr' ?_
    filter_upwards [hden, hden₁, hden₂] with n hn hn₁ hn₂
    simp only [Pi.div_apply]
    dsimp only [a] at hn₁ hn₂
    rw [hv _ _ hn, hv _ _ hn₁, hv _ _ hn₂, hv _ _ F.nonzero,
      F.right_zero _ hn₁, F.left_zero _ hn₂, F.right_zero _ F.nonzero]
    simp only [sub_self, add_zero, zero_add, zero_mul, sub_zero]
    rw [div_right_comm, mul_div_cancel_right₀ _ (pow_ne_zero _ hn)]
    ring

/-- Multiplying the algebraic tuple into its connected cyclic closure,
as in the proof of Proposition 7.4 (`prop:omit`). -/
theorem HasLog.nsmul (h : O.HasLog P z) (m : ℕ) : O.HasLog (m • P) (m • z) := by
  induction m with
  | zero => rw [zero_smul, zero_smul]; exact O.hasLog_zero
  | succ m ih => rw [succ_nsmul, succ_nsmul]; exact ih.add_point h

end OriginChart

end
end SectionConjecture.AV
