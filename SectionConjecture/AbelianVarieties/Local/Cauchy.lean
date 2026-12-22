import SectionConjecture.AbelianVarieties.Local.Orbit

/-!
# Cauchy estimate for the local logarithm

For m ≥ n, compare the two chart lifts using the law for the multiplier
m! / n!. Its norm cancels when dividing the error by |m!|.
-/

open SAV Filter Topology
open scoped TensorProduct

namespace SectionConjecture.AV.Local

noncomputable section

variable {k : Type} [Field k] {L : Type} [NormedField L] [Algebra k L]
  {R : Type} [CommRing R] [Algebra k R] {G : AbVar k}

variable {O : OriginChart G} {s : Finset O.R} {x y : O.R →ₐ[k] L} {t r c : ℝ}

open IsUltrametricDist

variable [IsUltrametricDist L] [CharZero L]

variable {p : ℕ} {P Q : G.Point L}

namespace Orbit

variable (u : Orbit O s P) (F : ScaledLaw O L s)

/-- One normalized coordinate of the factorial sequence. -/
def value (a : O.R) (n : ℕ) : L := (u.u n a - O.atZero L a) / (n.factorial : L)

/-- The bound is independent of how far out the second index lies. -/
theorem rate {n m : ℕ} (hnm : n ≤ m)
    (hn : O.toChart.point (u.u n) = n.factorial • P)
    (hm : O.toChart.point (u.u m) = m.factorial • P)
    (hr : u.C * ‖(n.factorial : L)‖ ≤ F.radius)
    (hd : F.D * (u.C * ‖(n.factorial : L)‖) ≤ 1)
    (hx : Near s (O.atZero L) (u.u n) (u.C * ‖(n.factorial : L)‖))
    {a : O.R} (ha : a ∈ s) :
    dist (u.value a m) (u.value a n) ≤ F.D * u.C ^ 2 * ‖(n.factorial : L)‖ := by
  obtain ⟨q, hq⟩ := Nat.factorial_dvd_factorial hnm
  have ht := mul_nonneg u.nonneg (norm_nonneg (n.factorial : L))
  obtain ⟨z, hz, _, he⟩ := F.toLaw.scaled F.hp F.hv F.positive.le F.bound ht hr hd hx q
  have heq : z = u.u m := O.toChart.point_injective (by
    rw [hz, hm, hn, ← mul_smul, mul_comm q, hq])
  have hq' : q ≠ 0 := by
    intro h
    rw [h, mul_zero] at hq
    exact Nat.factorial_ne_zero _ hq
  have hqL : (q : L) ≠ 0 := Nat.cast_ne_zero.mpr hq'
  have hnL : (n.factorial : L) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hdif : u.value a m - u.value a n =
      (u.u m a - O.atZero L a - (q : L) * (u.u n a - O.atZero L a)) /
        ((n.factorial : L) * q) := by
    unfold value
    rw [hq, Nat.cast_mul]
    field_simp
  rw [dist_eq_norm_sub, hdif, norm_div, norm_mul,
    div_le_iff₀ (by positivity : 0 < ‖(n.factorial : L)‖ * ‖(q : L)‖)]
  rw [heq] at he
  exact (he a ha).trans_eq (by ring)

include F in
theorem cauchy {a : O.R} (ha : a ∈ s) : CauchySeq (u.value a) := by
  refine Metric.cauchySeq_iff'.mpr ?_
  intro ε hε
  obtain ⟨r, hr, hr', hd⟩ := F.small_radius
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp u.point
  have ht := factorial_limit F.hp F.hv
  have h₁ := (ht.const_mul u.C).eventually (gt_mem_nhds (by rwa [mul_zero] : u.C * 0 < r))
  have h₂ := (ht.const_mul (F.D * u.C ^ 2)).eventually
    (gt_mem_nhds (by rwa [mul_zero] : F.D * u.C ^ 2 * 0 < ε))
  obtain ⟨n, hn, hx, hrn, hen⟩ := ((eventually_ge_atTop n₀).and
    (u.small.and (h₁.and h₂))).exists
  have hl : u.C * ‖(n.factorial : L)‖ ≤ r := le_of_lt hrn
  have hd' := (mul_le_mul_of_nonneg_left hl F.positive.le).trans hd
  exact ⟨n, fun m hm => (u.rate F hm (hn₀ n hn) (hn₀ m (hn.trans hm))
    (hl.trans hr') hd' hx ha).trans_lt hen⟩

omit [CharZero L] in
theorem converges (hp : p.Prime) (hv : ‖(p : L)‖ < 1) {a : O.R} (ha : a ∈ s) :
    Tendsto (fun n => u.u n a) atTop (𝓝 (O.atZero L a)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (by simpa using (factorial_limit hp hv).const_mul u.C :
      Tendsto (fun n : ℕ => u.C * ‖(n.factorial : L)‖) atTop (𝓝 0))
  filter_upwards [u.small] with n hn using hn a ha

end Orbit

end
end SectionConjecture.AV.Local
