import SectionConjecture.LogBound.Extension.Cocycle

/-!
# The vertical factorial sequence

§10, the finite-place paragraph following (10.2). We take the limit
of a vertical coordinate on factorial multiples divided by the same
factorial as in the given abelian logarithm. All smallness conditions
refer to the projection. They do not require compactness of the
vector extension.
-/

open Filter Topology SAV IsUltrametricDist

namespace SectionConjecture.LogBound.Vertical

open AV AV.Local

noncomputable section

variable {k : Type} [Field k] {L : Type} [NormedField L] [Algebra k L]
  {G : AbVar k} {O : OriginChart G}
  {B : Type} [AddCommGroup B] {π : B →+ G.Point L} {f : B → L}
  {P : G.Point L} {z : O.R → L} {s : Finset O.R}

/-- A given abelian logarithm supplies the returns used in the local
estimates, even when the coefficient field is incomplete. -/
theorem returns_of_log (hz : O.HasLog P z) : Returns O P := by
  obtain ⟨v, hv, hl⟩ := hz
  intro s r hr
  have he : ∀ᶠ n in atTop, ∀ a ∈ s, ‖v n a - O.atZero L a‖ < r :=
    (eventually_all_finset s).mpr fun a _ =>
      (tendsto_iff_norm_sub_tendsto_zero.mp (hl a).1).eventually_lt_const hr
  obtain ⟨n, hn, hu⟩ := (hv.and he).exists
  exact ⟨n.factorial, v n, Nat.factorial_pos _, hn, hu⟩

/-- The sequence in a vertical coordinate before taking limits. -/
def divided (f : B → L) (Y : B) (n : ℕ) := f (n.factorial • Y) / (n.factorial : L)

variable [IsUltrametricDist L] [CharZero L] {p : ℕ}

namespace Coordinate

variable (w : Coordinate O π f)

include w in
/-- Uniform estimate on a neighbourhood in the quotient, valid for
all positive multiples at once. -/
theorem scaled (F : ScaledLaw O L s) (hs : Algebra.adjoin k (s : Set O.R) = ⊤) :
    ∃ r D : ℝ, 0 < r ∧ 0 ≤ D ∧
      ∀ t : ℝ, 0 ≤ t → t ≤ r → ∀ (Y : B) (x : O.R →ₐ[k] L),
      O.toChart.point x = π Y → Near s (O.atZero L) x t → ∀ n : ℕ,
      ‖f (n • Y) - (n : L) * f Y‖ ≤ D * ‖(n : L)‖ * t ^ 2 := by
  obtain ⟨r, K, hr, hk, h⟩ := w.quadratic hs
  obtain ⟨r', hr', hF, hd⟩ := F.small_radius
  have hp := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr F.hp.ne_zero : (F.prime : L) ≠ 0)
  refine ⟨min r r', K / ‖(F.prime : L)‖, by positivity, by positivity, ?_⟩
  intro t ht ht' Y x hx hx' n
  have h₁ := ht'.trans (min_le_right _ _)
  have h₂ := (mul_le_mul_of_nonneg_left h₁ F.positive.le).trans hd
  choose y hy using F.toLaw.scaled F.hp F.hv F.positive.le F.bound ht (h₁.trans hF) h₂ hx'
  have hq : Quadratic (fun m : ℕ => f (m • Y)) (K * t ^ 2) := by
    intro a i j
    have hs' (b : ℕ) : Near s (O.atZero L) (y (b * a)) (‖(a : L)‖ * t) := by
      apply (hy (b * a)).2.1.mono
      rw [Nat.cast_mul, norm_mul, mul_assoc]
      exact mul_le_of_le_one_left (by positivity) (norm_natCast_le_one L b)
    have he (b : ℕ) : O.toChart.point (y (b * a)) = π ((b * a) • Y) := by
      rw [(hy _).1, hx, map_nsmul]
    have har : ‖(a : L)‖ * t ≤ r := (mul_le_of_le_one_left ht (norm_natCast_le_one L a)).trans
      (ht'.trans (min_le_left _ _))
    dsimp only
    rw [add_mul, add_smul]
    exact (h _ (by positivity) har _ _ _ _ (he i) (he j) (hs' i) (hs' j)).trans_eq (by ring)
  have hzero : f ((0 : ℕ) • Y) = 0 := by simp [w.zero]
  have he : K * t ^ 2 ≤ K / ‖(F.prime : L)‖ * t ^ 2 * ‖(F.prime : L)‖ := by
    rw [mul_right_comm, div_mul_cancel₀ _ hp.ne']
  have hfinal := hq.scaled hzero (by positivity) F.hp F.hv (by positivity) he n
  simpa only [one_smul, mul_right_comm _ (t ^ 2)] using hfinal

include w in
/-- §10, existence of the vertical Cauchy sequence. For m ≥ n the
ratio m! / n! need not be a p-adic unit. Its norm cancels against the
factor obtained by the estimate for multiples. -/
theorem cauchy (hp : p.Prime) (hv : ‖(p : L)‖ < 1) (Y : B)
    (hY : Returns O (π Y)) : CauchySeq (divided f Y) := by
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := k) (A := O.R)
  obtain ⟨F⟩ := scaledLaw O hp hv hs
  obtain ⟨u⟩ := F.orbit_of_returns hY
  obtain ⟨r, D, hr, hD, h⟩ := w.scaled F hs
  have ht := factorial_limit hp hv
  refine Metric.cauchySeq_iff'.mpr ?_
  intro ε hε
  have h₁ := (ht.const_mul u.C).eventually_lt_const (by rwa [mul_zero] : u.C * 0 < r)
  have h₂ := (ht.const_mul (D * u.C ^ 2)).eventually_lt_const
    (by rwa [mul_zero] : D * u.C ^ 2 * 0 < ε)
  obtain ⟨n, hn, hx, hsmall, hεn⟩ := (u.point.and (u.small.and (h₁.and h₂))).exists
  refine ⟨n, fun m hm => ?_⟩
  obtain ⟨q, hq⟩ := Nat.factorial_dvd_factorial hm
  have hnL : (n.factorial : L) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hqL : (q : L) ≠ 0 := Nat.cast_ne_zero.mpr
    (right_ne_zero_of_mul (hq ▸ Nat.factorial_ne_zero m : n.factorial * q ≠ 0))
  have he := h _ (mul_nonneg u.nonneg (norm_nonneg _)) hsmall.le (n.factorial • Y)
    (u.u n) (by rw [map_nsmul, hn]) hx q
  apply lt_of_le_of_lt _ hεn
  have hid : divided f Y m - divided f Y n =
      (f (q • n.factorial • Y) - (q : L) * f (n.factorial • Y)) /
        ((n.factorial : L) * q) := by
    unfold divided
    rw [hq, Nat.cast_mul, ← mul_smul, mul_comm q]
    field_simp
  rw [dist_eq_norm_sub, hid, norm_div, norm_mul, div_le_iff₀ (by positivity)]
  exact he.trans_eq (by ring)

end Coordinate
end
end SectionConjecture.LogBound.Vertical
