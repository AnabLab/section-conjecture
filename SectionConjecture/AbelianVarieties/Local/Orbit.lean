import SectionConjecture.AbelianVarieties.Local.Scaling
import SectionConjecture.AbelianVarieties.Local.Recurrence

/-!
# Factorial multiples in the origin chart

A single small multiple gives lifts of all sufficiently large factorial
multiples. Their coordinate differences are O(|n!|) on the chosen list.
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

omit [Algebra k L] [CharZero L] in
theorem factorial_limit (hp : p.Prime) (hv : ‖(p : L)‖ < 1) :
    Tendsto (fun n : ℕ => ‖(n.factorial : L)‖) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  obtain ⟨k, hk⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hv).eventually
    (gt_mem_nhds hε)).exists
  filter_upwards [eventually_ge_atTop (p ^ k)] with n hn
  obtain ⟨q, hq⟩ := Nat.dvd_factorial (pow_pos hp.pos k) hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), hq, Nat.cast_mul,
    norm_mul, Nat.cast_pow, norm_pow]
  exact (mul_le_of_le_one_right (by positivity) (norm_natCast_le_one L q)).trans_lt hk

/-- Data controlling all integer multiples on a fixed small ball. -/
structure ScaledLaw (O : OriginChart G) (L : Type) [NormedField L] [Algebra k L]
    (s : Finset O.R) extends Law O L s where
  prime : ℕ
  hp : prime.Prime
  hv : ‖(prime : L)‖ < 1
  D : ℝ
  positive : 0 < D
  bound : K ≤ D * ‖(prime : L)‖

omit [IsUltrametricDist L] in
theorem Law.scale (F : Law O L s) (hp : p.Prime) (hv : ‖(p : L)‖ < 1) :
    Nonempty (ScaledLaw O L s) := by
  have hu : 0 < ‖(p : L)‖ := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hp.ne_zero)
  let D := F.K / ‖(p : L)‖ + 1
  have hk := F.nonneg
  refine ⟨⟨F, p, hp, hv, D, by unfold D; positivity, ?_⟩⟩
  rw [show D = _ from rfl, add_mul, div_mul_cancel₀ _ hu.ne', one_mul]
  exact le_add_of_nonneg_right hu.le

/-- One sequence of actual lifts, with one growth constant on the chosen
coordinates. -/
structure Orbit (O : OriginChart G) (s : Finset O.R) (P : G.Point L) where
  u : ℕ → (O.R →ₐ[k] L)
  C : ℝ
  nonneg : 0 ≤ C
  point : ∀ᶠ n in atTop, O.toChart.point (u n) = n.factorial • P
  small : ∀ᶠ n in atTop, Near s (O.atZero L) (u n) (C * ‖(n.factorial : L)‖)

/-- A return to every coordinate neighbourhood of zero. -/
def Returns (O : OriginChart G) (P : G.Point L) : Prop :=
  ∀ (s : Finset O.R) (r : ℝ), 0 < r →
    ∃ (m : ℕ) (x : O.R →ₐ[k] L), 0 < m ∧ O.toChart.point x = m • P ∧
      ∀ t ∈ s, ‖x t - O.atZero L t‖ < r

omit [CharZero L] [IsUltrametricDist L] in
theorem returns [ProperSpace L] (O : OriginChart G) (P : G.Point L) : Returns O P :=
  fun s _ hr => small_multiple O P s hr

namespace ScaledLaw

variable (F : ScaledLaw O L s)

omit [CharZero L] [IsUltrametricDist L] in
theorem small_radius : ∃ r : ℝ, 0 < r ∧ r ≤ F.radius ∧ F.D * r ≤ 1 := by
  have hp := F.pos
  have hd := F.positive
  refine ⟨min F.radius (1 / F.D), by positivity, min_le_left _ _, ?_⟩
  rw [mul_comm]
  exact (le_div_iff₀ hd).mp (min_le_right _ _)

include F in
theorem orbit_of_returns (hP : Returns O P) : Nonempty (Orbit O s P) := by
  classical
  obtain ⟨r, hr, hr', hd⟩ := F.small_radius
  obtain ⟨m, x, hm, hx, hnear⟩ := hP s r hr
  have mx : Near s (O.atZero L) x r := fun a ha => (hnear a ha).le
  have hn : 0 < ‖(m : L)‖ := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hm.ne')
  choose v hv using F.toLaw.scaled F.hp F.hv F.positive.le F.bound hr.le hr' hd mx
  let u (n : ℕ) := v (n.factorial / m)
  refine ⟨⟨u, r / ‖(m : L)‖, by positivity, ?_, ?_⟩⟩
  · filter_upwards [eventually_ge_atTop m] with n h
    rw [show u n = v (n.factorial / m) from rfl, (hv _).1, hx, ← mul_smul,
      Nat.div_mul_cancel (Nat.dvd_factorial hm h)]
  · filter_upwards [eventually_ge_atTop m] with n h
    have hdiv := Nat.div_mul_cancel (Nat.dvd_factorial hm h)
    have he : r / ‖(m : L)‖ * ‖(n.factorial : L)‖ = ‖((n.factorial / m : ℕ) : L)‖ * r := by
      have hn' := congrArg (fun a : ℕ => ‖(a : L)‖) hdiv
      simp only [Nat.cast_mul, norm_mul] at hn'
      rw [← hn']
      field_simp
    rw [he]
    exact (hv _).2.1

include F in
theorem orbit [ProperSpace L] (P : G.Point L) : Nonempty (Orbit O s P) :=
  F.orbit_of_returns (returns O P)

end ScaledLaw

end
end SectionConjecture.AV.Local
