import SectionConjecture.LogBound.SignedSamples.FixedLead

/-!
# The receiver tuple at the time of the arc

Sections 22.3, 23.4–5. Leave the actual time coordinate untouched.
The shared variables have the rounded radii of the common receiver.
The correction variables can lie strictly inside the disks.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SignedSamples.MarkedRows

noncomputable section

open OAI.NumberTheory.Transcendence
open VolumeComparison VolumeComparison.Puiseux
open Schanuel.ThermalPrice PeriodBounds PeriodBounds.ExactCosts Arith
open PadicSchanuel.LocalWeights Schanuel.Presentation
open scoped EmbeddingLaw OAI.Analysis.Harmonic
open PriceRows RowMean Scales Volume PriceBounds FullRows

attribute [local instance] primes_fact Suite.field Suite.number Suite.finite
  Suite.rows Suite.cols Suite.inhabited MarkedRows.field MarkedRows.number MarkedRows.fintype

variable {k a s G count Z : ℝ} {hk : 2 ≤ k} {b j h o : ℕ} {q : ℝ}
  {v : MarkedRows hk b j h q o} {B : Band} {p : Nat.Primes}

open CostedLists VolumeComparison.PriceSelection
open scoped Classical

namespace LeadGates

/-- Choose the time marking of Proof-OrdinaryRun §7. A root at the
largest order fixes all its lower markings. A single root at the mesh
order realizes them simultaneously at the request embedding. -/
theorem marked_time {e M : ℕ} (he : 0 < e) (hd : M ∣ e)
    {θ c : ℂ_[p.val]} (h : c ^ M = θ) :
    ∃ z : ℂ_[p.val], z ^ e = θ ∧ ∀ n : ℕ, n ∣ M → z ^ (e / n) = c ^ (M / n) := by
  have hM := Nat.pos_of_dvd_of_pos hd he
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq c (Nat.div_pos (Nat.le_of_dvd he hd) hM)
  refine ⟨z, ?_, fun n hn => ?_⟩
  · calc
      z ^ e = z ^ (e / M * M) := by rw [Nat.div_mul_cancel hd]
      _ = θ := by rw [pow_mul, hz, h]
  · have hdiv : e / n = e / M * (M / n) := by
      apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_dvd_of_pos hn hM)
      rw [Nat.div_mul_cancel (hn.trans hd), Nat.mul_assoc, Nat.div_mul_cancel hn,
        Nat.div_mul_cancel hd]
    rw [hdiv, pow_mul, hz]

/-- At time the unrooted excess is the difference of the depth of
the embedded argument and the prescribed depth. -/
theorem time_excess {A c G : ℝ} (hA : 0 < A) {θ : ℂ_[p.val]} (hθ : θ ≠ 0)
    (ht : c ≤ -Real.log ‖θ‖) (hu : -Real.log ‖θ‖ ≤ c + G) :
    ∃ e ∈ Set.Icc 0 G, ‖θ‖ = Real.exp (-(c * A / A + e)) := by
  refine ⟨-Real.log ‖θ‖ - c, ⟨sub_nonneg.mpr ht, by linarith only [hu]⟩, ?_⟩
  rw [mul_div_cancel_right₀ _ hA.ne', show -(c + (-Real.log ‖θ‖ - c)) = Real.log ‖θ‖ by ring,
    Real.exp_log (norm_pos_iff.mpr hθ)]

variable {Q : Finset ℚ} {C : ℝ} {τ : qbar →+* ℂ_[p.val]}
  (g : v.LeadGates B s G count p Q C τ)

/-- An inequality at a base coordinate gives the required radius
inequality without a loss depending on the root order. -/
theorem norm_root_le {F : Type*} [NormedField F] {e : ℕ+} {W : ℝ} {x : F}
    (h : ‖x ^ (e : ℕ)‖ ≤ Real.exp (-W)) :
    ‖x‖ ≤ Real.exp (-(W / (e : ℕ))) := by
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (Real.exp_pos _).le e.ne_zero).mp
  rw [← norm_pow, ← Real.exp_nat_mul, mul_neg, mul_div_cancel₀ _ (by positivity)]
  exact h

theorem norm_root_eq {F : Type*} [NormedField F] {e : ℕ+} {W : ℝ} {x : F}
    (h : ‖x ^ (e : ℕ)‖ = Real.exp (-W)) :
    ‖x‖ = Real.exp (-(W / (e : ℕ))) := by
  apply (pow_left_inj₀ (norm_nonneg _) (Real.exp_pos _).le e.ne_zero).mp
  rw [← norm_pow, ← Real.exp_nat_mul, mul_neg, mul_div_cancel₀ _ (by positivity)]
  exact h

/-- One choice of the actual roots for the given time and corrections.
The shared coordinates are the roots used by the matched test. Their
unit changes are immaterial for this assertion. -/
structure Roots (a : ℝ) (θ : ℂ_[p.val]) (corr : v.L → ℂ_[p.val])
    (x : v.L → ℂ_[p.val]) : Prop where
  time : x g.time ^ (v.e g.time : ℕ) = θ
  error : ∀ l ∈ g.errors, x l ^ (v.e l : ℕ) = corr l
  shared : ∀ l, l ≠ g.time → l ∉ g.errors →
    ‖x l‖ = rad v.e (roundDepth p.val v.S (k ^ a) k) l

/-- Choose the roots of the actual corrections independently, leaving
the given time marking and all shared choices unchanged. -/
theorem roots {θ t : ℂ_[p.val]} (ht : t ^ (v.e g.time : ℕ) = θ)
    (corr y : v.L → ℂ_[p.val])
    (hy : ∀ l, l ≠ g.time → l ∉ g.errors →
      ‖y l‖ = rad v.e (roundDepth p.val v.S (k ^ a) k) l) :
    ∃ x, g.Roots a θ corr x ∧ x g.time = t ∧
      ∀ l, l ≠ g.time → l ∉ g.errors → x l = y l := by
  choose z hz using fun l => IsAlgClosed.exists_pow_nat_eq (corr l) (v.e l).pos
  let x (l : v.L) := if l = g.time then t else if l ∈ g.errors then z l else y l
  have hx : x g.time = t := by simp [x]
  have hxy (l : v.L) (hl : l ≠ g.time) (hl' : l ∉ g.errors) : x l = y l := by simp [x, hl, hl']
  refine ⟨x, ⟨by rw [hx, ht], ?_, ?_⟩, hx, hxy⟩
  · intro l hl
    have hn : l ≠ g.time := fun e => g.distinct (e ▸ hl)
    simpa [x, hn, hl] using hz l
  · intro l hl hl'
    rw [hxy l hl hl', hy l hl hl']

variable {env : Envelope} {u : ℝ} (hr : env.Ready B k u)
  (ha : B.admits a s) (hz : Size k s env.F env.C env.degree count Z G)
  (hc : Cheap p Q C k b)
  {excess : ℝ} (hx : excess ∈ Set.Icc 0 G)
  {θ : ℂ_[p.val]} {corr x : v.L → ℂ_[p.val]}

/-- Pole radii are exact. A correction can lie strictly inside its disk
or even vanish because the correction variables have pole order zero. -/
theorem inside (h : g.Roots a θ corr x)
    (ht : ‖θ‖ = Real.exp (-(v.S g.time / k ^ a + excess)))
    (he : ∀ l ∈ g.errors, ‖corr l‖ ≤ Real.exp (-(v.S l / k ^ a))) :
    Inside v.e v.s.m (g.price hr ha hz hc excess hx).depthsAt x := by
  have heq (l : v.L) (hl : l ∉ g.errors) :
      ‖x l‖ = rad v.e (g.price hr ha hz hc excess hx).depthsAt l := by
    by_cases ht' : l = g.time
    · subst l
      have hn := norm_root_eq (e := v.e g.time) (x := x g.time)
        (W := v.S g.time / k ^ a + excess) (by rw [h.time]; exact ht)
      simpa [rad, LeadPrice.depthsAt, price] using hn
    simpa [rad, LeadPrice.depthsAt, price, ordinaryDepth, ht', hl] using h.shared l ht' hl
  constructor
  · intro l
    by_cases hl : l ∈ g.errors
    · have hn : l ≠ g.time := fun e => g.distinct (e ▸ hl)
      have hle := norm_root_le (e := v.e l) (x := x l) (W := v.S l / k ^ a)
        (by rw [h.error l hl]; exact he l hl)
      simpa [rad, LeadPrice.depthsAt, price, ordinaryDepth, hn, hl] using hle
    exact (heq l hl).le
  · intro l hl
    exact heq l (fun h => hl.ne' (g.regular l h))

end LeadGates

end
end SectionConjecture.LogBound.SignedSamples.MarkedRows
