import Mathlib.NumberTheory.Padics.Complex

/-!
# Uniform contraction of torsion in ultrametric coordinates

For the connected part in draft §4, `splitlocal.tex` l.15–23, the relevant coordinates
at finite level are integral functions vanishing at the identity. A quadratic bound
on the addition error suffices to control their values uniformly in the level.
-/

namespace SectionConjecture.Standard

open IsUltrametricDist

section

variable {K : Type} [NormedField K] [IsUltrametricDist K]
  {G : Type} [AddCommGroup G] {S : Set (G → K)}
  (hzero : ∀ f ∈ S, f 0 = 0)
  (hadd : ∀ (x y : G) (b : ℝ), 0 ≤ b → (∀ f ∈ S, ‖f x‖ ≤ b) → (∀ f ∈ S, ‖f y‖ ≤ b) →
    ∀ f ∈ S, ‖f (x + y) - f x - f y‖ ≤ b ^ 2)

include hzero hadd

/-- In the coordinates for draft §4, `splitlocal.tex` l.15–23, repeated addition preserves
the ball and accumulates at most the error of a single addition. -/
private lemma nsmul_coord_bounds {z : G} {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hz : ∀ f ∈ S, ‖f z‖ ≤ b) (m : ℕ) :
    (∀ f ∈ S, ‖f (m • z)‖ ≤ b) ∧
    (∀ f ∈ S, ‖f (m • z) - (m : K) * f z‖ ≤ b ^ 2) := by
  induction m with
  | zero =>
    simp only [zero_smul, Nat.cast_zero, zero_mul, sub_zero]
    constructor <;> intro f hf <;> rw [hzero f hf, norm_zero]
    · exact hb
    · exact sq_nonneg _
  | succ m ih =>
    rw [succ_nsmul]
    have herr := hadd _ _ _ hb ih.1 hz
    constructor
    · intro f hf
      have he := (herr f hf).trans (sq_le hb hb')
      rw [← sub_add_eq_sub_sub] at he
      have hsum := (norm_add_le_max _ _).trans (max_le (ih.1 f hf) (hz f hf))
      simpa only [sub_add_cancel] using (norm_add_le_max _ _).trans (max_le he hsum)
    · intro f hf
      have he := (norm_add_le_max _ _).trans (max_le (herr f hf) (ih.2 f hf))
      rw [sub_right_comm, sub_add_sub_cancel] at he
      rwa [Nat.cast_succ, add_mul, one_mul, sub_add_eq_sub_sub, sub_right_comm]

/-- Below the radius `‖p‖`, all coordinates vanish on points of `p`-power torsion
(draft §4, `splitlocal.tex` l.15–23). Taking the least upper bound of their norms
works even when the family of coordinates is infinite. -/
private lemma coord_eq_zero_of_small_torsion {p : ℕ} (hp : 0 < ‖(p : K)‖)
    (hp' : ‖(p : K)‖ < 1) {c : ℝ} (hc : 0 ≤ c) (hc' : c < ‖(p : K)‖)
    (z : G) (hz : ∀ f ∈ S, ‖f z‖ ≤ c) (n : ℕ) (hn : p ^ n • z = 0) :
    ∀ f ∈ S, f z = 0 := by
  induction n generalizing z with
  | zero =>
    rw [pow_zero, one_smul] at hn
    rw [hn]
    exact hzero
  | succ n ih =>
    rw [pow_succ, mul_smul] at hn
    have hpz := (nsmul_coord_bounds hzero hadd hc (hc'.trans hp').le hz p).1
    have hvan := ih (p • z) hpz hn
    intro f hf
    by_contra hne
    let T := (fun g : G → K => ‖g z‖) '' S
    have hu : c ∈ upperBounds T := by
      rintro _ ⟨g, hg, rfl⟩
      exact hz g hg
    obtain ⟨b, hb⟩ := Real.exists_isLUB (s := T) ⟨_, f, hf, rfl⟩ ⟨c, hu⟩
    have hz' : ∀ g ∈ S, ‖g z‖ ≤ b := fun g hg => hb.1 ⟨g, hg, rfl⟩
    have hbpos := (norm_pos_iff.mpr hne).trans_le (hz' f hf)
    have hbp := (hb.2 hu).trans_lt hc'
    -- Vanishing at p • z would give a strictly smaller upper bound.
    have hlt : b ^ 2 / ‖(p : K)‖ < b := by
      rw [div_lt_iff₀' hp, sq]
      exact mul_lt_mul_of_pos_right hbp hbpos
    apply hlt.not_ge
    apply hb.2
    rintro _ ⟨g, hg, rfl⟩
    have he := (nsmul_coord_bounds hzero hadd hbpos.le (hbp.trans hp').le hz' p).2 g hg
    rw [hvan g hg, zero_sub, norm_neg, norm_mul] at he
    exact (le_div_iff₀' hp).mpr he

end

/-- For the connected part in draft §4, `splitlocal.tex` l.15–23, a single power of `p`
makes all augmented coordinates vanish on `p`-power torsion in the ball of radius `r`.
The exponent depends only on `r` and `‖p‖`, so it works across finite levels. The
coordinates need neither form a finite family nor separate points. -/
theorem exists_uniform_torsion_exponent {K : Type} [NormedField K] [IsUltrametricDist K]
    (p : ℕ) (hp : 0 < ‖(p : K)‖) (hp' : ‖(p : K)‖ < 1)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    ∃ s : ℕ, ∀ {G : Type} [AddCommGroup G] (S : Set (G → K)),
      (∀ f ∈ S, f 0 = 0) →
      (∀ (x y : G) (b : ℝ), 0 ≤ b → (∀ f ∈ S, ‖f x‖ ≤ b) → (∀ f ∈ S, ‖f y‖ ≤ b) →
        ∀ f ∈ S, ‖f (x + y) - f x - f y‖ ≤ b ^ 2) →
      ∀ x : G, (∀ f ∈ S, ‖f x‖ ≤ r) → ∀ n : ℕ, p ^ n • x = 0 →
        ∀ f ∈ S, f (p ^ s • x) = 0 := by
  let q := max r ‖(p : K)‖
  have hrq : r ≤ q := le_max_left _ _
  have hpq : ‖(p : K)‖ ≤ q := le_max_right _ _
  have hq := hr.trans hrq
  have hq' : q < 1 := max_lt hr' hp'
  obtain ⟨s, hs⟩ := exists_pow_lt_of_lt_one hp hq'
  refine ⟨s, ?_⟩
  intro G _ S hzero hadd x hx n hn
  have hpow (i : ℕ) : ∀ f ∈ S, ‖f (p ^ i • x)‖ ≤ q ^ i * r := by
    induction i with
    | zero => simpa using hx
    | succ i ih =>
      have hb := mul_nonneg (pow_nonneg hq i) hr
      have hbq := (mul_le_of_le_one_left hr (pow_le_one₀ hq hq'.le (n := i))).trans hrq
      intro f hf
      rw [pow_succ' p, mul_smul, pow_succ' q, mul_assoc]
      have he := (nsmul_coord_bounds hzero hadd hb (hbq.trans hq'.le) ih p).2 f hf
      rw [sq] at he
      have herr := he.trans (mul_le_mul_of_nonneg_right hbq hb)
      have hlin : ‖(p : K) * f (p ^ i • x)‖ ≤ q * (q ^ i * r) := by
        rw [norm_mul]
        exact mul_le_mul hpq (ih f hf) (norm_nonneg _) hq
      simpa only [sub_add_cancel] using (norm_add_le_max _ _).trans (max_le herr hlin)
  have hc := mul_nonneg (pow_nonneg hq s) hr
  have hc' := (mul_le_of_le_one_right (pow_nonneg hq s) hr'.le).trans_lt hs
  apply coord_eq_zero_of_small_torsion hzero hadd hp hp' hc hc' _ (hpow s) n
  rw [smul_comm, hn, smul_zero]

end SectionConjecture.Standard
