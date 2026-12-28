import StacksFrontier.RingTheory.DiscreteValuationRing.ArtinSchreier.RamificationCases
import SectionConjecture.Phase2.NodeAnnulusUnit

/-!
# Patching over the annuli of a cyclic cover

The inverse image of the annulus `|α| < |t| < 1` in the cyclic cover
`z ^ ℓ = t (t - 1) / (t - α)` is a disjoint union of `ℓ` annuli. Given a function on each of them,
with possible poles elsewhere, we find one function regular over the punctured line `t ≠ 0, ∞`
which is close to all of them on a closed subannulus. The cutoff functions are polynomials in
`t`, `1 / t` and `(1 - α / t) z`. This replaces the density of regular functions in the algebra of
a closed subannulus in §5 of *The p-adic section conjecture* (6 October 2026), proof of
`prop:arbitrary-roots`, lines 185–201 ("The annuli are disjoint, so this gives a root on the
entire inverse image").
-/

namespace SectionConjecture.Phase2

open Polynomial
open scoped IntermediateField Pointwise

namespace NodeAnnulus

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- The rank-one points of the inverse image of the closed annulus `|ρ₂| ≤ |t| ≤ |ρ₁|`. -/
def collar (W : ValuationSubring L) (t : L) (ρ₁ ρ₂ : K) : Set (ValuationSubring L) :=
  {V | IsCoatom V ∧ SameConst K W V ∧ V.valuation (algebraMap K L ρ₂) ≤ V.valuation t ∧
    V.valuation t ≤ V.valuation (algebraMap K L ρ₁)}

/-- A set of valuations trivial on the constants `K`, with residue field `K`, at which `t` is a
unit: the points of a curve over the punctured line. -/
structure IsPunctured (K : Type*) {L : Type*} [Field K] [Field L] [Algebra K L] (t : L)
    (H : Set (ValuationSubring L)) : Prop where
  algebraMap_mem : ∀ V ∈ H, ∀ c : K, algebraMap K L c ∈ V
  exists_residue : ∀ V ∈ H, ∀ x ∈ V, ∃ c : K, V.valuation (x - algebraMap K L c) < 1
  valuation_eq_one : ∀ V ∈ H, V.valuation t = 1

section

variable {t : L} {H : Set (ValuationSubring L)}

/-- Constants have value at most one at every point over the punctured line. -/
theorem IsPunctured.const_le (hH : IsPunctured K t H) {V : ValuationSubring L} (hV : V ∈ H)
    (c : K) : V.valuation (algebraMap K L c) ≤ 1 :=
  (V.valuation_le_one_iff _).mpr (hH.algebraMap_mem V hV c)

/-- Nonzero constants have value one at every point over the punctured line. -/
theorem IsPunctured.const_eq (hH : IsPunctured K t H) {V : ValuationSubring L} (hV : V ∈ H)
    {c : K} (hc : c ≠ 0) : V.valuation (algebraMap K L c) = 1 := by
  refine le_antisymm (hH.const_le hV c) ?_
  have h := hH.const_le hV c⁻¹
  rw [map_inv₀, map_inv₀] at h
  exact (inv_le_one₀ ((Valuation.pos_iff _).mpr ((_root_.map_ne_zero _).mpr hc))).mp h

/-- If `β` is a root of `P`, then `P(t)` vanishes at least like `t - β`. -/
theorem IsPunctured.valuation_aeval_le (hH : IsPunctured K t H) {V : ValuationSubring L}
    (hV : V ∈ H) {P : K[X]} {β : K} (hβ : P.IsRoot β) :
    V.valuation (aeval t P) ≤ V.valuation (t - algebraMap K L β) := by
  obtain ⟨Q, rfl⟩ := dvd_iff_isRoot.mpr hβ
  rw [map_mul, map_mul, map_sub, aeval_X, aeval_C]
  exact mul_le_of_le_one_right zero_le
    (IsDiscreteValuationRing.valuation_aeval_le_one V.valuation (hH.const_le hV) Q t
      (hH.valuation_eq_one V hV).le)

end

/-- A cutoff function for the annulus `|z - η| < 1`: a function of the cyclic cover, regular over
the punctured line, bounded by one on the collar, and uniformly close to one on this annulus. -/
structure IsCutoff (W : ValuationSubring L) (t z : L) (ρ₁ ρ₂ η : K)
    (H : Set (ValuationSubring L)) (d : L) : Prop where
  mem : d ∈ K⟮t⟯⟮z⟯
  regular : ∀ V ∈ H, V.valuation d ≤ 1
  le_one : ∀ V ∈ collar W t ρ₁ ρ₂, V.valuation d ≤ 1
  near : ∃ κ : K, W.valuation (algebraMap K L κ) < 1 ∧ ∀ V ∈ collar W t ρ₁ ρ₂,
    V.valuation (z - algebraMap K L η) < 1 → V.valuation (d - 1) ≤ V.valuation (algebraMap K L κ)

namespace IsCutoff

variable {W : ValuationSubring L} {t z : L} {ρ₁ ρ₂ η : K} {H : Set (ValuationSubring L)}

/-- The constant one is a cutoff function whenever the constant valuation is nontrivial. -/
theorem one (hW : ∃ κ : K, W.valuation (algebraMap K L κ) < 1) :
    IsCutoff W t z ρ₁ ρ₂ η H 1 := by
  obtain ⟨κ, hκ⟩ := hW
  exact ⟨one_mem _, by simp, by simp, κ, hκ, by simp⟩

/-- The product of two cutoff functions is a cutoff function for the same annulus. -/
theorem mul {d e : L} (hd : IsCutoff W t z ρ₁ ρ₂ η H d) (he : IsCutoff W t z ρ₁ ρ₂ η H e) :
    IsCutoff W t z ρ₁ ρ₂ η H (d * e) := by
  obtain ⟨κ, hκ, hκv⟩ := hd.near
  obtain ⟨κ', hκ', hκv'⟩ := he.near
  obtain ⟨M, hM, hMv⟩ := exists_max_const W κ κ'
  have hM1 : W.valuation (algebraMap K L M) < 1 := by rcases hM with rfl | rfl <;> assumption
  refine ⟨mul_mem hd.mem he.mem, fun V hV ↦ ?_, fun V hV ↦ ?_, M, hM1, fun V hV hz ↦ ?_⟩
  · rw [map_mul]; exact mul_le_one' (hd.regular V hV) (he.regular V hV)
  · rw [map_mul]; exact mul_le_one' (hd.le_one V hV) (he.le_one V hV)
  · exact sub_one_mul_le ((hV.2.1.isEquiv.lt_one_iff_lt_one).mpr hM1).le
      ((hκv V hV hz).trans (hMv V hV.2.1).1) ((hκv' V hV hz).trans (hMv V hV.2.1).2)

/-- Every nonnegative integral power of a cutoff function is a cutoff function. -/
theorem pow {d : L} (hW : ∃ κ : K, W.valuation (algebraMap K L κ) < 1)
    (hd : IsCutoff W t z ρ₁ ρ₂ η H d) (n : ℕ) : IsCutoff W t z ρ₁ ρ₂ η H (d ^ n) := by
  induction n with
  | zero => simpa using one hW
  | succ n ih => rw [pow_succ]; exact ih.mul hd

/-- A cutoff `d` can be multiplied by an integral geometric sum `s` so that `d s = 1 - (1 - d) ^
n` is arbitrarily close to one on the chosen annulus. This sharpens the patching functions in
§5, `prop:arbitrary-roots`, of *The p-adic section conjecture* (6 October 2026). -/
theorem exists_sharpen (hr : IsCoatom W) {d : L} (hd : IsCutoff W t z ρ₁ ρ₂ η H d) {ε : K}
    (hε : ε ≠ 0) : ∃ s ∈ K⟮t⟯⟮z⟯, (∀ V ∈ H, V.valuation s ≤ 1) ∧
      (∀ V ∈ collar W t ρ₁ ρ₂, V.valuation s ≤ 1) ∧ ∀ V ∈ collar W t ρ₁ ρ₂,
        V.valuation (z - algebraMap K L η) < 1 →
          V.valuation (d * s - 1) ≤ V.valuation (algebraMap K L ε) := by
  obtain ⟨κ, hκ, hκv⟩ := hd.near
  obtain ⟨n, hn⟩ := exists_pow_le_const hr hκ hε
  have hs {V : ValuationSubring L} (hV : V.valuation d ≤ 1) :
      V.valuation (∑ i ∈ Finset.range n, (1 - d) ^ i) ≤ 1 := by
    refine V.valuation.map_sum_le fun i _ ↦ ?_
    rw [map_pow]
    exact pow_le_one₀ zero_le (V.valuation.map_sub_le (by simp) hV)
  refine ⟨∑ i ∈ Finset.range n, (1 - d) ^ i, sum_mem fun i _ ↦ pow_mem (sub_mem (one_mem _)
    hd.mem) i, fun V hV ↦ hs (hd.regular V hV), fun V hV ↦ hs (hd.le_one V hV),
    fun V hV hz ↦ ?_⟩
  have h1 : d * ∑ i ∈ Finset.range n, (1 - d) ^ i - 1 = -(1 - d) ^ n := by
    have := mul_neg_geom_sum (1 - d) n
    rw [sub_sub_cancel] at this
    rw [this]
    ring
  rw [h1, V.valuation.map_neg, map_pow, V.valuation.map_sub_swap]
  exact (pow_le_pow_left₀ zero_le (hκv V hV hz) n).trans (hn V hV.2.1)

end IsCutoff

namespace IsCyclicCover

variable {W : ValuationSubring L} {t z : L} {α η : K} {ℓ : ℕ} {ρ₁ ρ₂ : K}
  {H : Set (ValuationSubring L)}

/-- Both `|t|` and `|α/t|` admit a common constant upper bound strictly below one on a closed
collar inside the node annulus, as used in §5, `prop:arbitrary-roots`, of *The p-adic section
conjecture* (6 October 2026). -/
theorem exists_collar_bound (t : L)
    (h₂ : W.valuation (algebraMap K L α) < W.valuation (algebraMap K L ρ₂))
    (h₁ : W.valuation (algebraMap K L ρ₁) < 1) :
    ∃ κ : K, W.valuation (algebraMap K L κ) < 1 ∧ ∀ V ∈ collar W t ρ₁ ρ₂,
      V.valuation (algebraMap K L α) < V.valuation t ∧ V.valuation t < 1 ∧
        V.valuation t ≤ V.valuation (algebraMap K L κ) ∧
          V.valuation (algebraMap K L α / t) ≤ V.valuation (algebraMap K L κ) := by
  have hρ₂' : algebraMap K L ρ₂ ≠ 0 := (_root_.map_ne_zero _).mpr (ne_zero_of_lt h₂)
  obtain ⟨κ, hκ, hκv⟩ := exists_max_const W ρ₁ (α / ρ₂)
  refine ⟨κ, ?_, fun V hV ↦ ⟨((hV.2.1.isEquiv.lt_iff_lt).mpr h₂).trans_le hV.2.2.1,
    hV.2.2.2.trans_lt ((hV.2.1.isEquiv.lt_one_iff_lt_one).mpr h₁), hV.2.2.2.trans (hκv V hV.2.1).1,
    le_trans ?_ (hκv V hV.2.1).2⟩⟩
  · rcases hκ with rfl | rfl
    · exact h₁
    · rw [map_div₀, map_div₀]
      exact (div_lt_one₀ ((Valuation.pos_iff _).mpr hρ₂')).mpr h₂
  · rw [map_div₀, map_div₀, map_div₀, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_right (inv_anti₀ ((Valuation.pos_iff _).mpr hρ₂') hV.2.2.1) _

/-- The function `y = (1 - α/t) z` satisfies `y ^ ℓ = -(1 - t) (1 - α/t) ^ (ℓ - 1)`, which makes
it regular over the punctured line in §5, `prop:arbitrary-roots`, of *The p-adic section
conjecture* (6 October 2026). -/
theorem mul_pow_eq (D : IsCyclicCover W t z α η ℓ) :
    ((1 - algebraMap K L α / t) * z) ^ ℓ =
      -((1 - t) * (1 - algebraMap K L α / t) ^ (ℓ - 1)) := by
  have h0 := D.transcendental.ne_zero
  have h1 := D.t_ne α
  have h2 : 1 - algebraMap K L α / t ≠ 0 := by
    rw [one_sub_div h0]; exact div_ne_zero h1 h0
  rw [mul_pow, D.pow_eq', ← sub_eq_add_neg]
  nth_rewrite 1 [← Nat.sub_add_cancel D.prime.one_le]
  rw [pow_succ]
  field_simp

variable (W t z α η ℓ) in
/-- The cutoff function `(y ^ ℓ - ζ ^ ℓ) / (y - ζ)` with `y = (1 - α / t) z`, normalized at `η`. -/
noncomputable def cut (t z : L) (α η : K) (ℓ : ℕ) (ζ : K) : L :=
  (ℓ : L)⁻¹ * ∑ i ∈ Finset.range ℓ, ((1 - algebraMap K L α / t) * z * (algebraMap K L η)⁻¹) ^ i *
    (algebraMap K L ζ * (algebraMap K L η)⁻¹) ^ (ℓ - 1 - i)

/-- Multiplication by `y - ζ` turns the normalized cutoff into a scalar multiple of
`y ^ ℓ - ζ ^ ℓ`, where `y = (1 - α/t) z`; this is the separation used in §5,
`prop:arbitrary-roots`, of *The p-adic section conjecture* (6 October 2026). -/
theorem cut_mul (D : IsCyclicCover W t z α η ℓ) (ζ : K) :
    cut t z α η ℓ ζ * ((1 - algebraMap K L α / t) * z - algebraMap K L ζ) =
      -(ℓ : L)⁻¹ * algebraMap K L η *
        (((1 - algebraMap K L α / t) * z) ^ ℓ - algebraMap K L ζ ^ ℓ) := by
  have hη : algebraMap K L η ≠ 0 := (_root_.map_ne_zero _).mpr D.root_ne_zero
  have h := (Commute.all ((1 - algebraMap K L α / t) * z * (algebraMap K L η)⁻¹)
    (algebraMap K L ζ * (algebraMap K L η)⁻¹)).geom_sum₂_mul ℓ
  have hη' : (algebraMap K L η)⁻¹ ^ ℓ = -1 := by
    rw [inv_pow, ← map_pow, D.root, map_neg, map_one, inv_neg, inv_one]
  rw [mul_pow ((1 - algebraMap K L α / t) * z) _ ℓ, mul_pow (algebraMap K L ζ) _ ℓ, hη',
    ← sub_mul, ← sub_mul] at h
  rw [cut, mul_assoc]
  have h3 : (∑ i ∈ Finset.range ℓ, ((1 - algebraMap K L α / t) * z * (algebraMap K L η)⁻¹) ^ i *
      (algebraMap K L ζ * (algebraMap K L η)⁻¹) ^ (ℓ - 1 - i)) *
      ((1 - algebraMap K L α / t) * z - algebraMap K L ζ) = algebraMap K L η *
      ((((1 - algebraMap K L α / t) * z) ^ ℓ - algebraMap K L ζ ^ ℓ) * -1) := by
    rw [← h]
    field_simp
  rw [h3]
  ring

/-- The function `(1 - α/t) z` has value at most one at every point over the punctured line, as
needed for the cutoff functions in §5, `prop:arbitrary-roots`, of *The p-adic section
conjecture* (6 October 2026). -/
theorem valuation_y_le (D : IsCyclicCover W t z α η ℓ) (hH : IsPunctured K t H)
    {V : ValuationSubring L} (hV : V ∈ H) :
    V.valuation ((1 - algebraMap K L α / t) * z) ≤ 1 := by
  have ht := hH.valuation_eq_one V hV
  refine (pow_le_one_iff_of_nonneg zero_le D.prime.ne_zero).mp ?_
  rw [← map_pow, D.mul_pow_eq, V.valuation.map_neg, map_mul, map_pow]
  refine mul_le_one' (V.valuation.map_sub_le (by simp) ht.le) (pow_le_one₀ zero_le
    (V.valuation.map_sub_le (by simp) ?_))
  rw [map_div₀, ht, div_one]
  exact hH.const_le hV α

/-- The normalized geometric sum is a cutoff for the annulus labeled by `η` when `ζ` is close
to `η`, in the patching step of §5, `prop:arbitrary-roots`, of *The p-adic section conjecture*
(6 October 2026). -/
theorem isCutoff_cut (D : IsCyclicCover W t z α η ℓ) (hH : IsPunctured K t H)
    (hℓ0 : (ℓ : L) ≠ 0)
    (h₂ : W.valuation (algebraMap K L α) < W.valuation (algebraMap K L ρ₂))
    (h₁ : W.valuation (algebraMap K L ρ₁) < 1) {ζ : K}
    (hζ : W.valuation (algebraMap K L (ζ - η)) < 1) :
    IsCutoff W t z ρ₁ ρ₂ η H (cut t z α η ℓ ζ) := by
  have hη : algebraMap K L η ≠ 0 := (_root_.map_ne_zero _).mpr D.root_ne_zero
  have htM : t ∈ K⟮t⟯⟮z⟯ := IntermediateField.algebraMap_mem K⟮t⟯⟮z⟯
    (⟨t, IntermediateField.mem_adjoin_simple_self K t⟩ : K⟮t⟯)
  have hcM (c : K) : algebraMap K L c ∈ K⟮t⟯⟮z⟯ := IntermediateField.algebraMap_mem K⟮t⟯⟮z⟯
    (⟨_, IntermediateField.algebraMap_mem K⟮t⟯ c⟩ : K⟮t⟯)
  have hzM : z ∈ K⟮t⟯⟮z⟯ := IntermediateField.mem_adjoin_simple_self _ z
  obtain ⟨κ, hκ, hκv⟩ := exists_collar_bound t h₂ h₁
  have hζ1 (V : ValuationSubring L) (hV : SameConst K W V) :
      V.valuation (algebraMap K L ζ) ≤ 1 := by
    rw [← sub_add_cancel ζ η, map_add]
    exact V.valuation.map_add_le (hV.isEquiv.lt_one_iff_lt_one.mpr hζ).le
      (D.valuation_root V D.root).le
  have hgen {V : ValuationSubring L} (hy : V.valuation ((1 - algebraMap K L α / t) * z) ≤ 1)
      (hζV : V.valuation (algebraMap K L ζ) ≤ 1) (hℓV : V.valuation (ℓ : L) = 1) :
      V.valuation (cut t z α η ℓ ζ) ≤ 1 := by
    have hη1 := D.valuation_root V D.root
    rw [cut, map_mul, map_inv₀, hℓV, inv_one, one_mul]
    refine V.valuation.map_sum_le fun i _ ↦ ?_
    rw [map_mul, map_pow, map_pow, map_mul _ (_ * z), map_mul _ (algebraMap K L ζ), map_inv₀, hη1,
      inv_one, mul_one, mul_one]
    exact mul_le_one' (pow_le_one₀ zero_le hy) (pow_le_one₀ zero_le hζV)
  have hℓ' {V : ValuationSubring L} (hV : SameConst K W V) : V.valuation (ℓ : L) = 1 := by
    simpa using (hV.isEquiv.eq_one_iff_eq_one (x := (ℓ : K))).mpr (by simpa using D.valuation_prime)
  -- on the collar `(1 - α / t) z` and `z` are congruent and integral
  have hz1 {V : ValuationSubring L} (hV : V ∈ collar W t ρ₁ ρ₂) : V.valuation z ≤ 1 := by
    obtain ⟨h3, h4, h5, h6⟩ := hκv V hV
    refine (pow_le_one_iff_of_nonneg zero_le D.prime.ne_zero).mp ?_
    rw [← map_pow, show z ^ ℓ = (z ^ ℓ + 1) - 1 by ring]
    refine V.valuation.map_sub_le ((D.valuation_pow_add_one_le h3).trans
      (max_le h4.le (D.valuation_div_lt_one h3).le)) (by simp)
  have hyz {V : ValuationSubring L} (hV : V ∈ collar W t ρ₁ ρ₂) :
      V.valuation ((1 - algebraMap K L α / t) * z - z) ≤ V.valuation (algebraMap K L κ) := by
    rw [show (1 - algebraMap K L α / t) * z - z = -(algebraMap K L α / t * z) by ring,
      V.valuation.map_neg, map_mul]
    exact (mul_le_of_le_one_right zero_le (hz1 hV)).trans (hκv V hV).2.2.2
  obtain ⟨M, hM, hMv⟩ := exists_max_const W κ (ζ - η)
  have hM1 : W.valuation (algebraMap K L M) < 1 := by rcases hM with rfl | rfl <;> assumption
  refine ⟨?_, fun V hV ↦ ?_, fun V hV ↦ ?_, M, hM1, fun V hV hz ↦ ?_⟩
  · refine mul_mem (inv_mem (natCast_mem _ ℓ)) (sum_mem fun i _ ↦ mul_mem (pow_mem (mul_mem
      (mul_mem (sub_mem (one_mem _) (div_mem (hcM α) htM)) hzM) (inv_mem (hcM η))) _)
      (pow_mem (mul_mem (hcM ζ) (inv_mem (hcM η))) _))
  · refine hgen (D.valuation_y_le hH hV) (hH.const_le hV ζ) ?_
    have : (ℓ : K) ≠ 0 := fun h ↦ hℓ0 (by rw [← map_natCast (algebraMap K L), h, map_zero])
    simpa using hH.const_eq hV this
  · refine hgen ?_ (hζ1 V hV.2.1) (hℓ' hV.2.1)
    rw [← sub_add_cancel ((1 - algebraMap K L α / t) * z) z]
    exact V.valuation.map_add_le
      ((hyz hV).trans (hV.2.1.isEquiv.lt_one_iff_lt_one.mpr hκ).le) (hz1 hV)
  · have hMV1 := ((hV.2.1.isEquiv.lt_one_iff_lt_one).mpr hM1).le
    have hη1 := D.valuation_root V D.root
    have hℓV := hℓ' hV.2.1
    obtain ⟨h3, h4, h5, h6⟩ := hκv V hV
    have hdiv (x : L) : V.valuation (x * (algebraMap K L η)⁻¹ - 1) =
        V.valuation (x - algebraMap K L η) := by
      rw [show x * (algebraMap K L η)⁻¹ - 1 = (x - algebraMap K L η) * (algebraMap K L η)⁻¹ by
        rw [sub_mul, mul_inv_cancel₀ hη], map_mul, map_inv₀, hη1, inv_one, mul_one]
    -- `z` is `κ`-close to `η`
    have hzη : V.valuation (z - algebraMap K L η) ≤ V.valuation (algebraMap K L κ) := by
      rw [← hdiv, sub_one_le_of_pow hℓV (by rwa [hdiv]), mul_pow, inv_pow, ← map_pow, D.root,
        map_neg, map_one, show z ^ ℓ * (-1)⁻¹ - 1 = -(z ^ ℓ + 1) by ring, V.valuation.map_neg]
      exact (D.valuation_pow_add_one_le h3).trans (max_le h5 h6)
    have hy1 : V.valuation ((1 - algebraMap K L α / t) * z * (algebraMap K L η)⁻¹ - 1) ≤
        V.valuation (algebraMap K L M) := by
      rw [hdiv, ← sub_add_sub_cancel _ z]
      exact (V.valuation.map_add_le (hyz hV) hzη).trans (hMv V hV.2.1).1
    have hζ2 : V.valuation (algebraMap K L ζ * (algebraMap K L η)⁻¹ - 1) ≤
        V.valuation (algebraMap K L M) := by
      rw [hdiv, ← map_sub]
      exact (hMv V hV.2.1).2
    have h7 := geom_sum_sub_le hMV1 hy1 hζ2 ℓ
    rw [cut]
    have h8 (T : L) : (ℓ : L)⁻¹ * T - 1 = (ℓ : L)⁻¹ * (T - ℓ) := by
      rw [mul_sub, inv_mul_cancel₀ hℓ0]
    rw [h8, map_mul, map_inv₀, hℓV, inv_one, one_mul]
    exact h7

/-- The cutoff belonging to `η` is uniformly small on every other node annulus, with the same
bound as `|t|` and `|α/t|`, in §5, `prop:arbitrary-roots`, of *The p-adic section conjecture*
(6 October 2026). -/
theorem valuation_cut_le (D : IsCyclicCover W t z α η ℓ) {κ : K}
    {V : ValuationSubring L} (hVc : SameConst K W V)
    (hκ : W.valuation (algebraMap K L κ) < 1)
    (h3 : V.valuation (algebraMap K L α) < V.valuation t)
    (h4 : V.valuation t < 1)
    (h5 : V.valuation t ≤ V.valuation (algebraMap K L κ))
    (h6 : V.valuation (algebraMap K L α / t) ≤ V.valuation (algebraMap K L κ))
    (hz : ¬ V.valuation (z - algebraMap K L η) < 1) :
    V.valuation (cut t z α η ℓ η) ≤ V.valuation (algebraMap K L κ) := by
  have hκ1 := (hVc.isEquiv.lt_one_iff_lt_one).mpr hκ
  have hη1 := D.valuation_root V D.root
  have hℓV : V.valuation (ℓ : L) = 1 := by
    simpa using (hVc.isEquiv.eq_one_iff_eq_one (x := (ℓ : K))).mpr
      (by simpa using D.valuation_prime)
  have hz1 : V.valuation z ≤ 1 := by
    refine (pow_le_one_iff_of_nonneg zero_le D.prime.ne_zero).mp ?_
    rw [← map_pow, show z ^ ℓ = (z ^ ℓ + 1) - 1 by ring]
    refine V.valuation.map_sub_le ((D.valuation_pow_add_one_le h3).trans
      (max_le h4.le (D.valuation_div_lt_one h3).le)) (by simp)
  have hy : V.valuation ((1 - algebraMap K L α / t) * z - algebraMap K L η) = 1 := by
    have h7 : V.valuation (z - algebraMap K L η) = 1 :=
      le_antisymm (V.valuation.map_sub_le hz1 hη1.le) (not_lt.mp hz)
    rw [← h7]
    refine V.valuation.map_eq_of_sub_lt ?_
    rw [show (1 - algebraMap K L α / t) * z - algebraMap K L η - (z - algebraMap K L η) =
      -(algebraMap K L α / t * z) by ring, V.valuation.map_neg, map_mul, h7]
    exact (mul_le_of_le_one_right zero_le hz1).trans_lt (h6.trans_lt hκ1)
  have h8 := congrArg V.valuation (D.cut_mul η)
  rw [map_mul, hy, mul_one, map_mul, map_mul, V.valuation.map_neg, map_inv₀, hℓV, hη1, inv_one,
    one_mul, one_mul, D.mul_pow_eq, ← map_pow, D.root, map_neg, map_one] at h8
  rw [h8, show -((1 - t) * (1 - algebraMap K L α / t) ^ (ℓ - 1)) - -1 =
    -((1 - t) * (1 - algebraMap K L α / t) ^ (ℓ - 1) - 1) by ring, V.valuation.map_neg]
  refine sub_one_mul_le hκ1.le ?_ (sub_one_pow_le hκ1.le ?_ _)
  · rw [sub_sub_cancel_left, V.valuation.map_neg]; exact h5
  · rw [sub_sub_cancel_left, V.valuation.map_neg]; exact h6

/-- A function without poles on the chosen node annulus admits a cutoff vanishing at each of its
poles over a specified point `β` of the punctured line. This is the pole-removal step of §5,
`prop:arbitrary-roots`, of *The p-adic section conjecture* (6 October 2026). -/
theorem exists_cutoff_root [IsAlgClosed K] (D : IsCyclicCover W t z α η ℓ)
    (hH : IsPunctured K t H) (hℓ0 : (ℓ : L) ≠ 0)
    (h₂ : W.valuation (algebraMap K L α) < W.valuation (algebraMap K L ρ₂))
    (h₁ : W.valuation (algebraMap K L ρ₁) < 1) {x : L}
    (hx : ∀ V ∈ H, ∀ β ζ : K, V.valuation (t - algebraMap K L β) < 1 →
      V.valuation (z - algebraMap K L ζ) < 1 →
      W.valuation (algebraMap K L α) < W.valuation (algebraMap K L β) →
      W.valuation (algebraMap K L β) < 1 → W.valuation (algebraMap K L (ζ - η)) < 1 →
        V.valuation x ≤ 1) (β : K) :
    ∃ d, IsCutoff W t z ρ₁ ρ₂ η H d ∧ ∀ V ∈ H,
      V.valuation x ≤ 1 ∨ V.valuation d ≤ V.valuation (t - algebraMap K L β) := by
  have htM : t ∈ K⟮t⟯⟮z⟯ := IntermediateField.algebraMap_mem K⟮t⟯⟮z⟯
    (⟨t, IntermediateField.mem_adjoin_simple_self K t⟩ : K⟮t⟯)
  have hcM (c : K) : algebraMap K L c ∈ K⟮t⟯⟮z⟯ := IntermediateField.algebraMap_mem K⟮t⟯⟮z⟯
    (⟨_, IntermediateField.algebraMap_mem K⟮t⟯ c⟩ : K⟮t⟯)
  have ht0 := D.transcendental.ne_zero
  obtain ⟨κ, hκ, hκv⟩ := exists_collar_bound t h₂ h₁
  have hκV {V : ValuationSubring L} (hV : V ∈ collar W t ρ₁ ρ₂) :=
    (hV.2.1.isEquiv.lt_one_iff_lt_one).mpr hκ
  rcases eq_or_ne β 0 with rfl | hβ0
  · -- `t` is a unit on the punctured line
    refine ⟨1, .one ⟨κ, hκ⟩, fun V hV ↦ .inr ?_⟩
    rw [map_zero, sub_zero, map_one, hH.valuation_eq_one V hV]
  have hβ0' : algebraMap K L β ≠ 0 := (_root_.map_ne_zero _).mpr hβ0
  rcases le_or_gt 1 (W.valuation (algebraMap K L β)) with hβ | hβ
  · -- outside the annulus
    have hle {V : ValuationSubring L} (hV : V ∈ collar W t ρ₁ ρ₂) :
        V.valuation (t / algebraMap K L β) ≤ V.valuation (algebraMap K L κ) := by
      have h3 : 1 ≤ V.valuation (algebraMap K L β) := by
        simpa using (hV.2.1.isEquiv.le_iff_le (x := 1) (y := β)).mpr (by simpa using hβ)
      rw [map_div₀]
      exact (div_le_of_le_mul₀ zero_le zero_le (le_mul_of_one_le_right zero_le h3)).trans
        (hκv V hV).2.2.1
    refine ⟨1 - t / algebraMap K L β, ⟨sub_mem (one_mem _) (div_mem htM (hcM β)),
      fun V hV ↦ ?_, fun V hV ↦ ?_, κ, hκ, fun V hV _ ↦ ?_⟩, fun V hV ↦ .inr ?_⟩
    · refine V.valuation.map_sub_le (by simp) ?_
      rw [map_div₀, hH.valuation_eq_one V hV, hH.const_eq hV hβ0, div_one]
    · exact V.valuation.map_sub_le (by simp) ((hle hV).trans (hκV hV).le)
    · rw [sub_sub_cancel_left, V.valuation.map_neg]; exact hle hV
    · rw [show 1 - t / algebraMap K L β = -((t - algebraMap K L β) / algebraMap K L β) by
        field_simp; ring, V.valuation.map_neg, map_div₀, hH.const_eq hV hβ0, div_one]
  rcases le_or_gt (W.valuation (algebraMap K L β)) (W.valuation (algebraMap K L α)) with hβ' | hβ'
  · -- inside the annulus
    have hle {V : ValuationSubring L} (hV : V ∈ collar W t ρ₁ ρ₂) :
        V.valuation (algebraMap K L β / t) ≤ V.valuation (algebraMap K L κ) := by
      refine le_trans ?_ (hκv V hV).2.2.2
      rw [map_div₀, map_div₀, div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_left ((hV.2.1.isEquiv.le_iff_le).mpr hβ') _
    refine ⟨1 - algebraMap K L β / t, ⟨sub_mem (one_mem _) (div_mem (hcM β) htM),
      fun V hV ↦ ?_, fun V hV ↦ ?_, κ, hκ, fun V hV _ ↦ ?_⟩, fun V hV ↦ .inr ?_⟩
    · refine V.valuation.map_sub_le (by simp) ?_
      rw [map_div₀, hH.valuation_eq_one V hV, div_one]
      exact hH.const_le hV β
    · exact V.valuation.map_sub_le (by simp) ((hle hV).trans (hκV hV).le)
    · rw [sub_sub_cancel_left, V.valuation.map_neg]; exact hle hV
    · rw [one_sub_div ht0, map_div₀, hH.valuation_eq_one V hV, div_one]
  -- in the annulus: the root `ζ` near `η` of the equation of `(1 - α / t) z` at `t = β`
  let b := -((1 - β) * (1 - α / β) ^ (ℓ - 1))
  have hαβ : W.valuation (algebraMap K L (α / β)) < 1 := by
    rw [map_div₀, map_div₀]
    exact (div_lt_one₀ ((Valuation.pos_iff _).mpr hβ0')).mpr hβ'
  have hb : W.valuation (algebraMap K L (b + 1)) < 1 := by
    obtain ⟨M, hM, hMv⟩ := exists_max_const W β (α / β)
    have hM1 : W.valuation (algebraMap K L M) < 1 := by rcases hM with rfl | rfl <;> assumption
    have hMW := hMv W fun _ ↦ Iff.rfl
    have he : algebraMap K L (b + 1) = -((1 - algebraMap K L β) *
        (1 - algebraMap K L (α / β)) ^ (ℓ - 1) - 1) := by
      rw [show b + 1 = -((1 - β) * (1 - α / β) ^ (ℓ - 1) - 1) by simp only [b]; ring]
      simp only [map_sub, map_mul, map_pow, map_one, map_neg]
    rw [he, W.valuation.map_neg]
    refine (sub_one_mul_le hM1.le ?_ (sub_one_pow_le hM1.le ?_ _)).trans_lt hM1
    · rw [sub_sub_cancel_left, W.valuation.map_neg]; exact hMW.1
    · rw [sub_sub_cancel_left, W.valuation.map_neg]; exact hMW.2
  obtain ⟨ζ, hζ, hζη⟩ : ∃ ζ : K, ζ ^ ℓ = b ∧ W.valuation (algebraMap K L (ζ - η)) < 1 := by
    by_contra! hn
    let P : K[X] := X ^ ℓ - C b
    have hPm : P.Monic := monic_X_pow_sub_C b D.prime.ne_zero
    have hroot (ξ) (hξ : ξ ∈ P.roots) : ξ ^ ℓ = b := by
      have := (mem_roots hPm.ne_zero).mp hξ
      simpa [P, IsRoot, sub_eq_zero] using this
    have hprod : P = (P.roots.map fun ξ ↦ X - C ξ).prod := by
      conv_lhs => rw [(IsAlgClosed.splits P).eq_prod_roots, hPm.leadingCoeff, map_one, one_mul]
    have hge (s : Multiset K) (hs : ∀ ξ ∈ s, 1 ≤ W.valuation (algebraMap K L (ξ - η))) :
        1 ≤ W.valuation (algebraMap K L ((s.map fun ξ ↦ X - C ξ).prod.eval η)) := by
      induction s using Multiset.induction_on with
      | empty => simp
      | cons a s ih =>
        rw [Multiset.map_cons, Multiset.prod_cons, eval_mul, map_mul, map_mul]
        refine one_le_mul ?_ (ih fun ξ hξ ↦ hs ξ (by simp [hξ]))
        rw [eval_sub, eval_X, eval_C, ← neg_sub a, map_neg, W.valuation.map_neg]
        exact hs a (by simp)
    have h3 := hge P.roots fun ξ hξ ↦ hn ξ (hroot ξ hξ)
    rw [← hprod] at h3
    refine h3.not_gt ?_
    simp only [P, eval_sub, eval_pow, eval_X, eval_C]
    rw [D.root, show (-1 : K) - b = -(b + 1) by ring, map_neg, W.valuation.map_neg]
    exact hb
  refine ⟨_, D.isCutoff_cut hH hℓ0 h₂ h₁ hζη, fun V hV ↦ ?_⟩
  have htV := hH.valuation_eq_one V hV
  have hcut := (D.isCutoff_cut (ρ₁ := ρ₁) hH hℓ0 h₂ h₁ hζη).regular V hV
  rcases lt_or_ge (V.valuation (t - algebraMap K L β)) 1 with htβ | htβ
  swap
  · exact .inr (hcut.trans htβ)
  have hyV := D.valuation_y_le hH hV
  rcases lt_or_ge (V.valuation ((1 - algebraMap K L α / t) * z - algebraMap K L ζ)) 1
    with hyζ | hyζ
  · -- the point lies on the annulus of `η`
    left
    have hβα : (1 - α / β) ≠ 0 := by
      rw [one_sub_div hβ0]
      refine div_ne_zero (sub_ne_zero.mpr ?_) hβ0
      rintro rfl
      exact hβ'.false
    have h3 : V.valuation (1 - algebraMap K L α / t - algebraMap K L (1 - α / β)) < 1 := by
      have : 1 - algebraMap K L α / t - algebraMap K L (1 - α / β) =
          algebraMap K L (α / β) * ((t - algebraMap K L β) / t) := by
        rw [map_sub, map_one, map_div₀]
        field_simp
        ring
      rw [this, map_mul, map_div₀ V.valuation, htV, div_one]
      exact (mul_le_of_le_one_left zero_le (hH.const_le hV _)).trans_lt htβ
    have h4 : V.valuation (1 - algebraMap K L α / t) = 1 := by
      rw [← hH.const_eq hV hβα]
      exact V.valuation.map_eq_of_sub_lt (by rwa [hH.const_eq hV hβα])
    have h5 : V.valuation z ≤ 1 := by
      rwa [map_mul, h4, one_mul] at hyV
    refine hx V hV β (ζ / (1 - α / β)) htβ ?_ hβ' hβ ?_
    · have h6 : z - algebraMap K L (ζ / (1 - α / β)) = algebraMap K L (1 - α / β)⁻¹ *
          (((1 - algebraMap K L α / t) * z - algebraMap K L ζ) -
            (1 - algebraMap K L α / t - algebraMap K L (1 - α / β)) * z) := by
        have h7 : algebraMap K L (1 - α / β) ≠ 0 := (_root_.map_ne_zero _).mpr hβα
        rw [show ((1 - algebraMap K L α / t) * z - algebraMap K L ζ) -
          (1 - algebraMap K L α / t - algebraMap K L (1 - α / β)) * z =
            algebraMap K L (1 - α / β) * z - algebraMap K L ζ by ring, map_div₀, map_inv₀, mul_sub,
          inv_mul_cancel_left₀ h7, div_eq_inv_mul]
      rw [h6, map_mul, hH.const_eq hV (inv_ne_zero hβα), one_mul]
      refine V.valuation.map_sub_lt hyζ ?_
      rw [map_mul]
      exact (mul_le_of_le_one_right zero_le h5).trans_lt h3
    · have h8 : W.valuation (algebraMap K L (1 - α / β)) = 1 := by
        rw [map_sub, map_one]
        exact W.valuation.map_one_sub_of_lt hαβ
      rw [show ζ / (1 - α / β) - η = (1 - α / β)⁻¹ * ((ζ - η) + α / β * η) by
        obtain ⟨c, hc⟩ : ∃ c, c = 1 - α / β := ⟨_, rfl⟩
        rw [← hc] at hβα ⊢
        rw [show α / β = 1 - c by rw [hc]; ring]
        field_simp
        ring, map_mul, map_mul, map_inv₀, map_inv₀, h8, inv_one, one_mul, map_add]
      refine W.valuation.map_add_lt hζη ?_
      rw [map_mul, map_mul, D.valuation_root W D.root, mul_one]
      exact hαβ
  · -- the cutoff function vanishes
    right
    have hy1 : V.valuation ((1 - algebraMap K L α / t) * z - algebraMap K L ζ) = 1 :=
      le_antisymm (V.valuation.map_sub_le hyV (hH.const_le hV ζ)) hyζ
    have hℓV : V.valuation (ℓ : L) = 1 := by
      have : (ℓ : K) ≠ 0 := fun h ↦ hℓ0 (by rw [← map_natCast (algebraMap K L), h, map_zero])
      simpa using hH.const_eq hV this
    have h8 := congrArg V.valuation (D.cut_mul ζ)
    rw [map_mul, hy1, mul_one, map_mul, map_mul, V.valuation.map_neg, map_inv₀, hℓV,
      D.valuation_root V D.root, inv_one, one_mul, one_mul, D.mul_pow_eq, ← map_pow, hζ] at h8
    rw [h8]
    -- the difference is a polynomial in `t` vanishing at `β`, divided by a unit
    let A : K[X] := -((1 - X) * (X - C α) ^ (ℓ - 1))
    let Q : K[X] := A * C (β ^ (ℓ - 1)) - C (A.eval β) * X ^ (ℓ - 1)
    have hQ : Q.IsRoot β := by simp [Q, IsRoot]
    have h9 : -((1 - t) * (1 - algebraMap K L α / t) ^ (ℓ - 1)) - algebraMap K L b =
        aeval t Q * (t ^ (ℓ - 1) * algebraMap K L β ^ (ℓ - 1))⁻¹ := by
      have h10 : A.eval β = b * β ^ (ℓ - 1) := by
        simp only [A, b, eval_neg, eval_mul, eval_sub, eval_one, eval_X, eval_pow, eval_C]
        rw [one_sub_div hβ0, div_pow]
        field_simp
      have h11 : aeval t A = -((1 - t) * (1 - algebraMap K L α / t) ^ (ℓ - 1)) *
          t ^ (ℓ - 1) := by
        simp only [A, map_neg, map_mul, map_sub, map_one, aeval_X, map_pow, aeval_C]
        rw [one_sub_div ht0, div_pow]
        field_simp
      simp only [Q, map_sub, map_mul, aeval_C, map_pow, aeval_X]
      rw [h10, h11, map_mul, map_pow]
      field_simp
    rw [h9, map_mul, map_inv₀, map_mul, map_pow, map_pow, htV, hH.const_eq hV hβ0, one_pow,
      one_mul, inv_one, mul_one]
    exact hH.valuation_aeval_le hV hQ

/-- A polynomial denominator for a function without poles on the chosen node annulus gives a
cutoff whose product with the function is regular over the punctured line, in §5,
`prop:arbitrary-roots`, of *The p-adic section conjecture* (6 October 2026). -/
theorem exists_cutoff [IsAlgClosed K] (D : IsCyclicCover W t z α η ℓ)
    (hH : IsPunctured K t H) (hℓ0 : (ℓ : L) ≠ 0)
    (h₂ : W.valuation (algebraMap K L α) < W.valuation (algebraMap K L ρ₂))
    (h₁ : W.valuation (algebraMap K L ρ₁) < 1) {x : L}
    (hx : ∀ V ∈ H, ∀ β ζ : K, V.valuation (t - algebraMap K L β) < 1 →
      V.valuation (z - algebraMap K L ζ) < 1 →
      W.valuation (algebraMap K L α) < W.valuation (algebraMap K L β) →
      W.valuation (algebraMap K L β) < 1 → W.valuation (algebraMap K L (ζ - η)) < 1 →
        V.valuation x ≤ 1) {q : K[X]} (hq : q ≠ 0)
    (hqx : ∀ V ∈ H, V.valuation (aeval t q * x) ≤ 1) :
    ∃ d, IsCutoff W t z ρ₁ ρ₂ η H d ∧ ∀ V ∈ H, V.valuation (d * x) ≤ 1 := by
  have key (s : Multiset K) : ∃ d, IsCutoff W t z ρ₁ ρ₂ η H d ∧ ∀ V ∈ H,
      V.valuation x ≤ 1 ∨
        V.valuation d ≤ V.valuation (aeval t (s.map fun a ↦ X - C a).prod) := by
    induction s using Multiset.induction_on with
    | empty => exact ⟨1, .one ⟨α, D.lt_one⟩, fun V _ ↦ .inr (by simp)⟩
    | cons a s ih =>
      obtain ⟨d, hd, hdv⟩ := ih
      obtain ⟨e, he, hev⟩ := D.exists_cutoff_root (ρ₁ := ρ₁) (ρ₂ := ρ₂) hH hℓ0 h₂ h₁ hx a
      refine ⟨e * d, he.mul hd, fun V hV ↦ ?_⟩
      rcases hdv V hV with h | h
      · exact .inl h
      rcases hev V hV with h' | h'
      · exact .inl h'
      right
      rw [Multiset.map_cons, Multiset.prod_cons, map_mul, map_mul, map_mul, map_sub, aeval_X,
        aeval_C]
      exact mul_le_mul' h' h
  obtain ⟨d, hd, hdv⟩ := key q.roots
  refine ⟨d, hd, fun V hV ↦ ?_⟩
  rcases hdv V hV with h | h
  · rw [map_mul]; exact mul_le_one' (hd.regular V hV) h
  · refine le_trans ?_ (hqx V hV)
    have h9 : aeval t q = algebraMap K L q.leadingCoeff *
        aeval t (q.roots.map fun a ↦ X - C a).prod := by
      conv_lhs => rw [(IsAlgClosed.splits q).eq_prod_roots]
      rw [map_mul, aeval_C]
    rw [h9, map_mul, map_mul, map_mul, hH.const_eq hV (leadingCoeff_ne_zero.mpr hq), one_mul]
    exact mul_le_mul_left h _

/-- A function without poles on the chosen annulus can be multiplied by a cyclic-cover cutoff
arbitrarily close to one there, so that the product is regular over the punctured line and
arbitrarily small on the other annuli. This extends one local root in §5,
`prop:arbitrary-roots`, of *The p-adic section conjecture* (6 October 2026). -/
theorem exists_extension [IsAlgClosed K] (D : IsCyclicCover W t z α η ℓ)
    (hH : IsPunctured K t H) (hℓ0 : (ℓ : L) ≠ 0)
    (h₂ : W.valuation (algebraMap K L α) < W.valuation (algebraMap K L ρ₂))
    (h₁ : W.valuation (algebraMap K L ρ₁) < 1) {x : L}
    (hx : ∀ V ∈ H, ∀ β ζ : K, V.valuation (t - algebraMap K L β) < 1 →
      V.valuation (z - algebraMap K L ζ) < 1 →
      W.valuation (algebraMap K L α) < W.valuation (algebraMap K L β) →
      W.valuation (algebraMap K L β) < 1 → W.valuation (algebraMap K L (ζ - η)) < 1 →
        V.valuation x ≤ 1) {q : K[X]} (hq : q ≠ 0)
    (hqx : ∀ V ∈ H, V.valuation (aeval t q * x) ≤ 1)
    (hbdd : ∀ f : L, (∀ V ∈ H, V.valuation f ≤ 1) → Bdd K (collar W t ρ₁ ρ₂) f)
    {ε : K} (hε : ε ≠ 0) (hε1 : W.valuation (algebraMap K L ε) ≤ 1) :
    ∃ d ∈ K⟮t⟯⟮z⟯, (∀ V ∈ H, V.valuation d ≤ 1 ∧ V.valuation (d * x) ≤ 1) ∧
      ∀ V ∈ collar W t ρ₁ ρ₂, V.valuation d ≤ 1 ∧
        (V.valuation (z - algebraMap K L η) < 1 →
          V.valuation (d - 1) ≤ V.valuation (algebraMap K L ε)) ∧
        (¬ V.valuation (z - algebraMap K L η) < 1 →
          V.valuation d ≤ V.valuation (algebraMap K L ε) ∧
            V.valuation (d * x) ≤ V.valuation (algebraMap K L ε)) := by
  obtain ⟨d, hd, hdx⟩ := D.exists_cutoff hH hℓ0 h₂ h₁ hx hq hqx
  obtain ⟨B, hB, hBv⟩ := hbdd _ hdx
  obtain ⟨s, hsM, hsH, hsS, hs⟩ := hd.exists_sharpen D.isCoatom hε
  obtain ⟨κ, hκ, hκv⟩ := exists_collar_bound t h₂ h₁
  obtain ⟨ε', hε', hε'v⟩ := exists_min_const W ε (ε / B)
  have hε'0 : ε' ≠ 0 := by rcases hε' with rfl | rfl <;> [exact hε; exact div_ne_zero hε hB]
  obtain ⟨n, hn⟩ := exists_pow_le_const D.isCoatom hκ hε'0
  have he := (D.isCutoff_cut (ρ₁ := ρ₁) (ρ₂ := ρ₂) hH hℓ0 h₂ h₁ (ζ := η) (by simp)).pow
    ⟨α, D.lt_one⟩ n
  obtain ⟨r, hrM, hrH, hrS, hr⟩ := he.exists_sharpen D.isCoatom hε
  set e := cut t z α η ℓ η ^ n
  refine ⟨(e * r) * (d * s), mul_mem (mul_mem he.mem hrM) (mul_mem hd.mem hsM),
    fun V hV ↦ ⟨?_, ?_⟩, fun V hV ↦ ⟨?_, fun hz ↦ ?_, fun hz ↦ ?_⟩⟩
  · simp only [map_mul]
    exact mul_le_one' (mul_le_one' (he.regular V hV) (hrH V hV))
      (mul_le_one' (hd.regular V hV) (hsH V hV))
  · rw [show e * r * (d * s) * x = (e * r) * s * (d * x) by ring]
    simp only [map_mul _ (_ * _) , map_mul _ e]
    exact mul_le_one' (mul_le_one' (mul_le_one' (he.regular V hV) (hrH V hV)) (hsH V hV))
      (hdx V hV)
  · simp only [map_mul]
    exact mul_le_one' (mul_le_one' (he.le_one V hV) (hrS V hV))
      (mul_le_one' (hd.le_one V hV) (hsS V hV))
  · exact sub_one_mul_le ((hV.2.1.isEquiv.le_one_iff_le_one).mpr hε1) (hr V hV hz) (hs V hV hz)
  · have h3 : V.valuation e ≤ V.valuation (algebraMap K L ε') := by
      obtain ⟨h3, h4, h5, h6⟩ := hκv V hV
      simp only [e]
      rw [map_pow]
      exact (pow_le_pow_left₀ zero_le (D.valuation_cut_le hV.2.1 hκ h3 h4 h5 h6 hz) n).trans
        (hn V hV.2.1)
    constructor
    · rw [show e * r * (d * s) = e * (r * d * s) by ring, map_mul]
      refine (mul_le_of_le_one_right zero_le ?_).trans (h3.trans (hε'v V hV.2.1).1)
      simp only [map_mul]
      exact mul_le_one' (mul_le_one' (hrS V hV) (hd.le_one V hV)) (hsS V hV)
    · rw [show e * r * (d * s) * x = e * (d * x) * (r * s) by ring, map_mul]
      refine (mul_le_of_le_one_right zero_le ?_).trans ?_
      · rw [map_mul]; exact mul_le_one' (hrS V hV) (hsS V hV)
      · rw [map_mul, show algebraMap K L ε = algebraMap K L (ε / B) * algebraMap K L B by
          rw [← map_mul, div_mul_cancel₀ _ hB], map_mul]
        exact mul_le_mul' (h3.trans (hε'v V hV.2.1).2) (hBv V hV)

end IsCyclicCover

/-- The `m`-th powers of two close elements are close. -/
theorem valuation_pow_sub_pow_le {V : ValuationSubring L} {x y : L} {B e : V.ValueGroup}
    (hx : V.valuation x ≤ B) (hy : V.valuation y ≤ B) (h : V.valuation (x - y) ≤ e) {m : ℕ}
    (hm : 0 < m) : V.valuation (x ^ m - y ^ m) ≤ B ^ (m - 1) * e := by
  rw [← (Commute.all x y).geom_sum₂_mul m, map_mul]
  refine mul_le_mul' (V.valuation.map_sum_le fun i hi ↦ ?_) h
  have : m - 1 = i + (m - 1 - i) := by have := Finset.mem_range.mp hi; omega
  rw [map_mul, map_pow, map_pow, this, pow_add, Nat.add_sub_cancel_left]
  exact mul_le_mul' (pow_le_pow_left₀ zero_le hx i) (pow_le_pow_left₀ zero_le hy _)

/-- Local approximate inverse-coordinate roots on all node annuli can be patched into one function
regular over the punctured line, with `t x ^ m - 1 = t y + (α/t) w` and `y`, `w` bounded by
one on the closed collar. This is the patching step of §5, `prop:arbitrary-roots`, of *The
p-adic section conjecture* (6 October 2026). -/
theorem exists_patched [IsAlgClosed K] {W : ValuationSubring L} {t z : L} {α : K} {ℓ : ℕ}
    {ρ₁ ρ₂ : K} {H : Set (ValuationSubring L)} {η₀ : K} (hη₀ : η₀ ^ ℓ = -1)
    (D : ∀ η : K, η ^ ℓ = -1 → IsCyclicCover W t z α η ℓ)
    (hH : IsPunctured K t H) (hℓ0 : (ℓ : L) ≠ 0)
    (h₂ : W.valuation (algebraMap K L α) < W.valuation (algebraMap K L ρ₂))
    (h₂₁ : W.valuation (algebraMap K L ρ₂) ≤ W.valuation (algebraMap K L ρ₁))
    (h₁ : W.valuation (algebraMap K L ρ₁) < 1)
    (hbdd : ∀ f : L, (∀ V ∈ H, V.valuation f ≤ 1) → Bdd K (collar W t ρ₁ ρ₂) f)
    {Q : Subfield L} (hQ : ∀ f ∈ K⟮t⟯⟮z⟯, f ∈ Q) {m : ℕ} (hm : 0 < m)
    (hloc : ∀ η : K, η ^ ℓ = -1 → ∃ x ∈ Q,
      (∃ q : K[X], q ≠ 0 ∧ ∀ V ∈ H, V.valuation (aeval t q * x) ≤ 1) ∧
      (∀ V ∈ H, ∀ β ζ : K, V.valuation (t - algebraMap K L β) < 1 →
        V.valuation (z - algebraMap K L ζ) < 1 →
        W.valuation (algebraMap K L α) < W.valuation (algebraMap K L β) →
        W.valuation (algebraMap K L β) < 1 → W.valuation (algebraMap K L (ζ - η)) < 1 →
          V.valuation x ≤ 1) ∧
      ∃ P R : K[X], (∀ V ∈ collar W t ρ₁ ρ₂,
          V.valuation (aeval t P) ≤ 1 ∧ V.valuation (aeval (algebraMap K L α / t) R) ≤ 1) ∧
        ∀ V ∈ collar W t ρ₁ ρ₂, V.valuation (z - algebraMap K L η) < 1 →
          V.valuation (t * x ^ m - 1 - (t * aeval t P +
            algebraMap K L α / t * aeval (algebraMap K L α / t) R)) ≤
              V.valuation (algebraMap K L ρ₂)) :
    ∃ x ∈ Q, ∃ y ∈ Q, ∃ w ∈ Q,
      (∀ V ∈ H, V.valuation x ≤ 1 ∧ V.valuation y ≤ 1 ∧ V.valuation w ≤ 1) ∧
      (∀ V ∈ collar W t ρ₁ ρ₂, V.valuation y ≤ 1 ∧ V.valuation w ≤ 1) ∧
      t * x ^ m - 1 = t * y + algebraMap K L α / t * w := by
  classical
  have D₀ := D η₀ hη₀
  have ht0 := D₀.transcendental.ne_zero
  have htM : t ∈ K⟮t⟯⟮z⟯ := IntermediateField.algebraMap_mem K⟮t⟯⟮z⟯
    (⟨t, IntermediateField.mem_adjoin_simple_self K t⟩ : K⟮t⟯)
  have hcM (c : K) : algebraMap K L c ∈ K⟮t⟯⟮z⟯ := IntermediateField.algebraMap_mem K⟮t⟯⟮z⟯
    (⟨_, IntermediateField.algebraMap_mem K⟮t⟯ c⟩ : K⟮t⟯)
  have haM (u : L) (hu : u ∈ K⟮t⟯⟮z⟯) (P : K[X]) : aeval u P ∈ K⟮t⟯⟮z⟯ := by
    rw [aeval_eq_sum_range]
    refine sum_mem fun i _ ↦ ?_
    rw [Algebra.smul_def]
    exact mul_mem (hcM _) (pow_mem hu i)
  have hρ₂0 : ρ₂ ≠ 0 := IsCyclicCover.ne_zero_of_lt h₂
  have hρ₂0' : algebraMap K L ρ₂ ≠ 0 := (_root_.map_ne_zero _).mpr hρ₂0
  have hρ₂1 : W.valuation (algebraMap K L ρ₂) < 1 := h₂₁.trans_lt h₁
  -- the points of the collar lie on exactly one annulus
  let Z := (nthRoots ℓ (-1 : K)).toFinset
  have hZ (η : K) : η ∈ Z ↔ η ^ ℓ = -1 := by
    rw [Multiset.mem_toFinset, mem_nthRoots D₀.prime.pos]
  obtain ⟨κ, hκ, hκv⟩ := IsCyclicCover.exists_collar_bound t h₂ h₁
  have hnear (V) (hV : V ∈ collar W t ρ₁ ρ₂) :
      ∃ η ∈ Z, V.valuation (z - algebraMap K L η) < 1 := by
    obtain ⟨h3, h4, -, -⟩ := hκv V hV
    obtain ⟨ξ, hξ, h⟩ := D₀.exists_root_near h3 h4
    exact ⟨ξ, (hZ ξ).mpr hξ, h⟩
  have hdisj (V) (hV : V ∈ collar W t ρ₁ ρ₂) (η) (hη : η ∈ Z) (ξ) (hξ : ξ ∈ Z) (hne : ξ ≠ η)
      (h : V.valuation (z - algebraMap K L η) < 1) :
      ¬ V.valuation (z - algebraMap K L ξ) < 1 := by
    intro h'
    have hη1 := (D η ((hZ η).mp hη)).valuation_root V ((hZ η).mp hη)
    have hη0 : algebraMap K L η ≠ 0 :=
      (_root_.map_ne_zero _).mpr (D η ((hZ η).mp hη)).root_ne_zero
    have hℓV : V.valuation (ℓ : L) = 1 := by
      simpa using (hV.2.1.isEquiv.eq_one_iff_eq_one (x := (ℓ : K))).mpr
        (by simpa using D₀.valuation_prime)
    have h3 : V.valuation (algebraMap K L ξ * (algebraMap K L η)⁻¹ - 1) < 1 := by
      rw [show algebraMap K L ξ * (algebraMap K L η)⁻¹ - 1 =
        ((z - algebraMap K L η) - (z - algebraMap K L ξ)) * (algebraMap K L η)⁻¹ by
          rw [sub_sub_sub_cancel_left, sub_mul, mul_inv_cancel₀ hη0], map_mul, map_inv₀, hη1,
        inv_one, mul_one]
      exact V.valuation.map_sub_lt h h'
    have h4 := sub_one_le_of_pow hℓV h3
    rw [mul_pow, inv_pow, ← map_pow, ← map_pow, (hZ η).mp hη, (hZ ξ).mp hξ, mul_inv_cancel₀
      (by simp), sub_self, map_zero, map_eq_zero, sub_eq_zero, mul_inv_eq_one₀ hη0] at h4
    exact hne ((algebraMap K L).injective h4)
  -- the local functions and their extensions
  let ε := ρ₂ ^ (m + 1)
  have hε : ε ≠ 0 := pow_ne_zero _ hρ₂0
  have hε1 : W.valuation (algebraMap K L ε) ≤ 1 := by
    simp only [ε]
    rw [map_pow, map_pow]
    exact pow_le_one₀ zero_le hρ₂1.le
  have hall (η : K) : ∃ x ∈ Q, ∃ (P R : K[X]), ∃ d ∈ K⟮t⟯⟮z⟯, η ∈ Z →
      ((∀ V ∈ H, V.valuation d ≤ 1 ∧ V.valuation (d * x) ≤ 1) ∧
        ∀ V ∈ collar W t ρ₁ ρ₂, (V.valuation (aeval t P) ≤ 1 ∧
          V.valuation (aeval (algebraMap K L α / t) R) ≤ 1) ∧ V.valuation d ≤ 1 ∧
          (V.valuation (z - algebraMap K L η) < 1 →
            V.valuation (d - 1) ≤ V.valuation (algebraMap K L ε) ∧
            V.valuation (t * x ^ m - 1 - (t * aeval t P +
              algebraMap K L α / t * aeval (algebraMap K L α / t) R)) ≤
                V.valuation (algebraMap K L ρ₂)) ∧
          (¬ V.valuation (z - algebraMap K L η) < 1 →
            V.valuation d ≤ V.valuation (algebraMap K L ε) ∧
              V.valuation (d * x) ≤ V.valuation (algebraMap K L ε))) := by
    by_cases hη : η ∈ Z
    · obtain ⟨x, hxQ, ⟨q, hq, hqx⟩, hx, P, R, hPR, hxm⟩ := hloc η ((hZ η).mp hη)
      obtain ⟨d, hdM, hdH, hd⟩ := (D η ((hZ η).mp hη)).exists_extension hH hℓ0 h₂ h₁ hx hq hqx
        hbdd hε hε1
      exact ⟨x, hxQ, P, R, d, hdM, fun _ ↦ ⟨hdH, fun V hV ↦ ⟨hPR V hV, (hd V hV).1,
        fun h ↦ ⟨(hd V hV).2.1 h, hxm V hV h⟩, (hd V hV).2.2⟩⟩⟩
    · exact ⟨0, zero_mem _, 0, 0, 0, zero_mem _, fun h ↦ (hη h).elim⟩
  choose x hxQ P R d hdM hall using hall
  let X₀ := ∑ η ∈ Z, d η * x η
  let Y₀ := ∑ η ∈ Z, d η * aeval t (P η)
  let W₀ := ∑ η ∈ Z, d η * aeval (algebraMap K L α / t) (R η)
  let e := t * X₀ ^ m - 1 - (t * Y₀ + algebraMap K L α / t * W₀)
  -- the error is at most `|ρ₂| ≤ |t|`
  have he (V) (hV : V ∈ collar W t ρ₁ ρ₂) :
      V.valuation e ≤ V.valuation (algebraMap K L ρ₂) := by
    obtain ⟨η, hη, hηz⟩ := hnear V hV
    obtain ⟨h3, h4, -, -⟩ := hκv V hV
    have h4' := D₀.valuation_div_lt_one h3
    obtain ⟨⟨hP1, hR1⟩, hd1, hnr, -⟩ := (hall η hη).2 V hV
    obtain ⟨hdη, hxη⟩ := hnr hηz
    have hoth (ξ) (hξ : ξ ∈ Z.erase η) := by
      obtain ⟨hne, hξZ⟩ := Finset.mem_erase.mp hξ
      exact ((hall ξ hξZ).2 V hV).2.2.2 (hdisj V hV η hη ξ hξZ hne hηz)
    have hρV : V.valuation (algebraMap K L ρ₂) ≤ 1 :=
      (hV.2.1.isEquiv.lt_one_iff_lt_one.mpr hρ₂1).le
    have hρV0 : 0 < V.valuation (algebraMap K L ρ₂) := (Valuation.pos_iff _).mpr hρ₂0'
    have hεV : V.valuation (algebraMap K L ε) = V.valuation (algebraMap K L ρ₂) ^ (m + 1) := by
      simp only [ε, map_pow]
    have hερ : V.valuation (algebraMap K L ε) ≤ V.valuation (algebraMap K L ρ₂) := by
      rw [hεV]; exact pow_le_of_le_one zero_le hρV (by omega)
    -- the size of the local root
    have hxB : V.valuation (x η) ≤ (V.valuation (algebraMap K L ρ₂))⁻¹ := by
      have h5 : V.valuation (t * x η ^ m) ≤ 1 := by
        rw [show t * x η ^ m = (t * x η ^ m - 1 - (t * aeval t (P η) + algebraMap K L α / t *
          aeval (algebraMap K L α / t) (R η))) + (1 + (t * aeval t (P η) + algebraMap K L α / t *
          aeval (algebraMap K L α / t) (R η))) by ring]
        refine V.valuation.map_add_le (hxη.trans hρV) (V.valuation.map_add_le (by simp)
          (V.valuation.map_add_le ?_ ?_)) <;> rw [map_mul]
        · exact mul_le_one' h4.le hP1
        · exact mul_le_one' h4'.le hR1
      have h6 : (V.valuation (algebraMap K L ρ₂) * V.valuation (x η)) ^ m ≤ 1 := by
        rw [mul_pow]
        refine le_trans (mul_le_mul_left ((pow_le_of_le_one zero_le hρV hm.ne').trans
          hV.2.2.1) _) ?_
        rwa [← map_pow, ← map_mul]
      have h7 := (pow_le_one_iff_of_nonneg zero_le hm.ne').mp h6
      rwa [← one_div, le_div_iff₀ hρV0, mul_comm]
    have hdiff (f : K → L) {B : V.ValueGroup} (hB : V.valuation (algebraMap K L ε) ≤ B)
        (h5 : ∀ ξ ∈ Z.erase η, V.valuation (d ξ * f ξ) ≤ B)
        (h6 : V.valuation (algebraMap K L ε) * V.valuation (f η) ≤ B) :
        V.valuation (∑ ξ ∈ Z, d ξ * f ξ - f η) ≤ B := by
      rw [← Finset.add_sum_erase Z _ hη, show d η * f η + ∑ ξ ∈ Z.erase η, d ξ * f ξ - f η =
        (d η - 1) * f η + ∑ ξ ∈ Z.erase η, d ξ * f ξ by ring]
      refine V.valuation.map_add_le ?_ (V.valuation.map_sum_le h5)
      rw [map_mul]
      exact (mul_le_mul_left hdη _).trans h6
    have hX : V.valuation (X₀ - x η) ≤ V.valuation (algebraMap K L ρ₂) ^ m := by
      refine hdiff x ?_ (fun ξ hξ ↦ (hoth ξ hξ).2.trans ?_) ?_
      · rw [hεV]; exact pow_le_pow_right_of_le_one' hρV (by omega)
      · rw [hεV]; exact pow_le_pow_right_of_le_one' hρV (by omega)
      · refine (mul_le_mul_right hxB _).trans ?_
        rw [hεV, pow_succ, mul_inv_cancel_right₀ hρV0.ne']
    have hY : V.valuation (Y₀ - aeval t (P η)) ≤ V.valuation (algebraMap K L ρ₂) := by
      refine hdiff (fun ξ ↦ aeval t (P ξ)) hερ (fun ξ hξ ↦ ?_)
        ((mul_le_of_le_one_right zero_le hP1).trans hερ)
      rw [map_mul]
      exact (mul_le_of_le_one_right zero_le
        ((hall ξ (Finset.mem_of_mem_erase hξ)).2 V hV).1.1).trans ((hoth ξ hξ).1.trans hερ)
    have hW : V.valuation (W₀ - aeval (algebraMap K L α / t) (R η)) ≤
        V.valuation (algebraMap K L ρ₂) := by
      refine hdiff (fun ξ ↦ aeval (algebraMap K L α / t) (R ξ)) hερ (fun ξ hξ ↦ ?_)
        ((mul_le_of_le_one_right zero_le hR1).trans hερ)
      rw [map_mul]
      exact (mul_le_of_le_one_right zero_le
        ((hall ξ (Finset.mem_of_mem_erase hξ)).2 V hV).1.2).trans ((hoth ξ hξ).1.trans hερ)
    have hXm : V.valuation (X₀ ^ m - x η ^ m) ≤ V.valuation (algebraMap K L ρ₂) := by
      have hXB : V.valuation X₀ ≤ (V.valuation (algebraMap K L ρ₂))⁻¹ := by
        rw [← sub_add_cancel X₀ (x η)]
        refine V.valuation.map_add_le (hX.trans ?_) hxB
        exact (pow_le_one₀ zero_le hρV).trans ((one_le_inv₀ hρV0).mpr hρV)
      refine (valuation_pow_sub_pow_le hXB hxB hX hm).trans (le_of_eq ?_)
      obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
      rw [Nat.add_sub_cancel, inv_pow, pow_succ, inv_mul_cancel_left₀ (pow_pos hρV0 n).ne']
    rw [show e = (t * x η ^ m - 1 - (t * aeval t (P η) + algebraMap K L α / t *
        aeval (algebraMap K L α / t) (R η))) + (t * (X₀ ^ m - x η ^ m) -
          (t * (Y₀ - aeval t (P η)) + algebraMap K L α / t *
            (W₀ - aeval (algebraMap K L α / t) (R η)))) by simp only [e]; ring]
    refine V.valuation.map_add_le hxη (V.valuation.map_sub_le ?_ (V.valuation.map_add_le ?_ ?_))
      <;> rw [map_mul]
    · exact (mul_le_of_le_one_left zero_le h4.le).trans hXm
    · exact (mul_le_of_le_one_left zero_le h4.le).trans hY
    · exact (mul_le_of_le_one_left zero_le h4'.le).trans hW
  -- regularity
  have hαt (V) (hV : V ∈ H) : V.valuation (algebraMap K L α / t) ≤ 1 := by
    rw [map_div₀, hH.valuation_eq_one V hV, div_one]
    exact hH.const_le hV α
  have hXH (V) (hV : V ∈ H) : V.valuation X₀ ≤ 1 :=
    V.valuation.map_sum_le fun η hη ↦ ((hall η hη).1 V hV).2
  have hYH (V) (hV : V ∈ H) : V.valuation Y₀ ≤ 1 :=
    V.valuation.map_sum_le fun η hη ↦ by
      rw [map_mul]
      exact mul_le_one' ((hall η hη).1 V hV).1
        (IsDiscreteValuationRing.valuation_aeval_le_one V.valuation (hH.const_le hV) _ t
          (hH.valuation_eq_one V hV).le)
  have hWH (V) (hV : V ∈ H) : V.valuation W₀ ≤ 1 :=
    V.valuation.map_sum_le fun η hη ↦ by
      rw [map_mul]
      exact mul_le_one' ((hall η hη).1 V hV).1
        (IsDiscreteValuationRing.valuation_aeval_le_one V.valuation (hH.const_le hV) _ _
          (hαt V hV))
  have hX₀Q : X₀ ∈ Q := sum_mem fun η _ ↦ mul_mem (hQ _ (hdM η)) (hxQ η)
  have hY₀Q : Y₀ ∈ Q := hQ _ (sum_mem fun η _ ↦ mul_mem (hdM η) (haM t htM _))
  have hW₀Q : W₀ ∈ Q :=
    hQ _ (sum_mem fun η _ ↦ mul_mem (hdM η) (haM _ (div_mem (hcM α) htM) _))
  have htQ := hQ t htM
  have hαQ := hQ _ (div_mem (hcM α) htM)
  refine ⟨X₀, hX₀Q, Y₀ + e / t, add_mem hY₀Q (div_mem (sub_mem (sub_mem (mul_mem htQ
    (pow_mem hX₀Q m)) (one_mem _)) (add_mem (mul_mem htQ hY₀Q) (mul_mem hαQ hW₀Q))) htQ),
    W₀, hW₀Q, fun V hV ↦ ⟨hXH V hV, ?_, hWH V hV⟩, fun V hV ↦ ⟨?_, ?_⟩, ?_⟩
  · have htV := hH.valuation_eq_one V hV
    refine V.valuation.map_add_le (hYH V hV) ?_
    rw [map_div₀, htV, div_one]
    refine V.valuation.map_sub_le (V.valuation.map_sub_le ?_ (by simp))
      (V.valuation.map_add_le ?_ ?_) <;> rw [map_mul]
    · rw [map_pow, htV, one_mul]; exact pow_le_one₀ zero_le (hXH V hV)
    · rw [htV, one_mul]; exact hYH V hV
    · exact mul_le_one' (hαt V hV) (hWH V hV)
  · refine V.valuation.map_add_le (V.valuation.map_sum_le fun η hη ↦ ?_) ?_
    · rw [map_mul]
      exact mul_le_one' ((hall η hη).2 V hV).2.1 ((hall η hη).2 V hV).1.1
    · rw [map_div₀]
      exact (div_le_one₀ ((Valuation.pos_iff _).mpr ht0)).mpr ((he V hV).trans hV.2.2.1)
  · refine V.valuation.map_sum_le fun η hη ↦ ?_
    rw [map_mul]
    exact mul_le_one' ((hall η hη).2 V hV).2.1 ((hall η hη).2 V hV).1.2
  · rw [mul_add, mul_div_cancel₀ _ ht0]
    simp only [e]
    ring

end NodeAnnulus

end SectionConjecture.Phase2
