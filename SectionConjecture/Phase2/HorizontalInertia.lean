import SectionConjecture.PartI.FreeCover
import SectionConjecture.PartI.PointSection
import SectionConjecture.Ported.WeilCurves.ConstantExtension.Basic

/-!
# Local ramification bounds and powers of inertia

The algebraic part of the second stage of the p-adic completion theorem
(*The p-adic section conjecture*, §§5-6, `prop:arbitrary-roots`, `sec:realization`).
A bound on the value groups at all horizontal valuations bounds the order of inertia.
The same calculation applies to relative ramification bounds and to unramified upper covers.
No normality of the covers is needed.
-/

namespace SectionConjecture.Phase2

section TameValuation

variable {E M Γ₀ : Type*} [Field E] [Field M] [Algebra E M]
  [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation M Γ₀}

private theorem valuation_apply_lt_one_iff {σ : Gal(M / E)}
    (hσ : ∀ z, v (σ z) ≤ 1 ↔ v z ≤ 1) (z : M) : v (σ z) < 1 ↔ v z < 1 := by
  by_cases h0 : z = 0
  · simp [h0]
  have hz : 0 < v z := zero_lt_iff.mpr ((map_ne_zero v).mpr h0)
  have hσz : 0 < v (σ z) :=
    zero_lt_iff.mpr ((map_ne_zero v).mpr ((map_ne_zero σ).mpr h0))
  have h := hσ z⁻¹
  simp only [map_inv₀, inv_le_one₀ hz, inv_le_one₀ hσz] at h
  simpa only [not_le] using not_congr h

private theorem valuation_pow_apply_le_one_iff {σ : Gal(M / E)}
    (hσ : ∀ z, v (σ z) ≤ 1 ↔ v z ≤ 1) (n : ℕ) (z : M) :
    v ((σ ^ n) z) ≤ 1 ↔ v z ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', AlgEquiv.mul_apply, hσ, ih]

private theorem pow_apply_eq_self {σ : Gal(M / E)} {y : M} (h : σ y = y) (n : ℕ) :
    (σ ^ n) y = y := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', AlgEquiv.mul_apply, ih, h]

private theorem valuation_eq_one_of_mem_constants {C : Subfield M}
    (hC : ∀ c ∈ C, v c ≤ 1) {c : M} (hc : c ∈ C) (h0 : c ≠ 0) : v c = 1 := by
  have hpos : 0 < v c := zero_lt_iff.mpr ((map_ne_zero v).mpr h0)
  have h := hC c⁻¹ (inv_mem hc)
  rw [map_inv₀, inv_le_one₀ hpos] at h
  exact le_antisymm (hC c hc) h

/-- In residue characteristic zero, `θ ^ n - 1` and `θ - 1` have the same value
when `θ` is congruent to one. -/
private theorem valuation_pow_sub_one {θ : M} {n : ℕ} (hn : v (n : M) = 1)
    (hnat : ∀ i : ℕ, v (i : M) ≤ 1) (hθ : v (θ - 1) < 1) :
    v (θ ^ n - 1) = v (θ - 1) := by
  by_cases h1 : θ = 1
  · rw [h1, one_pow]
  have he : 0 < v (θ - 1) :=
    zero_lt_iff.mpr ((map_ne_zero v).mpr (sub_ne_zero.mpr h1))
  have hθ1 : v θ ≤ 1 := by
    have h := v.map_add (θ - 1) 1
    rw [sub_add_cancel, map_one, max_eq_right hθ.le] at h
    exact h
  have h (i : ℕ) : v (θ ^ i - 1 - i * (θ - 1)) < v (θ - 1) := by
    induction i with
    | zero => simpa using he
    | succ i ih =>
      have hd : θ ^ (i + 1) - 1 - ((i + 1 : ℕ) : M) * (θ - 1) =
          θ * (θ ^ i - 1 - i * (θ - 1)) + i * ((θ - 1) * (θ - 1)) := by
        push_cast
        ring
      rw [hd]
      refine v.map_add_lt ?_ ?_
      · rw [map_mul]
        exact (mul_le_of_le_one_left' hθ1).trans_lt ih
      · rw [map_mul, map_mul]
        exact (mul_le_of_le_one_left' (hnat i)).trans_lt (mul_lt_of_lt_one_left he hθ)
  have hnv : v ((n : M) * (θ - 1)) = v (θ - 1) := by rw [map_mul, hn, one_mul]
  have hlt : v (θ ^ n - 1 - n * (θ - 1)) < v ((n : M) * (θ - 1)) := by
    rw [hnv]
    exact h n
  calc
    v (θ ^ n - 1) = v ((n : M) * (θ - 1) + (θ ^ n - 1 - n * (θ - 1))) := by
      congr 1
      ring
    _ = v ((n : M) * (θ - 1)) := v.map_add_eq_of_lt_left hlt
    _ = v (θ - 1) := hnv

/-- Displacement of integral elements is bounded by displacement of a uniformizer,
up to an arbitrarily high power of it. -/
private theorem valuation_displacement_le {C D : Subfield M} (hCD : C ≤ D)
    (hres : ∀ z, v z ≤ 1 → ∃ c ∈ C, v (z - c) < 1)
    {g : Gal(M / E)} (hg : ∀ z, v (g z) ≤ 1 ↔ v z ≤ 1) (hgC : ∀ c ∈ C, g c = c)
    {x : M} (hxD : x ∈ D) (hx0 : x ≠ 0) (hx1 : v x ≤ 1)
    (hunif : ∀ u ∈ D, v u < 1 → v u ≤ v x) (m : ℕ) :
    ∀ z ∈ D, v z ≤ 1 → v (g z - z) ≤ max (v (g x - x)) (v x ^ m) := by
  induction m with
  | zero =>
    intro z _ hz
    rw [pow_zero]
    exact le_max_of_le_right ((v.map_sub (g z) z).trans (max_le ((hg z).mpr hz) hz))
  | succ m ih =>
    intro z hzD hz
    obtain ⟨c, hcC, hzc⟩ := hres z hz
    obtain ⟨u, huD, hu1, hxu⟩ : ∃ u ∈ D, v u ≤ 1 ∧ x * u = z - c := by
      have hzcD : z - c ∈ D := sub_mem hzD (hCD hcC)
      refine ⟨(z - c) / x, div_mem hzcD hxD, ?_, mul_div_cancel₀ _ hx0⟩
      rw [map_div₀]
      exact div_le_one_of_le₀ (hunif _ hzcD hzc) zero_le
    have hz' : z = c + x * u := by
      rw [hxu]
      ring
    have hd : g z - z = (g x - x) * g u + x * (g u - u) := by
      calc
        g z - z = g (c + x * u) - (c + x * u) := by rw [← hz']
        _ = _ := by
          rw [map_add, map_mul, hgC c hcC]
          ring
    rw [hd]
    refine (v.map_add _ _).trans (max_le ?_ ?_)
    · rw [map_mul]
      exact le_max_of_le_left (mul_le_of_le_one_right' ((hg u).mpr hu1))
    · rw [map_mul]
      rcases le_max_iff.mp (ih u huD hu1) with h | h
      · exact le_max_of_le_left ((mul_le_mul' hx1 h).trans_eq (one_mul _))
      · exact le_max_of_le_right
          ((mul_le_mul' le_rfl h).trans_eq (pow_succ' (v x) m).symm)

/-- The tame character: if `v(x)^n` is the value of a fixed element, the `n`-th power
of an inertia element multiplies `x` by a unit congruent to one. -/
private theorem exists_tame_quotient {C : Subfield M} (hC : ∀ c ∈ C, v c ≤ 1)
    (hres : ∀ z, v z ≤ 1 → ∃ c ∈ C, v (z - c) < 1)
    {σ : Gal(M / E)} (hσ : ∀ z, v (σ z) ≤ 1 ↔ v z ≤ 1) (hσC : ∀ c ∈ C, σ c = c)
    {x a : M} (hx0 : x ≠ 0) {n : ℕ} (hn : n ≠ 0) (ha : σ a = a)
    (hxa : v x ^ n = v a) :
    ∃ t : M, (σ ^ n) x = t * x ∧ v (t - 1) < 1 := by
  have hvx : v x ≠ 0 := (map_ne_zero v).mpr hx0
  have hlt := valuation_apply_lt_one_iff hσ
  obtain ⟨q, hxq⟩ : ∃ q, x ^ n * q = a :=
    ⟨a / x ^ n, mul_div_cancel₀ _ (pow_ne_zero n hx0)⟩
  obtain ⟨θ, hθx⟩ : ∃ θ, σ x = θ * x := ⟨σ x / x, (div_mul_cancel₀ _ hx0).symm⟩
  have hσxq : σ x ^ n * σ q = a := by rw [← map_pow, ← map_mul, hxq, ha]
  have hq : v q = 1 := by
    have h := congrArg v hxq
    rw [map_mul, map_pow, ← hxa] at h
    exact mul_left_cancel₀ (pow_ne_zero n hvx) (h.trans (mul_one _).symm)
  have hσq : v (σ q) = 1 :=
    le_antisymm ((hσ q).mpr hq.le) (not_lt.mp fun h ↦ ((hlt q).mp h).ne hq)
  have hvσx : v (σ x) = v x := by
    have h := congrArg v hσxq
    rw [map_mul, map_pow, hσq, mul_one, ← hxa] at h
    exact (pow_left_inj₀ zero_le zero_le hn).mp h
  have hθ : v θ = 1 := by
    have h := congrArg v hθx
    rw [map_mul, hvσx] at h
    exact (mul_right_cancel₀ hvx ((one_mul _).trans h)).symm
  have hθq : θ ^ n * σ q = q := by
    apply mul_left_cancel₀ (pow_ne_zero n hx0)
    calc
      x ^ n * (θ ^ n * σ q) = (θ * x) ^ n * σ q := by ring
      _ = x ^ n * q := by rw [← hθx, hσxq, hxq]
  obtain ⟨ζ, hζC, hζ⟩ := hres θ hθ.le
  obtain ⟨c, hcC, hc⟩ := hres q hq.le
  have hpow : v (θ ^ n - 1) < 1 := by
    have hd : (θ ^ n - 1) * σ q = (q - c) - σ (q - c) := by
      rw [sub_mul, hθq, one_mul, map_sub, hσC c hcC]
      ring
    have h := v.map_sub_lt hc ((hlt _).mpr hc)
    rwa [← hd, map_mul, hσq, mul_one] at h
  have hζpow (i : ℕ) : v (θ ^ i - ζ ^ i) < 1 := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hd : θ ^ (i + 1) - ζ ^ (i + 1) =
          θ * (θ ^ i - ζ ^ i) + ζ ^ i * (θ - ζ) := by ring
      rw [hd]
      refine v.map_add_lt ?_ ?_
      · rwa [map_mul, hθ, one_mul]
      · rw [map_mul]
        exact (mul_le_of_le_one_left' (hC _ (pow_mem hζC i))).trans_lt hζ
  have hζn : ζ ^ n = 1 := by
    by_contra h
    have h1 := valuation_eq_one_of_mem_constants hC
      (sub_mem (pow_mem hζC n) (one_mem C)) (sub_ne_zero.mpr h)
    have hd : ζ ^ n - 1 = (θ ^ n - 1) - (θ ^ n - ζ ^ n) := by ring
    rw [hd] at h1
    exact (v.map_sub_lt hpow (hζpow n)).ne h1
  have hiter (i : ℕ) : ∃ t, (σ ^ i) x = t * x ∧ v (t - ζ ^ i) < 1 := by
    induction i with
    | zero => exact ⟨1, by simp, by simp⟩
    | succ i ih =>
      obtain ⟨t, ht, ht1⟩ := ih
      refine ⟨σ t * θ, ?_, ?_⟩
      · rw [pow_succ', AlgEquiv.mul_apply, ht, map_mul, hθx, mul_assoc]
      · have hd : σ t * θ - ζ ^ (i + 1) = σ (t - ζ ^ i) * θ + ζ ^ i * (θ - ζ) := by
          rw [map_sub, hσC _ (pow_mem hζC i)]
          ring
        rw [hd]
        refine v.map_add_lt ?_ ?_
        · rw [map_mul, hθ, mul_one]
          exact (hlt _).mpr ht1
        · rw [map_mul]
          exact (mul_le_of_le_one_left' (hC _ (pow_mem hζC i))).trans_lt hζ
  obtain ⟨t, ht, ht1⟩ := hiter n
  rw [hζn] at ht1
  exact ⟨t, ht, ht1⟩

/-- The uniformizer is fixed: otherwise the unit `q` would move further than the
displacement bound allows. -/
private theorem apply_eq_of_uniformizer [CharZero M] {C D : Subfield M} (hCD : C ≤ D)
    (hC : ∀ c ∈ C, v c ≤ 1) (hres : ∀ z, v z ≤ 1 → ∃ c ∈ C, v (z - c) < 1)
    {g : Gal(M / E)} (hg : ∀ z, v (g z) ≤ 1 ↔ v z ≤ 1) (hgC : ∀ c ∈ C, g c = c)
    {x q t : M} (hxD : x ∈ D) (hx0 : x ≠ 0) (hx1 : v x < 1)
    (hunif : ∀ u ∈ D, v u < 1 → v u ≤ v x)
    (harch : ∀ b : M, b ≠ 0 → ∃ m : ℕ, v x ^ m < v b)
    {n : ℕ} (hn : n ≠ 0) (hqD : q ∈ D) (hq : v q = 1) (hgq : t ^ n * g q = q)
    (hgx : g x = t * x) (ht : v (t - 1) < 1) : g x = x := by
  by_contra hne
  have ht1 : t - 1 ≠ 0 := fun h ↦ hne (by rw [hgx, sub_eq_zero.mp h, one_mul])
  have hb : g x - x = (t - 1) * x := by
    rw [hgx]
    ring
  have hgq1 : v (g q) = 1 := le_antisymm ((hg q).mpr hq.le)
    (not_lt.mp fun h ↦ ((valuation_apply_lt_one_iff hg q).mp h).ne hq)
  have he : v (g q - q) = v (t - 1) := by
    have hd : g q - q = -((t ^ n - 1) * g q) := by
      rw [sub_mul, hgq, one_mul]
      ring
    rw [hd, Valuation.map_neg, map_mul, hgq1, mul_one]
    exact valuation_pow_sub_one
      (valuation_eq_one_of_mem_constants hC (natCast_mem C n) (Nat.cast_ne_zero.mpr hn))
      (fun i ↦ hC _ (natCast_mem C i)) ht
  obtain ⟨m, hm⟩ := harch (g x - x) (sub_ne_zero.mpr hne)
  have hle := valuation_displacement_le hCD hres hg hgC hxD hx0 hx1.le hunif m q hqD hq.le
  rw [max_eq_left hm.le, he, hb, map_mul, mul_comm] at hle
  exact not_lt.mpr hle
    (mul_lt_of_lt_one_left (zero_lt_iff.mpr ((map_ne_zero v).mpr ht1)) hx1)

/-- **A tame index bound kills the corresponding power of inertia.** `C` is a field of
constants representing all residues, and `x` is a uniformizer of `D`. If `v(x)^n` is the
value of an element of `D` fixed by `σ`, then `σ ^ n` fixes `D`. The field `D` need not be
stable under `σ`. This is the local step in §6 of *The p-adic section conjecture*. -/
theorem pow_apply_eq_of_valuation_pow_eq [CharZero M] {C D : Subfield M} (hCD : C ≤ D)
    (hC : ∀ c ∈ C, v c ≤ 1) (hres : ∀ z, v z ≤ 1 → ∃ c ∈ C, v (z - c) < 1)
    {σ : Gal(M / E)} (hσ : ∀ z, v (σ z) ≤ 1 ↔ v z ≤ 1) (hσC : ∀ c ∈ C, σ c = c)
    {x a : M} (hxD : x ∈ D) (hx0 : x ≠ 0) (hx1 : v x < 1)
    (hunif : ∀ u ∈ D, v u < 1 → v u ≤ v x)
    (harch : ∀ b : M, b ≠ 0 → ∃ m : ℕ, v x ^ m < v b)
    {n : ℕ} (hn : n ≠ 0) (haD : a ∈ D) (ha : σ a = a) (hxa : v x ^ n = v a) :
    ∀ z ∈ D, (σ ^ n) z = z := by
  have hvx : v x ≠ 0 := (map_ne_zero v).mpr hx0
  have hxn : x ^ n ≠ 0 := pow_ne_zero n hx0
  have hg := valuation_pow_apply_le_one_iff hσ n
  have hgC (c : M) (hc : c ∈ C) : (σ ^ n) c = c := pow_apply_eq_self (hσC c hc) n
  obtain ⟨t, ht, ht1⟩ := exists_tame_quotient hC hres hσ hσC hx0 hn ha hxa
  obtain ⟨q, hqD, hxq⟩ : ∃ q ∈ D, x ^ n * q = a :=
    ⟨a / x ^ n, div_mem haD (pow_mem hxD n), mul_div_cancel₀ _ hxn⟩
  have hq : v q = 1 := by
    have h := congrArg v hxq
    rw [map_mul, map_pow, ← hxa] at h
    exact mul_left_cancel₀ (pow_ne_zero n hvx) (h.trans (mul_one _).symm)
  have hgq : t ^ n * (σ ^ n) q = q := by
    apply mul_left_cancel₀ hxn
    calc
      x ^ n * (t ^ n * (σ ^ n) q) = (t * x) ^ n * (σ ^ n) q := by ring
      _ = (σ ^ n) (x ^ n * q) := by rw [map_mul, map_pow, ht]
      _ = x ^ n * q := by rw [hxq, pow_apply_eq_self ha n]
  have hgx : (σ ^ n) x = x :=
    apply_eq_of_uniformizer hCD hC hres hg hgC hxD hx0 hx1 hunif harch hn hqD hq hgq ht ht1
  have hint (z : M) (hz : z ∈ D) (hz1 : v z ≤ 1) : (σ ^ n) z = z := by
    by_contra hne
    obtain ⟨m, hm⟩ := harch _ (sub_ne_zero.mpr hne)
    have hle := valuation_displacement_le hCD hres hg hgC hxD hx0 hx1.le hunif m z hz hz1
    rw [hgx, sub_self, map_zero, max_eq_right zero_le] at hle
    exact not_lt.mpr hle hm
  intro z hz
  rcases le_total (v z) 1 with h | h
  · exact hint z hz h
  · have hi := hint z⁻¹ (inv_mem hz) (by
      rw [map_inv₀]
      exact (inv_le_one₀ (zero_lt_one.trans_le h)).mpr h)
    rw [map_inv₀] at hi
    exact inv_injective hi

/-- Powers of `x` are cofinal in the value group if they clear denominators of a subfield
over which everything is integral. -/
private theorem exists_valuation_pow_lt {L : Type*} [Field L] [Algebra L M]
    [Algebra.IsIntegral L M] (W : ValuationSubring M) {x : M} (hx : W.valuation x < 1)
    (h : ∀ c : L, ∃ m : ℕ, x ^ m * algebraMap L M c ∈ W) {b : M} (hb : b ≠ 0) :
    ∃ m : ℕ, W.valuation x ^ m < W.valuation b := by
  let S : Subring M :=
    { carrier := {z | ∃ m : ℕ, x ^ m * z ∈ W}
      zero_mem' := ⟨0, by rw [mul_zero]; exact W.zero_mem⟩
      one_mem' := ⟨0, by rw [pow_zero, one_mul]; exact W.one_mem⟩
      add_mem' := by
        rintro y z ⟨m, hm⟩ ⟨m', hm'⟩
        have hxm (j : ℕ) : x ^ j ∈ W := pow_mem ((W.valuation_le_one_iff x).mp hx.le) j
        refine ⟨m + m', ?_⟩
        rw [show x ^ (m + m') * (y + z) =
          x ^ m' * (x ^ m * y) + x ^ m * (x ^ m' * z) by ring]
        exact add_mem (mul_mem (hxm m') hm) (mul_mem (hxm m) hm')
      mul_mem' := by
        rintro y z ⟨m, hm⟩ ⟨m', hm'⟩
        refine ⟨m + m', ?_⟩
        rw [show x ^ (m + m') * (y * z) = (x ^ m * y) * (x ^ m' * z) by ring]
        exact mul_mem hm hm'
      neg_mem' := by
        rintro z ⟨m, hm⟩
        refine ⟨m, ?_⟩
        rw [mul_neg]
        exact neg_mem hm }
  have hWS : W.toSubring ≤ S := fun z hz ↦ ⟨0, by rw [pow_zero, one_mul]; exact hz⟩
  let V := W.ofLE S hWS
  let f := (algebraMap L M).codRestrict V.toSubring
    fun c ↦ show algebraMap L M c ∈ S from h c
  have hbV : b⁻¹ ∈ V := LocalSubring.mem_of_isMax_of_isIntegral V.isMax_toLocalSubring
    (IsIntegral.map_of_comp_eq f (RingHom.id M) (RingHom.ext fun _ ↦ rfl)
      (Algebra.IsIntegral.isIntegral (R := L) b⁻¹))
  obtain ⟨m, hm⟩ : ∃ m : ℕ, x ^ m * b⁻¹ ∈ W := hbV
  have hb' : 0 < W.valuation b := (Valuation.pos_iff _).mpr hb
  rw [← W.valuation_le_one_iff, ← div_eq_mul_inv, map_div₀, map_pow,
    div_le_one₀ hb'] at hm
  refine ⟨m + 1, ?_⟩
  rw [pow_succ']
  exact (mul_le_mul' le_rfl hm).trans_lt (mul_lt_of_lt_one_left hb' hx)

end TameValuation

section Horizontal

open UniformSpace _root_.ValuationSubring
open scoped Pointwise

variable {k F : Type} [Field k] [CharZero k] [Field F] [Algebra k F]

local notation "K₀" => IntermediateField.adjoin F (Kbar k F : Set (Ω F))

omit [CharZero k] in
/-- An automorphism trivial on the constants fixes the geometric function field. -/
theorem apply_eq_of_mem_geometricBase {σ : Gal(Ω F / F)} (hres : res k F σ = 1)
    {x : Ω F} (hx : x ∈ K₀) : σ x = x := by
  have hle : (K₀).toSubfield ≤ σ.toRingHom.eqLocusField (RingHom.id _) := by
    rw [IntermediateField.adjoin_toSubfield]
    refine Subfield.closure_le.mpr (Set.union_subset ?_ fun c hc ↦ ?_)
    · rintro _ ⟨y, rfl⟩
      exact σ.commutes y
    · change σ ((⟨c, hc⟩ : Kbar k F) : Ω F) = c
      rw [← res_apply_coe k F, hres]
      rfl
  exact hle hx

/-- The normalized order at a horizontal valuation on a finite extension of the
geometric function field. -/
theorem exists_order_of_finite (hF : IsCurveFunctionField k F) {P : Place k F}
    {W : ValuationSubring (Ω F)} (hW : LiesOver k F W P)
    (D : IntermediateField K₀ (Ω F)) [FiniteDimensional K₀ D] :
    ∃ o : D → ℤ,
      (∀ a b : D, a ≠ 0 → b ≠ 0 →
        (W.valuation (a : Ω F) ≤ W.valuation (b : Ω F) ↔ o b ≤ o a)) ∧
      (∀ a b : D, a ≠ 0 → b ≠ 0 → o (a * b) = o a + o b) ∧
      ∃ π : D, π ≠ 0 ∧ o π = 1 := by
  have : CharZero (Kbar k F) :=
    charZero_of_injective_algebraMap (algebraMap k (Kbar k F)).injective
  let B : IntermediateField (Kbar k F) (Ω F) :=
    (K₀).toSubfield.toIntermediateField
      fun c ↦ IntermediateField.subset_adjoin F _ c.property
  have hBK (y : Ω F) : y ∈ B ↔ y ∈ K₀ := Iff.rfl
  have hB : B.toSubfield = (algebraMap F (Ω F)).fieldRange ⊔ (Kbar k F).toSubfield := by
    have h : B.toSubfield = (K₀).toSubfield := Subfield.ext fun _ ↦ Iff.rfl
    rw [h, IntermediateField.adjoin_toSubfield]
    apply le_antisymm
    · refine Subfield.closure_le.mpr (Set.union_subset ?_ ?_)
      · rintro _ ⟨x, rfl⟩
        exact le_sup_left (a := (algebraMap F (Ω F)).fieldRange)
          (b := (Kbar k F).toSubfield) ⟨x, rfl⟩
      · exact fun _ hx ↦ le_sup_right (a := (algebraMap F (Ω F)).fieldRange)
          (b := (Kbar k F).toSubfield) hx
    · refine sup_le ?_ fun x hx ↦ Subfield.subset_closure (.inr hx)
      rintro _ ⟨x, rfl⟩
      exact Subfield.subset_closure (.inl ⟨x, rfl⟩)
  let : WeilCurves.FunctionField.IsFunctionField (Kbar k F) B :=
    (isCurve_geometric_compositum hF B hB).isFunctionField
  let r : B →+* K₀ :=
    (algebraMap B (Ω F)).codRestrict K₀ fun x ↦ (hBK x).mp x.property
  have hr : Function.Surjective r :=
    fun y ↦ ⟨⟨y, (hBK y).mpr y.property⟩, Subtype.ext rfl⟩
  let : Algebra B D := ((algebraMap K₀ D).comp r).toAlgebra
  let : Algebra (Kbar k F) D :=
    ((algebraMap B D).comp (algebraMap (Kbar k F) B)).toAlgebra
  have : IsScalarTower (Kbar k F) B D := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : FiniteDimensional B D := by
    have h : (algebraMap K₀ D).Finite := RingHom.finite_algebraMap.mpr inferInstance
    have h' : ((algebraMap K₀ D).comp r).Finite :=
      h.comp (RingHom.Finite.of_surjective r hr)
    exact RingHom.finite_algebraMap.mp h'
  let : WeilCurves.FunctionField.IsFunctionField (Kbar k F) D :=
    WeilCurves.FunctionField.IsFunctionField.of_finite (K := B)
  let Q : WeilCurves.FunctionField.Place (Kbar k F) D :=
    ⟨W.comap (algebraMap D (Ω F)), by
      obtain ⟨u, hu0, hu⟩ := P.exists_ord_one_ne_zero
      intro ht
      have hmem : algebraMap K₀ D (algebraMap F K₀ u⁻¹) ∈
          W.comap (algebraMap D (Ω F)) := by
        rw [ht]
        trivial
      have h : algebraMap F (Ω F) u⁻¹ ∈ W := hmem
      rcases (hW u⁻¹).mp h with h' | h'
      · exact inv_ne_zero hu0 h'
      · rw [P.ord_inv hu0, hu] at h'
        omega,
    fun c ↦ by
      change (c : Ω F) ∈ W
      exact coe_mem_of_liesOver hW c⟩
  refine ⟨fun a ↦ Q.ord a, fun a b ha hb ↦ ?_, fun a b ha hb ↦ Q.ord_mul ha hb, ?_⟩
  · have h := Q.mem_iff_ord_nonneg (f := a / b)
    rw [or_iff_right (div_ne_zero ha hb), Q.ord_div ha hb, sub_nonneg] at h
    have hb' : 0 < W.valuation (b : Ω F) :=
      (Valuation.pos_iff _).mpr fun h0 ↦ hb (Subtype.ext h0)
    have h' : W.valuation (a : Ω F) ≤ W.valuation (b : Ω F) ↔
        ((a / b : D) : Ω F) ∈ W := by
      rw [← W.valuation_le_one_iff, show ((a / b : D) : Ω F) = (a : Ω F) / b from rfl,
        map_div₀, div_le_one₀ hb']
    exact h'.trans h
  · obtain ⟨π, hπ⟩ := Q.exists_ord_eq_one
    refine ⟨π, ?_, hπ⟩
    rintro rfl
    rw [Q.ord_zero] at hπ
    exact zero_ne_one hπ

/-- **From a local index bound to an inertia power**, at one horizontal valuation.
The comparison elements may lie in any part of `D` fixed by `σ`: the geometric function
field, or an intermediate auxiliary cover. See §6 of *The p-adic section conjecture*. -/
theorem pow_apply_eq_of_fixed_values (hF : IsCurveFunctionField k F) {P : Place k F}
    {W : ValuationSubring (Ω F)} (hW : LiesOver k F W P)
    {D : IntermediateField K₀ (Ω F)} [FiniteDimensional K₀ D] {n : ℕ}
    {σ : Gal(Ω F / F)} (hres : res k F σ = 1) (hst : σ • W = W)
    (hram : ∀ x ∈ D, ∃ a ∈ D, σ a = a ∧ W.valuation x ^ n = W.valuation a) :
    ∀ x ∈ D, (σ ^ n) x = x := by
  rcases eq_or_ne n 0 with rfl | hn
  · intro x _
    simp
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  have : CharZero (Ω F) :=
    charZero_of_injective_algebraMap (algebraMap F (Ω F)).injective
  obtain ⟨o, hole, homul, π, hπ0, hπ⟩ := exists_order_of_finite hF hW D
  have ho1 : o 1 = 0 := by
    have h := homul 1 1 one_ne_zero one_ne_zero
    rw [mul_one] at h
    omega
  have hopow (m : ℕ) : o (π ^ m) = m := by
    induction m with
    | zero => simp [ho1]
    | succ m ih =>
      rw [pow_succ, homul _ _ (pow_ne_zero m hπ0) hπ0, ih, hπ]
      omega
  have hlt (a : D) (ha : a ≠ 0) : W.valuation (a : Ω F) < 1 ↔ 0 < o a := by
    have h := hole 1 a one_ne_zero ha
    rw [show ((1 : D) : Ω F) = 1 from rfl, map_one, ho1] at h
    rw [← not_le, h, not_le]
  have hπ1 : W.valuation (π : Ω F) < 1 := (hlt π hπ0).mpr (by omega)
  have hunif : ∀ u ∈ D.toSubfield, W.valuation u < 1 →
      W.valuation u ≤ W.valuation (π : Ω F) := by
    intro u hu hu1
    by_cases h0 : u = 0
    · rw [h0, map_zero]
      exact zero_le
    · have hu0 : (⟨u, hu⟩ : D) ≠ 0 := fun h ↦ h0 (congrArg Subtype.val h)
      have hpos := (hlt ⟨u, hu⟩ hu0).mp hu1
      exact (hole ⟨u, hu⟩ π hu0 hπ0).mpr (by omega)
  have harch : ∀ b : Ω F, b ≠ 0 →
      ∃ m : ℕ, W.valuation (π : Ω F) ^ m < W.valuation b := by
    intro b hb
    refine exists_valuation_pow_lt (L := F) W hπ1 (fun c ↦ ?_) hb
    by_cases hc : c = 0
    · exact ⟨0, by rw [hc, map_zero, mul_zero]; exact W.zero_mem⟩
    let d : D := algebraMap K₀ D (algebraMap F K₀ c)
    have hd : d ≠ 0 := (map_ne_zero _).mpr ((map_ne_zero _).mpr hc)
    obtain ⟨m, hm⟩ : ∃ m : ℕ, -(o d) ≤ (m : ℤ) := ⟨(-(o d)).toNat, by omega⟩
    have h := (hole (π ^ m * d) 1 (mul_ne_zero (pow_ne_zero m hπ0) hd) one_ne_zero).mpr (by
      rw [ho1, homul _ _ (pow_ne_zero m hπ0) hd, hopow]
      omega)
    rw [show ((1 : D) : Ω F) = 1 from rfl, map_one, W.valuation_le_one_iff] at h
    exact ⟨m, h⟩
  have hresid : ∀ z, W.valuation z ≤ 1 →
      ∃ c ∈ (Kbar k F).toSubfield, W.valuation (z - c) < 1 := by
    intro z hz
    have hzW : z ∈ W := (W.valuation_le_one_iff z).mp hz
    obtain ⟨c, hc, h⟩ := exists_residue_eq_of_liesOver_curve hF hW ⟨z, hzW⟩
    refine ⟨c, c.property, (W.valuation_lt_one_iff (⟨z, hzW⟩ - ⟨c, hc⟩)).mp ?_⟩
    rw [← IsLocalRing.residue_eq_zero_iff, map_sub, sub_eq_zero]
    exact h
  have hσ (z : Ω F) : W.valuation (σ z) ≤ 1 ↔ W.valuation z ≤ 1 := by
    rw [W.valuation_le_one_iff, W.valuation_le_one_iff]
    have h := smul_mem_pointwise_smul_iff (g := σ) (S := W) (x := z)
    rw [hst] at h
    exact h
  have hKD : (Kbar k F).toSubfield ≤ D.toSubfield := fun c hc ↦
    D.algebraMap_mem ⟨c, IntermediateField.subset_adjoin F _ hc⟩
  obtain ⟨a, haD, ha, hxa⟩ := hram π π.property
  exact pow_apply_eq_of_valuation_pow_eq (C := (Kbar k F).toSubfield) (D := D.toSubfield)
    hKD (fun c hc ↦ (W.valuation_le_one_iff c).mpr (coe_mem_of_liesOver hW ⟨c, hc⟩))
    hresid hσ
    (fun c hc ↦ apply_eq_of_mem_geometricBase hres (IntermediateField.subset_adjoin F _ hc))
    π.property (fun h ↦ hπ0 (Subtype.ext h)) hπ1 hunif harch hn haD ha hxa

/-- **Horizontal indices dividing `n` give inertia of exponent dividing `n`.** The index
condition says that `n` kills the quotient of value groups at each horizontal valuation.
See §6 (`sec:realization`) of *The p-adic section conjecture*. -/
theorem inertia_pow_fixes_of_index (hF : IsCurveFunctionField k F)
    {D : IntermediateField K₀ (Ω F)} [FiniteDimensional K₀ D] {n : ℕ}
    (hram : ∀ (P : Place k F) (W : ValuationSubring (Ω F)), LiesOver k F W P →
      ∀ x ∈ D, ∃ a : K₀, W.valuation x ^ n = W.valuation (a : Ω F)) :
    ∀ σ ∈ inertiaSet k F, ∀ x ∈ D, (σ ^ n) x = x := by
  rintro _ ⟨W, P, hW, τ, hτ, rfl⟩
  have hres := res_eq_one_of_mem_inertiaSubgroup hW τ hτ
  refine pow_apply_eq_of_fixed_values hF hW hres
    (MulAction.mem_stabilizer_iff.mp τ.property) fun x hx ↦ ?_
  obtain ⟨a, ha⟩ := hram P W hW x hx
  exact ⟨a, D.algebraMap_mem a, apply_eq_of_mem_geometricBase hres a.property, ha⟩

/-- Relative version: inertia exponent `n` on `A` and relative horizontal indices dividing
`m` on `D / A` give exponent `n * m` on `D`. For `m = 1`, `D` is unramified over `A`. -/
theorem inertia_pow_mul_fixes_of_relative_index (hF : IsCurveFunctionField k F)
    {A D : IntermediateField K₀ (Ω F)} [FiniteDimensional K₀ D] (hAD : A ≤ D) {n m : ℕ}
    (hA : ∀ σ ∈ inertiaSet k F, ∀ x ∈ A, (σ ^ n) x = x)
    (hram : ∀ (P : Place k F) (W : ValuationSubring (Ω F)), LiesOver k F W P →
      ∀ x ∈ D, ∃ y ∈ A, W.valuation x ^ m = W.valuation y) :
    ∀ σ ∈ inertiaSet k F, ∀ x ∈ D, (σ ^ (n * m)) x = x := by
  rintro _ ⟨W, P, hW, τ, hτ, rfl⟩ x hx
  rw [pow_mul]
  refine pow_apply_eq_of_fixed_values hF hW
    (by rw [map_pow, res_eq_one_of_mem_inertiaSubgroup hW τ hτ, one_pow])
    (MulAction.mem_stabilizer_iff.mp (pow_mem τ.property n)) (fun z hz ↦ ?_) x hx
  obtain ⟨y, hy, hzy⟩ := hram P W hW z hz
  exact ⟨y, hAD hy, hA _ ⟨W, P, hW, τ, hτ, rfl⟩ y hy, hzy⟩

/-- An unramified upper cover does not change the inertia exponent, as used for the
patched cover in §6 (`sec:realization`) of *The p-adic section conjecture*. -/
theorem inertia_pow_fixes_of_unramified (hF : IsCurveFunctionField k F)
    {A D : IntermediateField K₀ (Ω F)} [FiniteDimensional K₀ D] (hAD : A ≤ D) {n : ℕ}
    (hA : ∀ σ ∈ inertiaSet k F, ∀ x ∈ A, (σ ^ n) x = x)
    (hunr : ∀ (P : Place k F) (W : ValuationSubring (Ω F)), LiesOver k F W P →
      ∀ x ∈ D, ∃ y ∈ A, W.valuation x = W.valuation y) :
    ∀ σ ∈ inertiaSet k F, ∀ x ∈ D, (σ ^ n) x = x := by
  have h := inertia_pow_mul_fixes_of_relative_index hF hAD (m := 1) hA
    fun P W hW x hx ↦ by simpa only [pow_one] using hunr P W hW x hx
  simpa only [mul_one] using h

end Horizontal

end SectionConjecture.Phase2

namespace SectionConjecture.Phase2

variable {k F : Type} [Field k] [Field F] [Algebra k F]

local notation "K₀" => IntermediateField.adjoin F (Kbar k F : Set (Ω F))

/-- The horizontal inertia power condition is preserved by finite composita, as in
`lem:horizontal-closure` in §3 of *The p-adic section conjecture*. The empty compositum
is the geometric base, which all horizontal inertia elements fix. -/
theorem finite_compositum_fixed_by_inertia_powers {ι : Type*} [Finite ι]
    (B : ι → IntermediateField K₀ (Ω F)) (n : ℕ)
    (hfin : ∀ i, FiniteDimensional K₀ (B i))
    (hB : ∀ i, ∀ σ ∈ inertiaSet k F, ∀ x ∈ B i, (σ ^ n) x = x) :
    FiniteDimensional K₀ (⨆ i, B i : IntermediateField K₀ (Ω F)) ∧
      ∀ σ ∈ inertiaSet k F, ∀ x ∈ (⨆ i, B i), (σ ^ n) x = x := by
  let : ∀ i, FiniteDimensional K₀ (B i) := hfin
  refine ⟨inferInstance, ?_⟩
  intro σ hσ x hx
  have hσK : σ ∈ inertiaKernel k F :=
    Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure hσ)
  have hr : res k F (σ ^ n) = 1 := by
    rw [map_pow, MonoidHom.mem_ker.mp (inertiaKernel_le_ker_res hσK), one_pow]
  let D : IntermediateField K₀ (Ω F) :=
    ((σ ^ n).toRingHom.eqLocusField (RingHom.id _)).toIntermediateField
      fun a ↦ apply_eq_of_mem_geometricBase hr a.property
  have hle : (⨆ i, B i) ≤ D := iSup_le fun i y hy ↦ hB i σ hσ y hy
  exact hle hx

end SectionConjecture.Phase2
