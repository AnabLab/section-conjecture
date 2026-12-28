import SectionConjecture.Phase2.NodeAnnulusBounds
import SectionConjecture.Phase2.NodeAnnulusMonomial

/-!
# Detecting slope one by prime-power torsion

In §5, `prop:arbitrary-roots`, of *The p-adic section conjecture*, it suffices to
detect a nonzero slope modulo each prime. The divisor correction preserves that
test, and two applications of Bézout's identity give slope one for arbitrary
positive torsion order.
-/

set_option autoImplicit false

namespace SectionConjecture.Phase2

namespace NodeAnnulus

variable {K L : Type} [Field K] [Field L] [Algebra K L]

/-- A slope-one witness has horizontal values that are `m`-th powers, unit value on the
selected horizontal points, and the value of a constant times `t` along the specified annulus
(*The p-adic section conjecture*, §5, `prop:arbitrary-roots`). -/
def HasSlopeOne (Z : IntermediateField K L) (t : L) (H B A : Set (ValuationSubring L))
    (m : ℕ) : Prop :=
  ∃ g ∈ Z, ∃ c : K, c ≠ 0 ∧
    (∀ V ∈ H, ∃ b ∈ Z, V.valuation g = V.valuation b ^ m) ∧
    (∀ V ∈ B, V.valuation g = 1) ∧
    ∀ V ∈ A, V.valuation g = V.valuation (algebraMap K L c) * V.valuation t

private theorem pow_zpow_mul_nat {G : Type} [CommGroupWithZero G] (a : G) (r s : ℕ) (u : ℤ) :
    (a ^ r) ^ ((s : ℤ) * u) = (a ^ u) ^ (r * s) := by
  rw [← zpow_natCast a r, ← zpow_natCast (a ^ u) (r * s), ← zpow_mul, ← zpow_mul,
    Int.natCast_mul]
  congr 1
  ring

private theorem HasSlopeOne.coprime_mul {Z : IntermediateField K L} {t : L}
    {H B A : Set (ValuationSubring L)} (ht0 : t ≠ 0) {m n : ℕ} (hmn : m.Coprime n)
    (hm : HasSlopeOne Z t H B A m) (hn : HasSlopeOne Z t H B A n) :
    HasSlopeOne Z t H B A (m * n) := by
  obtain ⟨g₁, hg₁, c₁, hc₁, h₁H, h₁B, h₁A⟩ := hm
  obtain ⟨g₂, hg₂, c₂, hc₂, h₂H, h₂B, h₂A⟩ := hn
  let u := Nat.gcdB m n
  let v := Nat.gcdA m n
  let i : ℤ := n * u
  let j : ℤ := m * v
  have hij : i + j = 1 := by
    change (n : ℤ) * Nat.gcdB m n + (m : ℤ) * Nat.gcdA m n = 1
    rw [add_comm, ← Nat.gcd_eq_gcd_ab, hmn.gcd_eq_one, Nat.cast_one]
  refine ⟨g₁ ^ i * g₂ ^ j, mul_mem (zpow_mem hg₁ _) (zpow_mem hg₂ _), c₁ ^ i * c₂ ^ j,
    mul_ne_zero (zpow_ne_zero _ hc₁) (zpow_ne_zero _ hc₂), ?_, ?_, ?_⟩
  · intro V hV
    obtain ⟨b₁, hb₁, hv₁⟩ := h₁H V hV
    obtain ⟨b₂, hb₂, hv₂⟩ := h₂H V hV
    refine ⟨b₁ ^ u * b₂ ^ v, mul_mem (zpow_mem hb₁ _) (zpow_mem hb₂ _), ?_⟩
    simp only [map_mul, map_zpow₀, hv₁, hv₂, mul_pow, i, j]
    rw [pow_zpow_mul_nat, pow_zpow_mul_nat, Nat.mul_comm n m]
  · intro V hV
    simp only [map_mul, map_zpow₀, h₁B V hV, h₂B V hV, one_zpow, mul_one]
  · intro V hV
    simp only [map_mul, map_zpow₀, h₁A V hV, h₂A V hV, mul_zpow]
    rw [mul_mul_mul_comm, ← zpow_add₀ (V.valuation.ne_zero_iff.mpr ht0), hij, zpow_one]

/-- Combine prime-power witnesses by Bézout's identity, preserving the unit values and
slope one (*The p-adic section conjecture*, §5, `prop:arbitrary-roots`). -/
theorem hasSlopeOne_of_prime_powers {Z : IntermediateField K L} {t : L}
    {H B A : Set (ValuationSubring L)} (ht : t ∈ Z) (ht0 : t ≠ 0)
    (htB : ∀ V ∈ B, V.valuation t = 1)
    (h : ∀ q r : ℕ, q.Prime → 0 < r → HasSlopeOne Z t H B A (q ^ r))
    {m : ℕ} (hm : 0 < m) : HasSlopeOne Z t H B A m := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | prime_pow p r hp hr => exact h p r hp hr
  | zero => omega
  | one =>
    exact ⟨t, ht, 1, one_ne_zero, fun _ _ => ⟨t, ht, (pow_one _).symm⟩,
      htB, fun V _ => by simp⟩
  | coprime a b ha hb hab iha ihb =>
    exact HasSlopeOne.coprime_mul ht0 hab (iha (by omega)) (ihb (by omega))

variable [IsAlgClosed K] {Z : IntermediateField K L} {t g : L} {q r : ℕ}
    {U : ValuationSubring L} {c : K} {n : ℤ}

/-- In the slope calculation of §5, `prop:arbitrary-roots` of *The p-adic section
conjecture* (6 October 2026), a monomial whose value has no `q`-th root among the
values of the intermediate field has exponent coprime to every power of `q`.
The parameter's value also has infinite order modulo the constant values. -/
theorem slope_of_nonpower (hq : q.Prime) (ht : t ∈ Z)
    (hnp : ∀ b ∈ Z, U.valuation g ≠ U.valuation b ^ q)
    (hv : U.valuation g = U.valuation (algebraMap K L c) * U.valuation t ^ n) :
    (∀ (j : ℤ), j ≠ 0 → ∀ d : K, U.valuation t ^ j ≠ U.valuation (algebraMap K L d)) ∧
      ∃ x y : ℤ, n * x + (q ^ r : ℤ) * y = 1 := by
  have hnotconst (d : K) (hd : U.valuation t = U.valuation (algebraMap K L d)) : False := by
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (c * d ^ n) hq.pos
    apply hnp (algebraMap K L a) (Z.algebraMap_mem a)
    rw [← map_pow, ← map_pow, ha, map_mul, map_mul, map_zpow₀, map_zpow₀, ← hd]
    exact hv
  constructor
  · intro j hj d hd
    have hj' : j.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hj
    obtain ⟨e, he⟩ := IsAlgClosed.exists_pow_nat_eq (d ^ j.sign) (Nat.pos_of_ne_zero hj')
    apply hnotconst e (pow_left_injective hj' ?_)
    change U.valuation t ^ j.natAbs = U.valuation (algebraMap K L e) ^ j.natAbs
    rw [← zpow_natCast (U.valuation t), ← Int.mul_sign_self j, zpow_mul, hd, ← map_zpow₀,
      ← map_zpow₀, ← he, map_pow, map_pow]
  · have hnd : ¬ (q : ℤ) ∣ n := by
      rintro ⟨s, rfl⟩
      obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq c hq.pos
      apply hnp (algebraMap K L a * t ^ s) (mul_mem (Z.algebraMap_mem a) (zpow_mem ht s))
      rw [hv, ← ha, map_pow, map_pow, mul_comm (q : ℤ) s, zpow_mul, zpow_natCast,
        map_mul, map_zpow₀, mul_pow]
    have hcop : IsCoprime n ((q : ℤ) ^ r) := Int.isCoprime_iff_gcd_eq_one.mpr (by
      rw [Int.gcd_def, Int.natAbs_pow, Int.natAbs_natCast]
      have h := hq.coprime_iff_not_dvd.mpr fun h => hnd (Int.natCast_dvd.mpr h)
      exact (h.symm.pow_right r).gcd_eq_one)
    obtain ⟨x, y, hxy⟩ := hcop
    exact ⟨x, y, by simpa only [mul_comm] using hxy⟩

omit [IsAlgClosed K] in
/-- Multiplying an annular function by the inverse of a `q ^ r`-th power
preserves the obstruction to being a `q`-th power in the value group. This
permits divisor corrections in §5, `prop:arbitrary-roots`, of *The p-adic
section conjecture* (6 October 2026). -/
theorem nonpower_div_pow (hr : 0 < r)
    (hnp : ∀ b ∈ Z, U.valuation g ≠ U.valuation b ^ q) {a : L} (ha : a ∈ Z) (ha0 : a ≠ 0) :
    ∀ b ∈ Z, U.valuation (g / a ^ (q ^ r)) ≠ U.valuation b ^ q := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  intro b hb he
  rw [map_div₀, map_pow] at he
  apply hnp (b * a ^ (q ^ s)) (mul_mem hb (pow_mem ha _))
  rw [map_mul, map_pow, mul_pow, ← pow_mul, ← pow_succ]
  exact (div_eq_iff (pow_ne_zero _ (U.valuation.ne_zero_iff.mpr ha0))).mp he

end NodeAnnulus

open NodeAnnulus
open scoped IntermediateField

/-- Detecting a nontrivial value modulo `q` for one horizontal `q ^ r`-torsion
class suffices for the slope-one calculation for `q ^ r`. Clear all horizontal
zeros and poles on the branch, then read the slope of the resulting unit at
the detecting point. This is the normalization in §5, `prop:arbitrary-roots`,
of *The p-adic section conjecture* (6 October 2026). -/
theorem hasSlopeOne_of_detected_value {k F : Type} [Field k] [Field F] [Algebra k F]
    [CharZero k] (hF : IsCurveFunctionField k F) {W : ValuationSubring (Ω F)}
    {t z : Ω F} {α η : Kbar k F} {ℓ : ℕ} (ht : t ∉ Kbar k F)
    (D : IsCyclicCover W t z α η ℓ) {q r : ℕ} (hq : q.Prime) (hr : 0 < r)
    {g : Ω F} (hg : g ∈ (Kbar k F)⟮t⟯⟮z⟯)
    (hdiv : ∀ (P : Place k F) (V : ValuationSubring (Ω F)), LiesOver k F V P →
      ∃ b ∈ (Kbar k F)⟮t⟯⟮z⟯, V.valuation g = V.valuation b ^ (q ^ r))
    {U : ValuationSubring (Ω F)} (hU : U ∈ annulus W t z α η)
    (hnp : ∀ b ∈ (Kbar k F)⟮t⟯⟮z⟯, U.valuation g ≠ U.valuation b ^ q) :
    HasSlopeOne ((Kbar k F)⟮t⟯⟮z⟯.restrictScalars (Kbar k F)) t
      {V | ∃ P : Place k F, LiesOver k F V P}
      {V | ∃ β ζ, OnBranch W t z α η β ζ V} (annulus W t z α η) (q ^ r) := by
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  have : IsAlgClosed (Kbar k F) := IsAlgClosure.isAlgClosed k
  have : Algebra.IsAlgebraic (Kbar k F)⟮t⟯ (Ω F) := isAlgebraic_adjoin_of_notMem_Kbar hF ht
  let Z := (Kbar k F)⟮t⟯⟮z⟯.restrictScalars (Kbar k F)
  have htZ : t ∈ Z := IntermediateField.algebraMap_mem (Kbar k F)⟮t⟯⟮z⟯
    (⟨t, IntermediateField.mem_adjoin_simple_self _ _⟩ : (Kbar k F)⟮t⟯)
  have ht0 := D.transcendental.ne_zero
  have hg0 : g ≠ 0 := by
    rintro rfl
    exact hnp 0 (zero_mem _) (by rw [map_zero, zero_pow hq.ne_zero])
  obtain ⟨a, ha, ha0, hva⟩ := exists_branch_correction (m := q ^ r) D hg hg0 (by
    intro V hV hc
    obtain ⟨P, hP⟩ := exists_place_of_ne_top hF hV.ne_top hc
    exact hdiv P V hP)
  let G := g / a ^ (q ^ r)
  have hG : G ∈ Z := div_mem hg (pow_mem ha _)
  have hG0 : G ≠ 0 := div_ne_zero hg0 (pow_ne_zero _ ha0)
  have hreg (β ζ V) (hV : OnBranch W t z α η β ζ V) : V.valuation G = 1 := by
    dsimp only [G]
    rw [map_div₀, map_pow, hva β ζ V hV,
      div_self (pow_ne_zero _ (V.valuation.ne_zero_iff.mpr ha0))]
  have hb := bdd_of_branch_regular hF D hreg
  have hi := bdd_of_branch_regular hF D (G := G⁻¹) fun β ζ V hV ↦ by
    rw [map_inv₀, hreg β ζ V hV, inv_one]
  obtain ⟨b, b', hb', hb₁, hu, -⟩ := exists_common_interval D hU hU
  obtain ⟨c, n, hc, hv⟩ := exists_closed_monomial D hG hG0 hb hi hb' hb₁ hu
  have hnu : ∀ b ∈ Z, U.valuation G ≠ U.valuation b ^ q :=
    nonpower_div_pow (Z := Z) hr hnp ha ha0
  obtain ⟨hirr, x, y, hxy⟩ := slope_of_nonpower (r := r) hq htZ hnu (hv U hu)
  have hval := value_on_annulus_of_value_at D hG hG0 hb hi hU hirr (hv U hu)
  refine ⟨G ^ x * (t ^ y) ^ (q ^ r), mul_mem (zpow_mem hG x) (pow_mem (zpow_mem htZ y) _),
    c ^ x, zpow_ne_zero _ hc, ?_, ?_, ?_⟩
  · rintro V ⟨P, hP⟩
    obtain ⟨e, he, hev⟩ := hdiv P V hP
    refine ⟨(e / a) ^ x * t ^ y, mul_mem (zpow_mem (div_mem he ha) _) (zpow_mem htZ _), ?_⟩
    dsimp only [G]
    simp only [map_mul, map_zpow₀, map_div₀, hev, map_pow, mul_pow]
    rw [← div_pow, ← zpow_natCast, ← zpow_mul, mul_comm (↑(q ^ r : ℕ) : ℤ),
      zpow_mul, zpow_natCast]
  · rintro V ⟨β, ζ, hV⟩
    rw [map_mul, map_zpow₀, hreg β ζ V hV, one_zpow, map_pow, map_zpow₀, hV.t_unit,
      one_zpow, one_pow, one_mul]
  · intro V hV
    have htv := V.valuation.ne_zero_iff.mpr ht0
    rw [map_mul, map_zpow₀, hval V hV, mul_zpow, ← zpow_mul, map_pow, map_zpow₀,
      ← zpow_natCast (V.valuation t ^ y), ← zpow_mul, mul_assoc,
      ← zpow_add₀ htv, Nat.cast_pow, mul_comm y, hxy, zpow_one, map_zpow₀, map_zpow₀]

end SectionConjecture.Phase2
