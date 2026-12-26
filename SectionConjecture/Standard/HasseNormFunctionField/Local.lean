import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.RingTheory.Valuation.RamificationGroup
import SectionConjecture.Standard.HasseNormFunctionField.FactorSet

/-!
# Local splitting of a factor set

Tate, *Global class field theory*, §9.6. At a place use the image of
the decomposition group in the finite Galois group. A local cochain
only uses the restriction of an automorphism to the finite extension.
Its values may initially lie anywhere in the algebraic closure.
-/

set_option autoImplicit false

namespace SectionConjecture.Standard.HasseNorm

open IntermediateField

variable {K Λ : Type} [Field K] [Field Λ] [Algebra K Λ]
    {L : IntermediateField K Λ} [FiniteDimensional K L] [IsGalois K L]

/-- The restriction of the factor set to D is the coboundary of b.
Values outside the restriction image can be filled with one. -/
def FactorSet.SplitBy (f : FactorSet K L) (D : Subgroup Gal(Λ/K)) (b : Gal(L/K) → Λ) :
    Prop :=
  (∀ g, b g ≠ 0) ∧ ∀ g ∈ D, ∀ h ∈ D,
    b (g.restrictNormal L) * g (b (h.restrictNormal L)) =
      (f.val (g.restrictNormal L) (h.restrictNormal L) : Λ) * b ((g * h).restrictNormal L)

/-- Local cyclic norm calculation (Tate, *Global class field theory*, §9.6).
For the subgroup of order d in the cyclic group of order n, the generator
is the (n/d)-th power of the chosen generator. The restricted carry cocycle
is the carry cocycle for that subgroup. Use the successive partial products
of the conjugates of z to split it over the fixed field.
This needs further decomposition. -/
theorem Numbering.splitBy_of_norm (u : Numbering Gal(L/K)) {a : K} (ha : a ≠ 0)
    (D : Subgroup Gal(Λ/K)) (z : IntermediateField.adjoin (fixedField D) (L : Set Λ))
    (hz : Algebra.norm (fixedField D) z = algebraMap K (fixedField D) a) :
    ∃ b, (u.factor ha).SplitBy D b := by
  sorry

/-- Exponential characteristic `q` and `(n : F) ≠ 0` force `n` coprime to `q`. -/
private lemma coprime_of_natCast_ne_zero {F : Type} [Field F] (q : ℕ) [hq : ExpChar F q]
    {n : ℕ} (hn : (n : F) ≠ 0) : Nat.Coprime n q := by
  cases hq with
  | zero => exact Nat.coprime_one_right n
  | prime hp =>
    exact Nat.coprime_comm.mp
      (hp.coprime_iff_not_dvd.mpr ((CharP.cast_eq_zero_iff F q n).not.mp hn))

/-- In an algebraic extension, one power `q ^ e` of the exponential characteristic
makes every member of a finite family separable. -/
private lemma exists_pow_isSeparable {F E ι : Type} [Field F] [Field E] [Algebra F E]
    [Algebra.IsAlgebraic F E] [Fintype ι] (a : ι → E) :
    ∃ e : ℕ, ∀ i, IsSeparable F (a i ^ ringExpChar F ^ e) := by
  have : ExpChar (separableClosure F E) (ringExpChar F) :=
    expChar_of_injective_algebraMap (algebraMap F _).injective _
  have key : ∀ i, ∃ m : ℕ, a i ^ ringExpChar F ^ m ∈ separableClosure F E := fun i => by
    obtain ⟨m, y, hy⟩ := IsPurelyInseparable.pow_mem (separableClosure F E) (ringExpChar F) (a i)
    exact ⟨m, hy ▸ y.2⟩
  choose m hm using key
  refine ⟨∑ i, m i, fun i => ?_⟩
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le
    (Finset.single_le_sum (fun j _ => Nat.zero_le (m j)) (Finset.mem_univ i))
  rw [hk, pow_add, pow_mul]
  exact mem_separableClosure_iff.mp (pow_mem (hm i) _)

/-- The product of a row of a factor set splits its `[L : K]`-th power. -/
private lemma FactorSet.row_prod (f : FactorSet K L) (g h : Gal(L/K)) :
    f.val g h ^ Module.finrank K L * ∏ i, f.val (g * h) i =
      g (∏ i, f.val h i) * ∏ i, f.val g i := by
  calc f.val g h ^ Module.finrank K L * ∏ i, f.val (g * h) i
      = ∏ i, f.val g h * f.val (g * h) i := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
          ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]
    _ = ∏ i, g (f.val h i) * f.val g (h * i) := Finset.prod_congr rfl fun i _ => f.law g h i
    _ = g (∏ i, f.val h i) * ∏ i, f.val g i := by
        rw [Finset.prod_mul_distrib, map_prod]
        congr 1
        exact Equiv.prod_comp (Equiv.mulLeft h) (f.val g)

/-- Two splittings, of `F ^ n` and of `F`, combine by a Bézout relation `n x + Q y = 1`. -/
private lemma bezout_combine {E : Type} [Field E] {F B₁ B₂ B₃ b₁ b₂ b₃ : E} {n Q : ℕ}
    {x y : ℤ} (hF : F ≠ 0) (hxy : (n : ℤ) * x + Q * y = 1)
    (h₁ : B₂ * B₁ = F ^ n * B₃) (h₂ : b₁ * b₂ = F * b₃) :
    B₁ ^ x * (b₁ ^ Q) ^ y * (B₂ ^ x * (b₂ ^ Q) ^ y) = F * (B₃ ^ x * (b₃ ^ Q) ^ y) := by
  calc B₁ ^ x * (b₁ ^ Q) ^ y * (B₂ ^ x * (b₂ ^ Q) ^ y)
      = (B₂ * B₁) ^ x * ((b₁ * b₂) ^ Q) ^ y := by
        simp only [mul_zpow, mul_pow]; ring
    _ = F ^ ((n : ℤ) * x + Q * y) * (B₃ ^ x * (b₃ ^ Q) ^ y) := by
        rw [h₁, h₂, zpow_add₀ hF, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
        simp only [mul_zpow, mul_pow]; ring
    _ = F * (B₃ ^ x * (b₃ ^ Q) ^ y) := by rw [hxy, zpow_one]

variable [IsAlgClosure K Λ]

/-- Remove the purely inseparable part of a local splitting (Tate,
*Global class field theory*, §9.6, applied to the prime-to-characteristic
part). A common characteristic power of the finitely many values of b
is separable. The group order also kills the class, via the product of
each row of f. Combine these two powers by Bézout. -/
theorem FactorSet.separable_splitBy (f : FactorSet K L) (D : Subgroup Gal(Λ/K))
    (hL : (Module.finrank K L : K) ≠ 0) {b : Gal(L/K) → Λ} (hb : f.SplitBy D b) :
    ∃ c, f.SplitBy D c ∧ ∀ g, IsSeparable K (c g) := by
  obtain ⟨hb0, hbD⟩ := hb
  obtain ⟨e, he⟩ := exists_pow_isSeparable (F := K) b
  have hcop : Nat.Coprime (Module.finrank K L) (ringExpChar K ^ e) :=
    (coprime_of_natCast_ne_zero (ringExpChar K) hL).pow_right e
  set n := Module.finrank K L
  set Q := ringExpChar K ^ e
  have hxy : (n : ℤ) * n.gcdA Q + Q * n.gcdB Q = 1 := by
    rw [← Nat.gcd_eq_gcd_ab, hcop.gcd_eq_one, Nat.cast_one]
  refine ⟨fun k => ((∏ i, f.val k i : L) : Λ) ^ n.gcdA Q * (b k ^ Q) ^ n.gcdB Q,
    ⟨fun k => ?_, fun g hg h hh => ?_⟩, fun k => ?_⟩
  · refine mul_ne_zero (zpow_ne_zero _ ?_) (zpow_ne_zero _ (pow_ne_zero _ (hb0 k)))
    exact_mod_cast Finset.prod_ne_zero_iff.mpr fun i _ => f.ne k i
  · have hgh : (g * h).restrictNormal L = g.restrictNormal L * h.restrictNormal L :=
      map_mul (AlgEquiv.restrictNormalHom L) g h
    have hF : ((f.val (g.restrictNormal L) (h.restrictNormal L) : L) : Λ) ≠ 0 := by
      exact_mod_cast f.ne _ _
    have h₁ : g ((∏ i, f.val (h.restrictNormal L) i : L) : Λ) *
        ((∏ i, f.val (g.restrictNormal L) i : L) : Λ) =
        ((f.val (g.restrictNormal L) (h.restrictNormal L) : L) : Λ) ^ n *
          ((∏ i, f.val ((g * h).restrictNormal L) i : L) : Λ) := by
      rw [← AlgEquiv.restrictNormal_apply L g, hgh]
      exact_mod_cast (f.row_prod _ _).symm
    simp only [map_mul, map_zpow₀, map_pow]
    exact bezout_combine hF hxy h₁ (hbD g hg h hh)
  · exact mem_separableClosure_iff.mp (mul_mem
      (zpow_mem (le_separableClosure K Λ L (∏ i, f.val k i).2) _)
      (zpow_mem (mem_separableClosure_iff.mpr (he k)) _))

end SectionConjecture.Standard.HasseNorm
