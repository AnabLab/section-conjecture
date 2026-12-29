import Mathlib.FieldTheory.KummerExtension
import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# A Kummer function and its residue

In the cyclic cover of `splitlocal.tex`, lines 98–104, one can test the nonvanishing of the
special Kummer class using any generating root. A single witness on the degree-`p` layer
suffices. This is the change of generators in `metrodisks.tex`, lines 28–38 and 62–73.
-/

open Polynomial IsLocalRing

namespace SectionConjecture.SplitPieces

variable {F E : Type*} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E] [IsGalois F E]
  {m p : ℕ} [NeZero p]

/-- A generator of the cyclic Galois group suffices to test descent to the base. -/
private theorem descends_of_generator {n : ℕ} [NeZero n]
    (e : Gal(E/F) ≃* Multiplicative (ZMod n)) (z : E)
    (hz : e.symm (Multiplicative.ofAdd 1) z = z) :
    z ∈ Set.range (algebraMap F E) := by
  apply (IsGalois.mem_range_algebraMap_iff_fixed z).mpr
  intro τ
  have h : ∀ i : ℕ, e.symm (Multiplicative.ofAdd (i : ZMod n)) z = z := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.cast_succ, ofAdd_add, map_mul, AlgEquiv.mul_apply, hz, ih]
  simpa only [ZMod.natCast_zmod_val, ofAdd_toAdd, e.symm_apply_apply]
    using h (e τ).toAdd.val

/-- Let `E = F(x)` with `x^(mp) = f` and degree `mp`. If a nonzero `a` has a `p`-th root in
`E`, then its class modulo `p`-th powers in `F` is a power of the class of `f`. -/
theorem exists_pow_mul_pow_of_root (hm : 0 < m) (hdeg : Module.finrank F E = m * p)
    {ζ : F} (hζ : IsPrimitiveRoot ζ (m * p)) {a f : F} (ha : a ≠ 0) (hf : f ≠ 0)
    (pb : PowerBasis F E) (hx : pb.gen ^ (m * p) = algebraMap F E f)
    {y : E} (hy : y ^ p = algebraMap F E a) :
    ∃ (i : ℕ) (c : F), a = f ^ i * c ^ p := by
  have hn := Nat.mul_pos hm (NeZero.pos p)
  have : NeZero (m * p) := ⟨hn.ne'⟩
  have htop := IntermediateField.adjoin_eq_top_of_algebra F _ pb.adjoin_gen_eq_top
  have hirr : Irreducible (X ^ (m * p) - C f) := by
    rw [← hdeg]
    exact irreducible_X_pow_sub_C_of_root_adjoin_eq_top (hdeg.symm ▸ hx) htop
  have : IsSplittingField F E (X ^ (m * p) - C f) := by
    rw [← hdeg]
    apply isSplittingField_X_pow_sub_C_of_root_adjoin_eq_top _ _ htop
    · rw [hdeg]
      exact ⟨ζ, (mem_primitiveRoots hn).mpr hζ⟩
    · rwa [hdeg]
  let e := autEquivZmod hirr E hζ
  let σ := e.symm (Multiplicative.ofAdd 1)
  let ξ := algebraMap F E ζ
  have hσ : σ pb.gen = ξ * pb.gen := by
    simpa only [Nat.cast_one, pow_one, Algebra.smul_def] using
      autEquivZmod_symm_apply_natCast hirr E hx hζ 1
  have hξ : IsPrimitiveRoot ξ (m * p) := hζ.map_of_injective (algebraMap F E).injective
  have hξp : IsPrimitiveRoot (ξ ^ m) p := by
    simpa only [Nat.mul_div_cancel_left _ hm] using
      hξ.pow_of_dvd hm.ne' (dvd_mul_right m p)
  -- The character of y is a power of the character of x^m.
  have hratio : (σ y / y) ^ p = 1 := by
    rw [div_pow, ← map_pow, hy, σ.commutes, div_self ((_root_.map_ne_zero (algebraMap F E)).mpr ha)]
  obtain ⟨i, -, hi⟩ := hξp.eq_pow_of_pow_eq_one hratio
  have hy0 : y ≠ 0 := fun h ↦
    ((_root_.map_ne_zero (algebraMap F E)).mpr ha) (by rw [← hy, h, zero_pow (NeZero.ne p)])
  have hx0 : pb.gen ≠ 0 := fun h ↦
    ((_root_.map_ne_zero (algebraMap F E)).mpr hf) (by rw [← hx, h, zero_pow hn.ne'])
  have hfix : σ (y / (pb.gen ^ m) ^ i) = y / (pb.gen ^ m) ^ i := by
    rw [map_div₀, map_pow, map_pow, hσ, mul_pow, mul_pow, ← (eq_div_iff hy0).mp hi,
      mul_div_mul_left _ _ (pow_ne_zero _ (pow_ne_zero _ (hξ.ne_zero hn.ne')))]
  obtain ⟨c, hc⟩ := descends_of_generator e _ hfix
  have heq := (eq_div_iff (pow_ne_zero _ (pow_ne_zero _ hx0))).mp hc
  refine ⟨i, c, (algebraMap F E).injective ?_⟩
  rw [map_mul, map_pow, map_pow, ← hy, ← heq, mul_pow, pow_right_comm (pb.gen ^ m),
    ← pow_mul pb.gen m p, hx, mul_comm]

/-- It suffices to find one unit whose `p`-th root lies in the cover field and whose residue
is not a `p`-th power. This unit need not give a generator of the whole cover. -/
theorem pow_ne_residue_of_root (hm : 0 < m) (hdeg : Module.finrank F E = m * p)
    {ζ : F} (hζ : IsPrimitiveRoot ζ (m * p)) (V : ValuationSubring F)
    {a f : F} (ha : V.valuation a = 1) (hf : V.valuation f = 1)
    (pb : PowerBasis F E) (hx : pb.gen ^ (m * p) = algebraMap F E f)
    {y : E} (hy : y ^ p = algebraMap F E a)
    (hbar : ∀ z : ResidueField V, z ^ p ≠ residue V ⟨a, (V.valuation_le_one_iff _).mp ha.le⟩)
    (z : ResidueField V) :
    z ^ p ≠ residue V ⟨f, (V.valuation_le_one_iff _).mp hf.le⟩ := by
  have ha0 : a ≠ 0 := by rintro rfl; simp at ha
  have hf0 : f ≠ 0 := by rintro rfl; simp at hf
  obtain ⟨i, c, hc⟩ := exists_pow_mul_pow_of_root hm hdeg hζ ha0 hf0 pb hx hy
  have hcV : c ∈ V := by
    rw [← V.valuation_le_one_iff, ← pow_le_one_iff_of_nonneg (zero_le) (NeZero.ne p)]
    simpa only [hc, map_mul, map_pow, hf, one_pow, one_mul] using ha.le
  let fV : V := ⟨f, (V.valuation_le_one_iff _).mp hf.le⟩
  let cV : V := ⟨c, hcV⟩
  have h : (⟨a, (V.valuation_le_one_iff _).mp ha.le⟩ : V) = fV ^ i * cV ^ p :=
    Subtype.ext hc
  intro hz
  apply hbar (z ^ i * residue V cV)
  rw [mul_pow, pow_right_comm z, hz, h, map_mul, map_pow, map_pow]

end SectionConjecture.SplitPieces
