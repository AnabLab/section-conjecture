import SectionConjecture.Ported.TauCeti.ClassFieldTheory.Brauer.RootsOfUnity
import SectionConjecture.Ported.TauCeti.ClassFieldTheory.Local.HilbertPairing
import TauCeti.NumberTheory.ClassFieldTheory.FiniteCohomology
import Mathlib.FieldTheory.KummerExtension
import Mathlib.RingTheory.Norm.Basic

/-!
# Orthogonal complements for the Hilbert symbol

Let `K` be a nonarchimedean local field containing the `p`-th roots of unity. The Hilbert symbol
`(a, b)` is, up to the choice of a root of unity, the cup product of the Kummer classes of `a` and
`b`. This file records two elementary consequences of its bilinearity, the Steinberg relation and
its nondegeneracy:

* the relation `(a, b) = 0` is symmetric (`cup_kummerClass_eq_zero_comm`);
* for a proper subgroup `B` of `Kˣ` containing the `p`-th powers there is `x ∈ Kˣ`, not a `p`-th
  power, with `(b, x) = 0` for all `b ∈ B` (`exists_orthogonal`).
-/

noncomputable section

namespace SectionConjecture.Standard

open TauCeti TauCeti.ClassFieldTheory

section Symmetry

variable {F : Type} [Field F] {n : ℕ} [Fact n.Prime] {ζ : F} (hζ : IsPrimitiveRoot ζ n)
  (hn : IsUnit (n : F))

private theorem cup_mul_left (a a' b : Fˣ) :
    (kummerCupPairing ζ hζ).cup 1 1 (kummerClass F hn (a * a')) (kummerClass F hn b) =
      (kummerCupPairing ζ hζ).cup 1 1 (kummerClass F hn a) (kummerClass F hn b) +
        (kummerCupPairing ζ hζ).cup 1 1 (kummerClass F hn a') (kummerClass F hn b) := by
  rw [kummerClass_mul, map_add, LinearMap.add_apply]

private theorem cup_mul_right (a b b' : Fˣ) :
    (kummerCupPairing ζ hζ).cup 1 1 (kummerClass F hn a) (kummerClass F hn (b * b')) =
      (kummerCupPairing ζ hζ).cup 1 1 (kummerClass F hn a) (kummerClass F hn b) +
        (kummerCupPairing ζ hζ).cup 1 1 (kummerClass F hn a) (kummerClass F hn b') := by
  rw [kummerClass_mul, map_add]

private theorem cup_self_neg (a : Fˣ) :
    (kummerCupPairing ζ hζ).cup 1 1 (kummerClass F hn a) (kummerClass F hn (-a)) = 0 := by
  have hp : n.Prime := Fact.out
  by_cases h1 : -a ∈ powerSubgroup Fˣ n
  · rw [(kummerClass_eq_zero_iff F hn).2 h1, map_zero]
  have hirr : Irreducible (Polynomial.X ^ n - Polynomial.C ((-a : Fˣ) : F)) := by
    refine X_pow_sub_C_irreducible_of_prime hp fun b hb ↦ h1 ?_
    have hb0 : b ≠ 0 := by
      rintro rfl
      exact (-a).ne_zero (by rw [← hb, zero_pow hp.ne_zero])
    rw [powerSubgroup_eq_range_powMonoidHom]
    exact ⟨Units.mk0 b hb0, Units.ext hb⟩
  have : Fact (Irreducible (Polynomial.X ^ n - Polynomial.C ((-a : Fˣ) : F))) := ⟨hirr⟩
  let f := Polynomial.X ^ n - Polynomial.C ((-a : Fˣ) : F)
  have hf0 : f ≠ 0 := hirr.ne_zero
  have hfm : f.Monic := Polynomial.monic_X_pow_sub_C _ hp.ne_zero
  let L := AdjoinRoot f
  let pb := AdjoinRoot.powerBasis hf0
  have : FiniteDimensional F L := pb.finite
  have hs : (AdjoinRoot.root f) ^ n = algebraMap F L ((-a : Fˣ) : F) := by
    have := AdjoinRoot.eval₂_root f
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, sub_eq_zero] at this
    exact this
  have hgen : IntermediateField.adjoin F {AdjoinRoot.root f} = ⊤ := by
    apply IntermediateField.toSubalgebra_injective
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (Algebra.IsAlgebraic.isAlgebraic _), AdjoinRoot.adjoinRoot_eq_top]
    rfl
  rw [cup_kummerClass_eq_zero_iff_mem_normGroup hζ hn a (-a) hs hgen]
  have hnorm : Algebra.norm F (AdjoinRoot.root f) = (-1) ^ n * (a : F) := by
    have h := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly pb
    rw [AdjoinRoot.powerBasis_gen, AdjoinRoot.minpoly_root hf0, hfm.leadingCoeff] at h
    rw [h, AdjoinRoot.powerBasis_dim]
    simp [f, hp.ne_zero.symm]
  have hx : Algebra.norm F (-AdjoinRoot.root f) = (a : F) := by
    have hfr : Module.finrank F L = n :=
      (AdjoinRoot.powerBasis hf0).finrank.trans Polynomial.natDegree_X_pow_sub_C
    rw [← neg_one_mul, map_mul, hnorm, ← mul_assoc,
      show (-1 : L) = algebraMap F L (-1) by rw [map_neg, map_one], Algebra.norm_algebraMap,
      hfr, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  have hne : (-AdjoinRoot.root f : L) ≠ 0 := by
    intro h0
    rw [h0, Algebra.norm_zero] at hx
    exact a.ne_zero hx.symm
  exact ⟨Units.mk0 _ hne, Units.ext hx⟩

/-- The Hilbert symbol is antisymmetric: `(a, b) + (b, a) = 0`. -/
theorem cup_kummerClass_add_swap (a b : Fˣ) :
    (kummerCupPairing ζ hζ).cup 1 1 (kummerClass F hn a) (kummerClass F hn b) +
      (kummerCupPairing ζ hζ).cup 1 1 (kummerClass F hn b) (kummerClass F hn a) = 0 := by
  have h := cup_self_neg hζ hn (a * b)
  have ha := cup_self_neg hζ hn a
  have hb := cup_self_neg hζ hn b
  have e1 : -(a * b) = -a * b := (neg_mul a b).symm
  have e2 : -(a * b) = -b * a := by rw [mul_comm a b, neg_mul]
  rw [cup_mul_left] at h
  nth_rw 1 [e1] at h
  rw [e2, cup_mul_right, cup_mul_right, ha, hb, zero_add, zero_add] at h
  exact h

/-- The relation `(a, b) = 0` for the Hilbert symbol is symmetric. -/
theorem cup_kummerClass_eq_zero_comm (a b : Fˣ) :
    (kummerCupPairing ζ hζ).cup 1 1 (kummerClass F hn a) (kummerClass F hn b) = 0 ↔
      (kummerCupPairing ζ hζ).cup 1 1 (kummerClass F hn b) (kummerClass F hn a) = 0 := by
  have h := cup_kummerClass_add_swap hζ hn a b
  constructor <;> intro h0 <;> simpa only [h0, zero_add, add_zero] using h

end Symmetry

section Orthogonal

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {p : ℕ} [Fact p.Prime] {ζ : F} (hζ : IsPrimitiveRoot ζ p) (hn : IsUnit (p : F))

/-- **Orthogonal complements for the Hilbert symbol.** A proper subgroup `B` of `Fˣ` containing the
`p`-th powers is orthogonal to some `x ∈ Fˣ` that is not a `p`-th power. -/
theorem exists_orthogonal {B : Subgroup Fˣ} (hB : powerSubgroup Fˣ p ≤ B) (hne : B ≠ ⊤) :
    ∃ x : Fˣ, x ∉ powerSubgroup Fˣ p ∧ ∀ b ∈ B,
      (kummerCupPairing ζ hζ).cup 1 1 (kummerClass F hn b) (kummerClass F hn x) = 0 := by
  let M := continuousCohomology 1 (muNRep p F)
  let tr := h2MuEquivZMod F hn
  let κ : Additive Fˣ →+ M :=
    { toFun := fun a ↦ kummerClass F hn a.toMul
      map_zero' := kummerClass_one F hn
      map_add' := fun a b ↦ kummerClass_mul F hn _ _ }
  have : Finite (muNRep p F).V := 
    (kummerCoeffEquivMuNRep p F).symm.toEquiv.finite_iff.2 inferInstance
  have : Finite M := finite_continuousCohomology_of_le_one hn.ne_zero _
    (isSmoothDiscrete_muNRep p F) le_rfl
  have : FiniteDimensional (ZMod p) M := Module.Finite.of_finite
  let W : Submodule (ZMod p) M := AddSubgroup.toZModSubmodule p (B.toAddSubgroup.map κ)
  have hW : W ≠ ⊤ := by
    intro h
    apply hne
    rw [eq_top_iff]
    intro a _
    have ha : kummerClass F hn a ∈ W := h ▸ Submodule.mem_top
    obtain ⟨b, hb, hba⟩ := ha
    have hab : kummerClass F hn (a / b.toMul) = 0 := by
      rw [kummerClass_div, sub_eq_zero]
      exact hba.symm
    have : a / b.toMul * b.toMul ∈ B := B.mul_mem (hB ((kummerClass_eq_zero_iff F hn).1 hab)) hb
    rwa [div_mul_cancel] at this
  obtain ⟨f, hf, hfW⟩ := Submodule.exists_le_ker_of_lt_top W (lt_top_iff_ne_top.2 hW)
  let Φ := (localSymbol (kummerCupPairing ζ hζ) tr).flip
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    exact separatingRight_localSymbol hζ tr y fun x ↦ LinearMap.congr_fun hy x
  have hsurj : Function.Surjective Φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq (K := ZMod p) (V := M)).symm).1 hinj
  obtain ⟨y, hy⟩ := hsurj f
  obtain ⟨x, rfl⟩ := kummerClass_surjective F hn y
  refine ⟨x, fun hx ↦ hf ?_, fun b hb ↦ ?_⟩
  · rw [← hy, (kummerClass_eq_zero_iff F hn).2 hx, map_zero]
  · have : f (kummerClass F hn b) = 0 := hfW ⟨.ofMul b, hb, rfl⟩
    rw [← hy] at this
    exact tr.map_eq_zero_iff.1 this

/-- **Nondegeneracy of the Hilbert symbol.** If `x ∈ Fˣ` is not a `p`-th power, then `(y, x) ≠ 0`
for some `y ∈ Fˣ`. -/
theorem exists_cup_kummerClass_ne_zero {x : Fˣ} (hx : x ∉ powerSubgroup Fˣ p) :
    ∃ y : Fˣ,
      (kummerCupPairing ζ hζ).cup 1 1 (kummerClass F hn y) (kummerClass F hn x) ≠ 0 := by
  by_contra! h
  exact hx ((forall_localSymbol_kummerClass_eq_zero_iff hζ (h2MuEquivZMod F hn) x).1 fun a ↦ by
    rw [localSymbol_apply, h a, map_zero])

end Orthogonal

end SectionConjecture.Standard
