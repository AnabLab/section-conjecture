import SectionConjecture.Standard.FiniteFieldOfDefinition
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import SectionConjecture.PartI.UnramifiedArc.Integers

/-!
# Lifting residue classes by roots of unity

Draft §2, proof of Lemma 2.5 (`intnorms.tex`, lines 365–416).
-/

noncomputable section

namespace SectionConjecture.LocalCover

open IsLocalRing
open scoped IntermediateField

/-- The residue field of `ℂ_p` embeds into the algebraic closure of `𝔽_p`. -/
theorem nonempty_residue_embedding (p : ℕ) [Fact p.Prime] :
    Nonempty (ResidueField (PadicComplexInt p) →+* AlgebraicClosure (ZMod p)) := by
  let κ := ResidueField (PadicComplexInt p)
  have : CharP κ p := MetroLevels.charP_residueField
  let : Algebra (ZMod p) κ := (ZMod.castHom (dvd_refl p) κ).toAlgebra
  have := Standard.isAlgebraic_padicComplexResidue p
  exact ⟨(IsAlgClosed.lift : κ →ₐ[ZMod p] AlgebraicClosure (ZMod p)).toRingHom⟩

/-- Every residue class in `ℂ_p` is fixed by some positive power of Frobenius. -/
theorem exists_residue_pow_eq (p : ℕ) [Fact p.Prime] (x : ResidueField (PadicComplexInt p)) :
    ∃ q : ℕ, 0 < q ∧ x ^ (p ^ q) = x := by
  classical
  let κ := ResidueField (PadicComplexInt p)
  have : CharP κ p := MetroLevels.charP_residueField
  let : Algebra (ZMod p) κ := (ZMod.castHom (dvd_refl p) κ).toAlgebra
  have := Standard.isAlgebraic_padicComplexResidue p
  let K := (ZMod p)⟮x⟯
  have : FiniteDimensional (ZMod p) K := IntermediateField.adjoin.finiteDimensional
    (Algebra.IsAlgebraic.isAlgebraic (R := ZMod p) x).isIntegral
  have : Finite K := Module.finite_of_finite (ZMod p)
  let : Fintype K := Fintype.ofFinite K
  let q := Module.finrank (ZMod p) K
  have hcard : Fintype.card K = p ^ q := (Module.card_eq_pow_finrank (K := ZMod p) (V := K)).trans
    (by rw [ZMod.card])
  let y : K := ⟨x, IntermediateField.mem_adjoin_simple_self _ _⟩
  have hy : y ^ (p ^ q) = y := hcard ▸ FiniteField.pow_card y
  refine ⟨q, Module.finrank_pos, ?_⟩
  have hyx : K.val y = x := rfl
  simpa only [map_pow, hyx] using congrArg K.val hy

end SectionConjecture.LocalCover

namespace SectionConjecture.LocalCover

open CpExt IsLocalRing

/-- Each residue class of a Henselian subfield of `ℂ_p` lifts to zero or to a root of unity
of order prime to `p`. -/
theorem exists_residue_lift_root (p : ℕ) [Fact p.Prime] {k : Type} [Field k]
    [Algebra k ℂ_[p]] (E : IntermediateField k ℂ_[p]) [HenselianLocalRing (intSubring p E)]
    (x : intSubring p E) :
    ∃ z : intSubring p E, residue _ z = residue _ x ∧
      (z = 0 ∨ ∃ n : ℕ, 0 < n ∧ n.Coprime p ∧ IsUnit (n : PadicComplexInt p) ∧ z ^ n = 1) := by
  by_cases hx : residue _ x = 0
  · exact ⟨0, (map_zero _).trans hx.symm, Or.inl rfl⟩
  let f := intSubringToPadicComplexInt p E
  let : IsLocalHom f := isLocalHom_intSubringToPadicComplexInt p E
  let ρ := ResidueField.map f
  let a := ρ (residue _ x)
  obtain ⟨q, hq, ha⟩ := exists_residue_pow_eq p a
  let n := p ^ q - 1
  have hpq : 1 < p ^ q := one_lt_pow₀ (Fact.out : p.Prime).one_lt hq.ne'
  have hn : 0 < n := Nat.sub_pos_of_lt hpq
  let κ := ResidueField (PadicComplexInt p)
  let : CharP κ p := MetroLevels.charP_residueField
  have hnκ : (n : κ) = -1 := by
    change ((p ^ q - 1 : ℕ) : κ) = -1
    rw [Nat.cast_sub hpq.le, Nat.cast_pow, CharP.cast_eq_zero κ p, zero_pow hq.ne',
      Nat.cast_one, zero_sub]
  have hunitW : IsUnit (n : PadicComplexInt p) := by
    rw [← residue_ne_zero_iff_isUnit, map_natCast, hnκ]
    exact neg_ne_zero.mpr one_ne_zero
  have hunitE : IsUnit (n : intSubring p E) :=
    IsUnit.of_map f _ (by simpa only [map_natCast] using hunitW)
  have hcop : n.Coprime p := by
    refine Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd Fact.out).mpr ?_)
    rintro ⟨b, hb⟩
    rw [hb, Nat.cast_mul, CharP.cast_eq_zero κ p, zero_mul] at hnκ
    exact neg_ne_zero.mpr one_ne_zero hnκ.symm
  have hapow : a ^ n = 1 := by
    have ha0 : a ≠ 0 := fun h0 ↦ hx (ρ.injective (h0.trans (map_zero ρ).symm))
    apply mul_right_cancel₀ ha0
    rw [← pow_succ, Nat.sub_add_cancel hpq.le, one_mul, ha]
  have hxp : residue _ x ^ n = 1 := ρ.injective (by
    rw [map_pow, map_one]
    exact hapow)
  obtain ⟨z, hz, hzx⟩ := exists_pow_eq_one_residue_eq hunitE hn.ne' hxp
  exact ⟨z, hzx, Or.inr ⟨n, hn, hcop, hunitW, hz⟩⟩

/-- The integers of the maximal unramified subfield of a Henselian subfield `L` surject onto
the residue field of `L`, since they contain the prime-to-`p` roots of unity of `L`. -/
theorem exists_surjective_residue_maxUnramified (p : ℕ) [Fact p.Prime] {k : Type} [Field k]
    [Algebra k ℂ_[p]] (L : IntermediateField k ℂ_[p]) [HenselianLocalRing (intSubring p L)] :
    ∃ f : intSubring p (maxUnramified p k L) →+* intSubring p L,
      (∀ a, ((f a : L) : ℂ_[p]) = ((a : maxUnramified p k L) : ℂ_[p])) ∧
      Function.Surjective ((Ideal.Quotient.mk (maximalIdeal (intSubring p L))).comp f) := by
  let E := maxUnramified p k L
  have hEL : E ≤ L := IntermediateField.adjoin_le_iff.mpr Set.inter_subset_left
  let e : E →+* L := (IntermediateField.inclusion hEL).toRingHom
  let f : intSubring p E →+* intSubring p L :=
    (e.comp (intSubring p E).subtype).codRestrict (intSubring p L).toSubring fun z ↦ z.property
  refine ⟨f, fun _ ↦ rfl, fun c ↦ ?_⟩
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective c
  obtain ⟨z, hzx, hz⟩ := exists_residue_lift_root p L x
  have hzE : ((z : L) : ℂ_[p]) ∈ E := by
    rcases hz with rfl | ⟨n, hn, hcop, _, hpow⟩
    · exact E.zero_mem
    · refine IntermediateField.subset_adjoin k _ ⟨(z : L).property, n, hn, hcop, ?_⟩
      change (((L.val : L →+* ℂ_[p]).comp (intSubring p L).subtype) z) ^ n = 1
      simpa only [map_pow, map_one] using
        congrArg ((L.val : L →+* ℂ_[p]).comp (intSubring p L).subtype) hpow
  let z' : intSubring p E := ⟨⟨_, hzE⟩, z.property⟩
  exact ⟨z', hzx⟩

end SectionConjecture.LocalCover
