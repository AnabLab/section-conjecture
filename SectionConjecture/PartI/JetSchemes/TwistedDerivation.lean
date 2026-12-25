import SectionConjecture.PartI.JetSchemes.Orders
import SectionConjecture.Ported.TauCeti.FieldTheory.FunctionField.Differential.Helpers

/-! # Twisted derivations and descent through Frobenius -/

open scoped IntermediateField
open TauCeti.AlgebraicGeometry TauCeti KaehlerDifferential SectionConjecture.LogDifferential

namespace SectionConjecture.LocalCover

variable {k K : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K]
  (p : ℕ) [Fact p.Prime] [CharP K p]

private def IteratedFrobeniusTarget (L : Type) := L

/-- The chain rule in a separating coordinate for a derivation twisted by iterated
Frobenius. The twisted derivation kills the perfect field of constants. -/
theorem iteratedFrobeniusLeibniz_apply {L : Type} [Field L] [Algebra K L]
    (n : ℕ) {x : K} (hx : Transcendental k x) [Algebra.IsSeparable k⟮x⟯ K]
    (d : K → L) (hadd : ∀ a b, d (a + b) = d a + d b)
    (hmul : ∀ a b, d (a * b) =
      algebraMap K L (a ^ (p ^ n)) * d b + algebraMap K L (b ^ (p ^ n)) * d a)
    (y : K) : d y = algebraMap K L (derivativeOfSeparating hx y ^ (p ^ n)) * d x := by
  let : ExpChar K p := ExpChar.prime Fact.out
  let : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  let M := IteratedFrobeniusTarget L
  let : AddCommGroup M := (inferInstance : AddCommGroup L)
  let : Module K M := Module.compHom L ((algebraMap K L).comp (iterateFrobenius K p n))
  let : Module k M := Module.compHom M (algebraMap k K)
  let : IsScalarTower k K M := IsScalarTower.of_compHom k K M
  let l : K →+ M :=
    { toFun := d
      map_zero' := (add_eq_left (a := d 0)).mp (by simpa only [zero_add] using (hadd 0 0).symm)
      map_add' := hadd }
  let dNat : Derivation ℕ K M := Derivation.mk' l.toNatLinearMap hmul
  have hpow (a : K) : d (a ^ p) = 0 := by
    change dNat (a ^ p) = 0
    rw [dNat.leibniz_pow]
    exact (show ∀ z : L, p • z = 0 from fun z ↦ by
      rw [nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]) _
  have hk (c : k) : d (algebraMap k K c) = 0 := by
    obtain ⟨b, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c (Fact.out : p.Prime).pos
    rw [map_pow, hpow]
  have hsmul (c : k) (v : K) : d (c • v) = algebraMap K L (algebraMap k K c ^ (p ^ n)) * d v := by
    rw [Algebra.smul_def, hmul, hk, mul_zero, add_zero]
  let l' : K →ₗ[k] M :=
    { toFun := d
      map_add' := hadd
      map_smul' := hsmul }
  let d' : Derivation k K M := Derivation.mk' l' hmul
  exact d'.apply_eq_derivativeOfSeparating_smul hx y

variable [CharP k p]

/-- The first-jet lemma in `intnorms.tex`, lines 290–303. A function satisfying
the iterated Frobenius Leibniz rule modulo `p`-th powers and regular modulo `p`-th
powers on the uniformizers takes values in the subfield of `p`-th powers. -/
theorem exists_pow_of_regular_twisted (hK : IsFunctionField k K) (hg : 2 ≤ genus k K)
    (n : ℕ) (hn : 0 < n) (δ : K → K)
    (hadd : ∀ a b : K, ∃ c : K, δ (a + b) = δ a + δ b + c ^ p)
    (hmul : ∀ a b : K, ∃ c : K, δ (a * b) = a ^ (p ^ n) * δ b + b ^ (p ^ n) * δ a + c ^ p)
    (hreg : ∀ P : Place k K, ∃ t : K, P.ord t = 1 ∧ ∃ c : K, δ t + c ^ p ∈ P.integers)
    (y : K) : ∃ a : K, a ^ p = δ y := by
  let : ExpChar K p := ExpChar.prime Fact.out
  obtain ⟨x, hx, hxsep⟩ := hK.exists_transcendental_and_isSeparable_adjoin_of_perfectField
  let := hxsep
  let d : K → K := fun a ↦ derivativeOfSeparating hx (δ a)
  have hdp (a : K) : derivativeOfSeparating hx (a ^ p) = 0 := by
    rw [Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
  have hdq (a : K) : derivativeOfSeparating hx (a ^ (p ^ n)) = 0 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [pow_succ, pow_mul]
    exact hdp _
  have hdadd (a b : K) : d (a + b) = d a + d b := by
    obtain ⟨c, hc⟩ := hadd a b
    simp only [d, hc, map_add, hdp, add_zero]
  have hdmul (a b : K) : d (a * b) = a ^ (p ^ n) * d b + b ^ (p ^ n) * d a := by
    obtain ⟨c, hc⟩ := hmul a b
    simp only [d, hc, map_add, hdp, add_zero, Derivation.leibniz, hdq, smul_eq_mul, mul_zero]
  have hchain (t : K) : d t = derivativeOfSeparating hx t ^ (p ^ n) * d x := by
    simpa only [Algebra.algebraMap_self_apply] using
      iteratedFrobeniusLeibniz_apply (L := K) p n hx d hdadd
        (by simpa only [Algebra.algebraMap_self_apply] using hdmul) t
  have hdx : d x = 0 := by
    apply eq_zero_of_regular_frobenius_differential (p := p) hK hg (p ^ n)
      (Nat.one_lt_pow hn.ne' (Fact.out : p.Prime).one_lt) hx
    intro P
    obtain ⟨t, ht, c, hc⟩ := hreg P
    obtain ⟨htr, htsep⟩ := uniformizer_separating p hK P ht
    refine ⟨t, ht, D_ne_zero_of_separating htr, ?_⟩
    rw [← hchain]
    have he : derivativeOfSeparating hx (δ t + c ^ p) = d t := by
      simp only [d, map_add, hdp, add_zero]
    rw [← he]
    exact ord_add_coeff_divisorD_nonneg_of_mem_integers (p := p) hK P hx hc
  have hdy : derivativeOfSeparating hx (δ y) = 0 := by
    change d y = 0
    rw [hchain, hdx, mul_zero]
  have hD : D k K (δ y) = 0 := by
    rw [← derivativeOfSeparating_smul_D hx (δ y), hdy, zero_smul]
  exact RingHom.mem_fieldRange.mp ((hK.D_eq_zero_iff_mem_fieldRange_frobenius p (δ y)).mp hD)

end SectionConjecture.LocalCover
