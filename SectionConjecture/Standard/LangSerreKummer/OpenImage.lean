import SectionConjecture.Standard.LangSerreKummer.Conjugation
import SectionConjecture.Standard.LangSerreKummer.Division
import SectionConjecture.Standard.LangSerreKummer.Transport
import Mathlib.Data.Nat.Factorization.Basic

/-! # An open image at the generic point -/

open SAV

namespace SectionConjecture.Standard.KummerImage

variable {k L M : Type} [Field k] [Field L] [Field M]
  [Algebra k L] [Algebra k M] {A : AbVar k}

/-- Remove the prime-to-p factor of a uniform exponent on p-primary torsion. -/
private theorem exists_preimage {G : Type} [AddCommGroup G] {p n m : ℕ}
    (hp : p.Prime) (hm : ¬ p ∣ m) {t : G} (ht : p ^ n • t = 0) :
    ∃ u : G, p ^ n • u = 0 ∧ m • u = t := by
  obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.mpr
    (hp.coprime_pow_of_not_dvd (m := n) hm)
  refine ⟨a • t, by rw [smul_comm, ht, smul_zero], ?_⟩
  rw [smul_comm]
  simpa only [add_zsmul, mul_zsmul, natCast_zsmul, ht, smul_zero, add_zero, one_zsmul] using
    congrArg (fun z : ℤ ↦ z • t) hab

/-- At every level the specified multiple of the torsion group acts by translations. -/
def OpenAt (y : A.Point M) (p : ℕ) : Prop :=
  ∃ c : ℕ, ∀ n : ℕ, ∀ R : A.Point (AlgebraicClosure M),
    p ^ n • R = A.map (IsScalarTower.toAlgHom k M (AlgebraicClosure M)) y →
    ∀ t : A.Point k, p ^ n • t = 0 →
    ∃ σ : AlgebraicClosure M ≃ₐ[M] AlgebraicClosure M, Moves R σ (p ^ c • t)

/-- Transfer the open image conclusion along containment of the Kummer images. -/
theorem Covers.openAt {P : A.Point L} {y : A.Point M} (h : Covers P y)
    {p : ℕ} [hp : Fact p.Prime] (hy : OpenAt y p) : OpenAt P p := by
  obtain ⟨c, hc⟩ := hy
  refine ⟨c, fun n Q hQ t ht ↦ ?_⟩
  obtain ⟨R, hR, hσ⟩ := h (p ^ n) (pow_pos hp.out.pos _) Q hQ
  obtain ⟨σ, hs⟩ := hc n R hR t ht
  obtain ⟨u, τ, hu, hτ⟩ := hσ σ
  have he : u = p ^ c • t :=
    A.map_injective (Algebra.ofId k (AlgebraicClosure M)) (add_left_cancel (hu.symm.trans hs))
  exact ⟨τ, he ▸ hτ⟩

private theorem moves_over_field {K Ω : Type} [Field K] [Field Ω] [Algebra k K] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower k K Ω] [Algebra M Ω] [IsScalarTower k M Ω]
    {σ : Ω ≃ₐ[K] Ω} {R : A.Point Ω} {t : A.Point k} (hσ : Moves R σ t)
    (hfix : ∀ a : M, σ (algebraMap M Ω a) = algebraMap M Ω a) :
    ∃ τ : Ω ≃ₐ[M] Ω, Moves R τ t :=
  ⟨{ σ.toRingEquiv with commutes' := hfix }, hσ⟩

/-- Above a generic point, two division points at the same level come from
embeddings of the same algebraic extension of its residue field. A fixed power
of the conjugating automorphism then fixes the given field of definition. -/
theorem openAt_of_generic [CharZero k] (hM : (⊤ : IntermediateField k M).FG)
    (y : A.Point M) (hgen : IsGenericPoint (AV.image y) Set.univ)
    (p : ℕ) [hp : Fact p.Prime] : OpenAt y p := by
  obtain ⟨K, _, _, _, _, hy⟩ := exists_field_of_generic y hgen
  have : IsScalarTower k K (AlgebraicClosure M) := IsScalarTower.to₁₂₄ k K M _
  obtain ⟨d, hd, hc⟩ := exists_uniform_conjugation (K := K) (Ω := AlgebraicClosure M) hM
  obtain ⟨c, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hd.ne' p hp.out.ne_one
  refine ⟨c, fun n R hR t ht ↦ ?_⟩
  obtain ⟨u, hu, he⟩ := exists_preimage hp.out hm ht
  obtain ⟨E, _, _, _, i, j, h⟩ := hy (AlgebraicClosure M) (p ^ n) (pow_pos hp.out.pos _) R
    (R + A.map (Algebra.ofId k (AlgebraicClosure M)) u) hR (by
      rw [smul_add, hR, ← map_nsmul, hu, map_zero, add_zero])
  obtain ⟨σ, hσ, hfix⟩ := hc E i j
  have hs : Moves R σ u := h σ hσ
  have hs' := hs.pow (p ^ c * m)
  rw [mul_smul, he] at hs'
  exact moves_over_field hs' hfix

end SectionConjecture.Standard.KummerImage
