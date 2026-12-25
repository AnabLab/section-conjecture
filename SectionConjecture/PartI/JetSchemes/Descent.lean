import SectionConjecture.PartI.JetSchemes.Norm
import SectionConjecture.PartI.JetSchemes.TwistedDerivation
import Mathlib.FieldTheory.PurelyInseparable.Exponent

namespace SectionConjecture.LocalCover

variable {K L : Type} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]

omit [FiniteDimensional K L] in
private theorem nonempty_closure_algHom (M : IntermediateField K L) :
    Nonempty (AlgebraicClosure M →ₐ[K] AlgebraicClosure L) :=
  ⟨(IsAlgClosed.lift : AlgebraicClosure M →ₐ[M] AlgebraicClosure L).restrictScalars K⟩

private theorem exists_extend (M : IntermediateField K L) (f : M →ₐ[K] AlgebraicClosure L) :
    ∃ φ : L →ₐ[K] AlgebraicClosure L, ∀ x : M, φ x = f x := by
  obtain ⟨φ, hφ⟩ := IntermediateField.exists_algHom_of_splits (f := f)
    (hK' := by exact fun s ↦ ⟨Algebra.IsIntegral.isIntegral s, IsAlgClosed.splits _⟩)
  exact ⟨φ, fun x ↦ DFunLike.congr_fun hφ x⟩

private theorem emb_adjoin_eq (S : Set L)
    (h : ∀ (σ τ : L →ₐ[K] AlgebraicClosure L), ∀ z ∈ S, σ z = τ z)
    (f g : IntermediateField.adjoin K S →ₐ[K]
      AlgebraicClosure (IntermediateField.adjoin K S)) : f = g := by
  obtain ⟨j⟩ := nonempty_closure_algHom (IntermediateField.adjoin K S)
  have hj : Function.Injective j := j.toRingHom.injective
  obtain ⟨φ, hφ⟩ := exists_extend _ (j.comp f)
  obtain ⟨ψ, hψ⟩ := exists_extend _ (j.comp g)
  refine IntermediateField.adjoin_algHom_ext K fun x hx ↦ hj ?_
  have hm : x ∈ IntermediateField.adjoin K S := IntermediateField.subset_adjoin K S hx
  exact (hφ ⟨x, hm⟩).symm.trans ((h φ ψ x hx).trans (hψ ⟨x, hm⟩))

/-- A family in a finite extension fixed by all conjugations lies in a single finite
level of the purely inseparable tower. -/
theorem exists_uniform_pow_of_conj_eq (p : ℕ) [Fact p.Prime] [CharP K p] (S : Set L)
    (h : ∀ (σ τ : L →ₐ[K] AlgebraicClosure L), ∀ z ∈ S, σ z = τ z) :
    ∃ n : ℕ, ∀ z ∈ S, z ^ (p ^ n) ∈ (algebraMap K L).range := by
  have : ExpChar K p := ExpChar.prime Fact.out
  have : IsPurelyInseparable K (IntermediateField.adjoin K S) :=
    (isPurelyInseparable_iff_subsingleton_emb K (IntermediateField.adjoin K S)).mpr
      ⟨emb_adjoin_eq S h⟩
  refine ⟨IsPurelyInseparable.exponent K (IntermediateField.adjoin K S), fun z hz ↦ ?_⟩
  have hm : z ∈ IntermediateField.adjoin K S := IntermediateField.subset_adjoin K S hz
  obtain ⟨y, hy⟩ := RingHom.mem_range.mp (IsPurelyInseparable.exponent_def' K p
    (⟨z, hm⟩ : IntermediateField.adjoin K S))
  have hy' := congrArg (IntermediateField.adjoin K S).val hy
  rw [AlgHom.commutes, map_pow] at hy'
  exact RingHom.mem_range.mpr ⟨y, hy'⟩

end SectionConjecture.LocalCover

/-!
# Descent of the second coordinate of a jet on a finite cover

Rigidity is tested on conjugate differences over the original function field.
After killing the separable part, we descend through Frobenius one power at a time.
-/

open scoped IntermediateField
open TauCeti KaehlerDifferential

namespace SectionConjecture.LocalCover

open LogDifferential

variable {k K L : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [Field L]
  [Algebra K L] (p : ℕ) [Fact p.Prime] [CharP K p]

omit [IsAlgClosed k] in
private theorem integral_map {E : Type} [Field E] [Algebra K E] {P : Place k K} {z : L}
    (hz : PlaceIntegral P z) (σ : L →ₐ[K] E) : PlaceIntegral P (σ z) := by
  let : Algebra P.integers L := Place.algebraIntegersExtension L P
  let : Algebra P.integers E := Place.algebraIntegersExtension E P
  have : IsScalarTower P.integers K L := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower P.integers K E := .of_algebraMap_eq fun _ ↦ rfl
  exact IsIntegral.map (σ.restrictScalars P.integers) (show IsIntegral P.integers z from hz)

variable [CharP k p]

/-- Conjugate differences of a second Witt coordinate vanish. Their transformation
law is that of the dual of the Frobenius pullback of the cotangent bundle. -/
theorem eq_of_twisted_conjugates (hK : IsFunctionField k K) (hg : 2 ≤ genus k K)
    {E : Type} [Field E] [Algebra K E] [Algebra.IsAlgebraic K E]
    (δ : K → L)
    (hadd : ∀ a b, ∃ c : K, δ (a + b) = δ a + δ b + algebraMap K L c)
    (hmul : ∀ a b, ∃ c : K, δ (a * b) = algebraMap K L (a ^ p) * δ b +
      algebraMap K L (b ^ p) * δ a + algebraMap K L c)
    (hreg : ∀ P : Place k K, ∃ t : K, P.ord t = 1 ∧
      ∃ c : K, PlaceIntegral P (δ t + algebraMap K L c))
    (σ τ : L →ₐ[K] E) (y : K) : σ (δ y) = τ (δ y) := by
  obtain ⟨x, hx, hsep⟩ := hK.exists_transcendental_and_isSeparable_adjoin_of_perfectField
  let d : K → E := fun a ↦ σ (δ a) - τ (δ a)
  have hc (z : K) : d z = algebraMap K E (derivativeOfSeparating hx z ^ p) * d x := by
    have h := iteratedFrobeniusLeibniz_apply p 1 hx d
    rw [pow_one] at h
    refine h ?_ ?_ z
    · intro a b
      obtain ⟨c, he⟩ := hadd a b
      simp only [d, he, map_add, AlgHom.commutes]
      abel
    · intro a b
      obtain ⟨c, he⟩ := hmul a b
      simp only [d, he, map_add, map_mul, AlgHom.commutes]
      ring
  have hd : d x = 0 := by
    apply eq_zero_of_integral_frobenius_values (p := p) hK hg hx
    intro P
    obtain ⟨t, ht, c, hi⟩ := hreg P
    obtain ⟨ht', hsep'⟩ := uniformizer_separating p hK P ht
    refine ⟨t, ht, D_ne_zero_of_separating ht', ?_⟩
    rw [← hc]
    have h := (integral_map hi σ).sub (integral_map hi τ)
    simp only [map_add, AlgHom.commutes, add_sub_add_right_eq_sub] at h
    exact h
  exact sub_eq_zero.mp (show d y = 0 by rw [hc, hd, mul_zero])

/-- Draft §2, lines 284–303. A second coordinate with integral representatives on
the uniformizers and the Witt addition and multiplication laws modulo the base
field is defined over the base field. -/
theorem exists_base_of_integral_twisted [FiniteDimensional K L]
    (hK : IsFunctionField k K) (hg : 2 ≤ genus k K) (δ : K → L)
    (hadd : ∀ a b, ∃ c : K, δ (a + b) = δ a + δ b + algebraMap K L c)
    (hmul : ∀ a b, ∃ c : K, δ (a * b) = algebraMap K L (a ^ p) * δ b +
      algebraMap K L (b ^ p) * δ a + algebraMap K L c)
    (hreg : ∀ P : Place k K, ∃ t : K, P.ord t = 1 ∧
      ∃ c : K, PlaceIntegral P (δ t + algebraMap K L c)) :
    ∀ a : K, ∃ b : K, algebraMap K L b = δ a := by
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  obtain ⟨n, hn⟩ := exists_uniform_pow_of_conj_eq (K := K) p (Set.range δ)
    (by
      rintro σ τ _ ⟨y, rfl⟩
      exact eq_of_twisted_conjugates p hK hg δ hadd hmul hreg σ τ y)
  have H (a : K) : ∃ b : K, algebraMap K L b = δ a ^ (p ^ n) :=
    hn _ ⟨a, rfl⟩
  clear hn
  induction n with
  | zero =>
    simpa only [pow_zero, pow_one] using H
  | succ n ih =>
    choose D hD using H
    have hpow (z : K) : (algebraMap K L z ^ (p ^ n)) ^ p =
        algebraMap K L z ^ (p ^ (n + 1)) := by rw [← pow_mul, pow_succ]
    have hadd' (a b : K) : ∃ c : K, D (a + b) = D a + D b + c ^ p := by
      obtain ⟨c, hc⟩ := hadd a b
      refine ⟨c ^ (p ^ n), (algebraMap K L).injective ?_⟩
      rw [hD, hc, add_pow_char_pow, add_pow_char_pow, map_add, map_add, hD, hD,
        map_pow, map_pow, hpow]
    have hmul' (a b : K) : ∃ c : K, D (a * b) =
        a ^ (p ^ (n + 2)) * D b + b ^ (p ^ (n + 2)) * D a + c ^ p := by
      obtain ⟨c, hc⟩ := hmul a b
      refine ⟨c ^ (p ^ n), (algebraMap K L).injective ?_⟩
      have he (z : K) : (algebraMap K L (z ^ p)) ^ (p ^ (n + 1)) =
          algebraMap K L (z ^ (p ^ (n + 2))) := by
        rw [← map_pow, ← pow_mul, ← pow_succ']
      rw [hD, hc, add_pow_char_pow, add_pow_char_pow, mul_pow, mul_pow, he, he,
        map_add, map_add, map_mul, map_mul, hD, hD, map_pow (algebraMap K L) (_ ^ _),
        map_pow (algebraMap K L) c, hpow]
    have hreg' (P : Place k K) :
        ∃ t : K, P.ord t = 1 ∧ ∃ c : K, D t + c ^ p ∈ P.integers := by
      obtain ⟨t, ht, c, hc⟩ := hreg P
      refine ⟨t, ht, c ^ (p ^ n), PlaceIntegral.mem_integers (L := L) ?_⟩
      rw [map_add, hD, map_pow, map_pow, hpow, ← add_pow_char_pow]
      exact hc.pow _
    apply ih
    intro a
    obtain ⟨b, hb⟩ := exists_pow_of_regular_twisted p hK hg (n + 2) (by omega)
      D hadd' hmul' hreg' a
    refine ⟨b, frobenius_inj L p ?_⟩
    change algebraMap K L b ^ p = (δ a ^ (p ^ n)) ^ p
    rw [← map_pow, hb, hD, ← pow_mul, pow_succ]

end SectionConjecture.LocalCover
