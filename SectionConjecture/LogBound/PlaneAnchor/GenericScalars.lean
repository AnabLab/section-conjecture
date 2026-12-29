import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Descent of a fibrewise constant function at the generic points
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.Adjoint

open scoped TensorProduct

/-- The two copies of the element on the fibre product agree modulo nilpotents
by the Nullstellensatz. This gives agreement over every extension field. -/
private theorem fibrewise_ext {k A T : Type} [Field k] [IsAlgClosed k]
    [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
    [CommRing T] [Algebra k T] [Algebra A T] [IsScalarTower k A T]
    [Module.Finite A T]
    (u : T) (same : ∀ φ ψ : T →ₐ[k] k,
      (∀ a : A, φ (algebraMap A T a) = ψ (algebraMap A T a)) → φ u = ψ u) :
    ∀ {L : Type} [Field L] [Algebra k L] (φ ψ : T →ₐ[k] L),
      (∀ a : A, φ (algebraMap A T a) = ψ (algebraMap A T a)) → φ u = ψ u := by
  let B := T ⊗[A] T
  have : Algebra.FiniteType k B :=
    Algebra.FiniteType.trans (R := k) (S := A) (A := B) inferInstance inferInstance
  have : IsJacobsonRing B := isJacobsonRing_of_finiteType (A := k)
  let left : T →ₐ[k] B := Algebra.TensorProduct.includeLeft
  let right : T →ₐ[k] B := (Algebra.TensorProduct.includeRight : T →ₐ[A] B).restrictScalars k
  have agree (a : A) : left (algebraMap A T a) = right (algebraMap A T a) :=
    Algebra.TensorProduct.algebraMap_apply' (R := A) (A := T) (B := T) a
  let δ : B := left u - right u
  have hrad : δ ∈ (⊥ : Ideal B).radical := by
    rw [Ideal.radical_eq_jacobson, Ideal.jacobson]
    refine Ideal.mem_sInf.mpr fun m hm ↦ ?_
    have : m.IsMaximal := hm.2
    let : Field (B ⧸ m) := Ideal.Quotient.field m
    have : Module.Finite k (B ⧸ m) := finite_of_finite_type_of_isJacobsonRing k (B ⧸ m)
    let e : (B ⧸ m) ≃ₐ[k] k :=
      (AlgEquiv.ofBijective (Algebra.ofId k (B ⧸ m))
        IsAlgClosed.algebraMap_bijective_of_isIntegral).symm
    let f : B →ₐ[k] k := e.toAlgHom.comp (Ideal.Quotient.mkₐ k m)
    have hf := same (f.comp left) (f.comp right) fun a ↦ congrArg f (agree a)
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    apply e.injective
    rw [map_zero]
    change f (left u - right u) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr hf
  have hn : IsNilpotent δ := by
    obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hrad
    exact ⟨n, Ideal.mem_bot.mp hn⟩
  intro L _ _ φ ψ h
  let : Algebra A L := (φ.toRingHom.comp (algebraMap A T)).toAlgebra
  let φ' : T →ₐ[A] L := { φ.toRingHom with commutes' := fun _ ↦ rfl }
  let ψ' : T →ₐ[A] L := { ψ.toRingHom with commutes' := fun a ↦ (h a).symm }
  let f : B →ₐ[A] L := Algebra.TensorProduct.lift φ' ψ' fun _ _ ↦ Commute.all _ _
  have hf := (hn.map f).eq_zero
  change f ((u ⊗ₜ[A] (1 : T)) - ((1 : T) ⊗ₜ[A] u)) = 0 at hf
  have hl : f (u ⊗ₜ[A] (1 : T)) = φ u :=
    (Algebra.TensorProduct.lift_tmul (R := A) (S := A) φ' ψ'
      (fun _ _ ↦ Commute.all _ _) u 1).trans (by rw [map_one, mul_one]; rfl)
  have hr : f ((1 : T) ⊗ₜ[A] u) = ψ u :=
    (Algebra.TensorProduct.lift_tmul (R := A) (S := A) φ' ψ'
      (fun _ _ ↦ Commute.all _ _) 1 u).trans (by rw [map_one, one_mul]; rfl)
  rw [map_sub, hl, hr] at hf
  exact sub_eq_zero.mp hf

/-- All geometric points have the same value. It is Galois invariant, and the
maximal ideals separate elements of a reduced finite algebra. -/
private theorem scalar_of_maps {K B : Type} [Field K] [CharZero K] [CommRing B]
    [Algebra K B] [Module.Finite K B] [IsReduced B] [Nontrivial B] (x : B)
    (h : ∀ φ ψ : B →ₐ[K] AlgebraicClosure K, φ x = ψ x) :
    ∃ c : K, algebraMap K B c = x := by
  have embeddings (p : Ideal B) [p.IsMaximal] :
      Nonempty ((B ⧸ p) →ₐ[K] AlgebraicClosure K) := by
    let : Field (B ⧸ p) := Ideal.Quotient.field p
    let : Module.Finite K (B ⧸ p) :=
      Module.Finite.of_surjective (Ideal.Quotient.mkₐ K p).toLinearMap
        Ideal.Quotient.mk_surjective
    exact ⟨IsAlgClosed.lift⟩
  obtain ⟨p, hp, _⟩ := Ideal.exists_le_maximal (⊥ : Ideal B) bot_ne_top
  let : p.IsMaximal := hp
  obtain ⟨e⟩ := embeddings p
  let φ := e.comp (Ideal.Quotient.mkₐ K p)
  obtain ⟨c, hc⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) (φ x)).2
    (fun σ => h (σ.toAlgHom.comp φ) φ)
  refine ⟨c, (sub_eq_zero.mp ?_).symm⟩
  have hx : x - algebraMap K B c ∈ (⊥ : Ideal B).jacobson := by
    apply Ideal.mem_sInf.mpr
    intro q hq
    let : q.IsMaximal := hq.2
    let : Field (B ⧸ q) := Ideal.Quotient.field q
    obtain ⟨f⟩ := embeddings q
    let ψ := f.comp (Ideal.Quotient.mkₐ K q)
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    apply f.injective
    change ψ (x - algebraMap K B c) = f 0
    rw [map_sub, map_zero, ψ.commutes, h ψ φ, hc, sub_self]
  let : IsArtinianRing B := IsArtinianRing.of_finite K B
  rw [IsArtinianRing.jacobson_eq_radical] at hx
  exact IsReduced.eq_zero _ hx

/-- Localize at the chosen minimal prime, then clear both denominators. -/
private theorem generic_of_scalar {k A T : Type} [Field k] [CharZero k]
    [CommRing A] [Algebra k A] [IsReduced A] [CommRing T] [Algebra A T]
    [Module.Finite A T] [IsReduced T]
    (inj : Function.Injective (algebraMap A T)) (u : T)
    (hs : ∀ {K B : Type} [Field K] [CharZero K] [CommRing B] [Algebra A K]
      [Algebra K B] [Algebra T B] [Algebra A B] [IsScalarTower A K B] [IsScalarTower A T B]
      [Module.Finite K B] [IsReduced B] [Nontrivial B],
      ∃ c : K, algebraMap K B c = algebraMap T B u)
    (p : Ideal A) (hp : p ∈ minimalPrimes A) :
    ∃ b ∉ p, ∃ a : A, algebraMap A T b * u = algebraMap A T a := by
  let : p.IsPrime := hp.1.1
  let K := Localization.AtPrime p
  let : Ring.KrullDimLE 0 K := .of_isLocalization _ hp _
  let : Field K := Ring.KrullDimLE.isField_of_isReduced.toField
  let i : k →+* K := (algebraMap A K).comp (algebraMap k A)
  let : CharZero K := ⟨fun _ _ h ↦ CharZero.cast_injective (R := k)
    (i.injective (by simpa only [map_natCast] using h))⟩
  let B := K ⊗[A] T
  let : Algebra T B := Algebra.TensorProduct.rightAlgebra
  let M := Algebra.algebraMapSubmonoid T p.primeCompl
  let : IsLocalization M B := IsLocalization.tensorRight (A := K) p.primeCompl
  let : IsReduced B := isReduced_localizationPreserves M B inferInstance
  let : Nontrivial B := by
    refine not_subsingleton_iff_nontrivial.mp fun hB ↦ ?_
    have hz := (IsLocalization.subsingleton_iff (M := M) (S := B)).mp hB
    change (0 : T) ∈ p.primeCompl.map (algebraMap A T) at hz
    obtain ⟨a, ha, he⟩ := Submonoid.mem_map.mp hz
    have e : a = 0 := inj (he.trans (map_zero (algebraMap A T)).symm)
    subst a
    exact ha p.zero_mem
  obtain ⟨c, hc⟩ := hs (K := K) (B := B)
  obtain ⟨⟨a, b⟩, hfrac⟩ := IsLocalization.surj p.primeCompl c
  have heq : algebraMap T B (algebraMap A T (b : A) * u) =
      algebraMap T B (algebraMap A T a) := by
    calc
      _ = algebraMap K B (c * algebraMap A K (b : A)) := by
        rw [map_mul, map_mul, hc, ← IsScalarTower.algebraMap_apply A T B,
          ← IsScalarTower.algebraMap_apply A K B, mul_comm]
      _ = _ := by
        rw [hfrac, ← IsScalarTower.algebraMap_apply A K B,
          ← IsScalarTower.algebraMap_apply A T B]
  obtain ⟨⟨d, hd⟩, hm⟩ := (IsLocalization.eq_iff_exists M B).mp heq
  change d ∈ p.primeCompl.map (algebraMap A T) at hd
  obtain ⟨s, hs₀, rfl⟩ := Submonoid.mem_map.mp hd
  refine ⟨s * (b : A), p.primeCompl.mul_mem hs₀ b.2, s * a, ?_⟩
  simpa only [map_mul, mul_assoc] using hm

/-- Clear one denominator outside each minimal prime. The finite map may
have several sheets and the base may have several components. -/
theorem generic_scalars {k A T : Type} [Field k] [IsAlgClosed k] [CharZero k]
    [CommRing A] [Algebra k A] [Algebra.FiniteType k A] [IsReduced A]
    [CommRing T] [Algebra k T] [Algebra A T] [IsScalarTower k A T]
    [Module.Finite A T] [IsReduced T]
    (inj : Function.Injective (algebraMap A T))
    (u : T) (same : ∀ φ ψ : T →ₐ[k] k,
      (∀ a : A, φ (algebraMap A T a) = ψ (algebraMap A T a)) → φ u = ψ u)
    (p : Ideal A) (hp : p ∈ minimalPrimes A) :
    ∃ b ∉ p, ∃ a : A, algebraMap A T b * u = algebraMap A T a := by
  refine generic_of_scalar (k := k) inj u ?_ p hp
  intro K B _ _ _ _ _ _ _ _ _ _ _ _
  apply scalar_of_maps
  intro φ ψ
  let f := φ.toRingHom.comp (algebraMap T B)
  let g := ψ.toRingHom.comp (algebraMap T B)
  have he (a : A) : f (algebraMap A T a) = g (algebraMap A T a) := by
    change φ (algebraMap T B (algebraMap A T a)) = ψ (algebraMap T B (algebraMap A T a))
    rw [← IsScalarTower.algebraMap_apply A T B, IsScalarTower.algebraMap_apply A K B,
      φ.commutes, ψ.commutes]
  let : Algebra k (AlgebraicClosure K) := (f.comp (algebraMap k T)).toAlgebra
  let F : T →ₐ[k] AlgebraicClosure K := { f with commutes' := fun _ => rfl }
  have hg (b : k) : g (algebraMap k T b) = f (algebraMap k T b) := by
    rw [IsScalarTower.algebraMap_apply k A T]
    exact (he _).symm
  let G : T →ₐ[k] AlgebraicClosure K := { g with commutes' := hg }
  exact fibrewise_ext (k := k) (A := A) u same F G he

end SectionConjecture.LogBound.PlaneAnchor.Adjoint
