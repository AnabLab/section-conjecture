import SectionConjecture.PartI.CyclotomicGalS
import SectionConjecture.Standard.GaloisLocalization
import TauCeti.Topology.Algebra.GroupAction.InternalHom.Basic
import TauCeti.RingTheory.RootsOfUnity.Action
import TauCeti.Algebra.GroupAction.TypeTags
import TauCeti.GroupTheory.GroupAction.FixedPoints
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Roots of unity in `K̄` fixed by the ramification kernel, and duality from a perfect pairing

For a primitive `p ^ m`-th root of unity `ζ` in `K̄` and `p ^ m ∣ N`, `rootHom` is the embedding
`ℤ/p^m → μ_N(K̄)^{ramKernel}`, `a ↦ ζ ^ a`. It lands in the fixed points of the ramification
kernel because that kernel lies in the kernel of the cyclotomic character for `p ∈ S`
(`ramKernel_le_ker_cyclotomicCharacter`), and it is equivariant for the cyclotomic character
(`rootHom_smul`). `exists_dualEquiv` turns a perfect `ℤ/p^m`-valued pairing on a `G_{K,S}`-module
`V`, twisted by the cyclotomic character, into an equivariant isomorphism of `V` with its Cartier
dual `Hom(V, μ_N(K̄)^{ramKernel})`.
-/

noncomputable section

namespace SectionConjecture

open TauCeti

variable {K : Type} [Field K] {Kb : Type} [Field Kb] [Algebra K Kb]
  [IsAlgClosure K Kb] [CharZero Kb] {S : Set ℕ} {p : ℕ} [Fact p.Prime] (hpS : p ∈ S)
  {m N : ℕ} (hN : p ^ m ∣ N) {ζ : Kb} (hζ : IsPrimitiveRoot ζ (p ^ m))

include K in
/-- `K̄` has all `p ^ i`-th roots of unity. -/
private theorem hasEnoughRootsOfUnity_pow (i : ℕ) : HasEnoughRootsOfUnity Kb (p ^ i) := by
  have : IsAlgClosed Kb := IsAlgClosure.isAlgClosed K
  have : NeZero (p : Kb) := ⟨Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero⟩
  infer_instance

include hζ in
/-- **The cyclotomic character on powers of `ζ`**: `σ (ζ ^ a) = ζ ^ (χ(σ) a)`. -/
private theorem algEquiv_apply_pow_val (σ : Gal(Kb/K)) (a : ZMod (p ^ m)) :
    σ (ζ ^ a.val) =
      ζ ^ (PadicInt.toZModPow m ((cyclotomicCharacter Kb p σ.toRingEquiv : ℤ_[p]ˣ) : ℤ_[p]) *
        a).val := by
  have := hasEnoughRootsOfUnity_pow (K := K) (Kb := Kb) (p := p)
  have h1 : σ ζ = ζ ^ (PadicInt.toZModPow m
      ((cyclotomicCharacter Kb p σ.toRingEquiv : ℤ_[p]ˣ) : ℤ_[p])).val :=
    cyclotomicCharacter.spec p σ.toRingEquiv ζ hζ.pow_eq_one
  rw [map_pow, h1, ← pow_mul, ZMod.val_mul, ← pow_eq_pow_mod _ hζ.pow_eq_one]

omit [CharZero Kb] in
include hζ in
/-- `ζ ≠ 0`. -/
private theorem zeta_ne_zero : ζ ≠ 0 :=
  hζ.ne_zero (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)

omit [CharZero Kb] in
include hN in
/-- The powers of `ζ` are `N`-th roots of unity. -/
private theorem zeta_pow_mem (k : ℕ) : Units.mk0 ζ (zeta_ne_zero hζ) ^ k ∈ rootsOfUnity N Kb := by
  rw [mem_rootsOfUnity]
  obtain ⟨c, rfl⟩ := hN
  have hu : Units.mk0 ζ (zeta_ne_zero hζ) ^ (p ^ m) = 1 := Units.ext (by
    rw [Units.val_pow_eq_pow_val, Units.val_mk0, hζ.pow_eq_one, Units.val_one])
  rw [pow_right_comm, pow_mul, hu, one_pow, one_pow]

omit [CharZero Kb] in
/-- Elements of `Additive (rootsOfUnity N Kb)` with the same underlying element of `Kb` are
equal. -/
private theorem additive_rootsOfUnity_ext {x y : Additive (rootsOfUnity N Kb)}
    (h : (((Additive.toMul x : rootsOfUnity N Kb) : Kbˣ) : Kb) =
      ((Additive.toMul y : rootsOfUnity N Kb) : Kbˣ)) : x = y :=
  Additive.toMul.injective (Subtype.ext (Units.ext h))

/-- `a ↦ ζ ^ a`, into the `N`-th roots of unity. -/
private def rootHomAux : ZMod (p ^ m) →+ Additive (rootsOfUnity N Kb) where
  toFun a := Additive.ofMul ⟨Units.mk0 ζ (zeta_ne_zero hζ) ^ a.val, zeta_pow_mem hN hζ a.val⟩
  map_zero' := additive_rootsOfUnity_ext (by
    change ((Units.mk0 ζ (zeta_ne_zero hζ) ^ (0 : ZMod (p ^ m)).val : Kbˣ) : Kb) = 1
    rw [ZMod.val_zero, pow_zero, Units.val_one])
  map_add' a b := additive_rootsOfUnity_ext (by
    have : NeZero (p ^ m) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
    change ((Units.mk0 ζ (zeta_ne_zero hζ) ^ (a + b).val : Kbˣ) : Kb) =
      ((Units.mk0 ζ (zeta_ne_zero hζ) ^ a.val : Kbˣ) : Kb) *
        ((Units.mk0 ζ (zeta_ne_zero hζ) ^ b.val : Kbˣ) : Kb)
    simp only [Units.val_pow_eq_pow_val, Units.val_mk0]
    rw [ZMod.val_add, ← pow_eq_pow_mod _ hζ.pow_eq_one, pow_add])

/-- **The roots of unity `ζ ^ a`** for a primitive `p ^ m`-th root of unity `ζ` and
`p ^ m ∣ N`: the embedding `ℤ/p^m → μ_N(K̄)`, `a ↦ ζ ^ a`. Its values are fixed by the
ramification kernel, which lies in the kernel of the cyclotomic character for `p ∈ S`
(`ramKernel_le_ker_cyclotomicCharacter`). -/
def rootHom : ZMod (p ^ m) →+
    FixedPoints.addSubgroup (PartI.ramKernel K Kb S) (Additive (rootsOfUnity N Kb)) :=
  (rootHomAux hN hζ).codRestrict _ fun a => by
    rw [FixedPoints.mem_addSubgroup]
    rintro ⟨τ, hτ⟩
    have hχ : cyclotomicCharacter Kb p τ.toRingEquiv = 1 :=
      ramKernel_le_ker_cyclotomicCharacter K Kb p S hpS hτ
    rw [Subgroup.smul_def]
    refine additive_rootsOfUnity_ext ?_
    change τ ((Units.mk0 ζ (zeta_ne_zero hζ) ^ a.val : Kbˣ) : Kb) =
      ((Units.mk0 ζ (zeta_ne_zero hζ) ^ a.val : Kbˣ) : Kb)
    rw [Units.val_pow_eq_pow_val, Units.val_mk0, algEquiv_apply_pow_val hζ, hχ, Units.val_one,
      map_one, one_mul]

/-- The values of `rootHom`. -/
theorem rootHom_apply (a : ZMod (p ^ m)) :
    (((Additive.toMul (rootHom (K := K) hpS hN hζ a : Additive (rootsOfUnity N Kb)) :
      rootsOfUnity N Kb) : Kbˣ) : Kb) = ζ ^ a.val := by
  change ((Units.mk0 ζ (zeta_ne_zero hζ) ^ a.val : Kbˣ) : Kb) = _
  rw [Units.val_pow_eq_pow_val, Units.val_mk0]

/-- `rootHom` is injective. -/
theorem rootHom_injective : Function.Injective (rootHom (K := K) hpS hN hζ) := by
  intro a b h
  have : NeZero (p ^ m) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have h' : ζ ^ a.val = ζ ^ b.val := by
    rw [← rootHom_apply (K := K) hpS hN hζ a, ← rootHom_apply (K := K) hpS hN hζ b, h]
  exact ZMod.val_injective _ (hζ.pow_inj (ZMod.val_lt a) (ZMod.val_lt b) h')

/-- `rootHom` carries multiplication by `χ` to the Galois action on roots of unity. -/
theorem rootHom_smul (σ : Gal(Kb/K)) (a : ZMod (p ^ m)) :
    rootHom (K := K) hpS hN hζ
        (PadicInt.toZModPow m ((cyclotomicCharacter Kb p σ.toRingEquiv : ℤ_[p]ˣ) : ℤ_[p]) * a) =
      (Standard.galSMk S σ) • rootHom (K := K) hpS hN hζ a := by
  apply Subtype.ext
  apply additive_rootsOfUnity_ext
  change _ = σ (((Additive.toMul (rootHom (K := K) hpS hN hζ a : Additive (rootsOfUnity N Kb)) :
      rootsOfUnity N Kb) : Kbˣ) : Kb)
  rw [rootHom_apply, rootHom_apply, algEquiv_apply_pow_val hζ]

/-- **Duality from a perfect pairing**: a perfect `ℤ/p^m`-valued pairing `B` on a `G_{K,S}`-module
`V` killed by `p ^ m`, twisted by the cyclotomic character, identifies `V` equivariantly with its
dual `Hom(V, μ_N(K̄)^{ramKernel})`, by `w ↦ (v ↦ ζ ^ B(v, w))`. -/
theorem exists_dualEquiv {V : Type} [AddCommGroup V] [DistribMulAction (PartI.GalS K Kb S) V]
    (hV : ∀ v : V, p ^ m • v = 0) (B : V →+ V →+ ZMod (p ^ m))
    (hB : ∀ (σ : Gal(Kb/K)) (v w : V), B (Standard.galSMk S σ • v) (Standard.galSMk S σ • w) =
      PadicInt.toZModPow m ((cyclotomicCharacter Kb p σ.toRingEquiv : ℤ_[p]ˣ) : ℤ_[p]) * B v w)
    (hperf : ∀ f : V →+ ZMod (p ^ m), ∃! w, ∀ v, B v w = f v) :
    ∃ Φ : V ≃+ InternalHom (PartI.GalS K Kb S) V
        (FixedPoints.addSubgroup (PartI.ramKernel K Kb S) (Additive (rootsOfUnity N Kb))),
      (∀ (g : PartI.GalS K Kb S) (w : V), Φ (g • w) = g • Φ w) ∧
      ∀ v w, (Φ w).toAddMonoidHom v = rootHom hpS hN hζ (B v w) := by
  let F : V →+ InternalHom (PartI.GalS K Kb S) V
      (FixedPoints.addSubgroup (PartI.ramKernel K Kb S) (Additive (rootsOfUnity N Kb))) :=
    { toFun := fun w => InternalHom.of _ ((rootHom (K := K) hpS hN hζ).comp (B.flip w))
      map_zero' := InternalHom.ext (AddMonoidHom.ext fun v => by
        show rootHom (K := K) hpS hN hζ (B v 0) = 0
        rw [map_zero, map_zero])
      map_add' := fun w w' => InternalHom.ext (AddMonoidHom.ext fun v => by
        show rootHom (K := K) hpS hN hζ (B v (w + w')) =
          rootHom (K := K) hpS hN hζ (B v w) + rootHom (K := K) hpS hN hζ (B v w')
        rw [map_add, map_add]) }
  have hF : ∀ v w, (F w).toAddMonoidHom v = rootHom (K := K) hpS hN hζ (B v w) := fun _ _ => rfl
  have hinj : Function.Injective F := by
    intro w w' h
    have h' : ∀ v, B v w' = B v w := fun v =>
      rootHom_injective (K := K) hpS hN hζ (by rw [← hF, ← hF, h])
    exact (hperf (B.flip w)).unique (fun v => rfl) h'
  have hsurj : Function.Surjective F := by
    intro φ
    have hmem : ∀ v, φ.toAddMonoidHom v ∈ (rootHom (K := K) hpS hN hζ).range := by
      intro v
      have h0 : p ^ m • φ.toAddMonoidHom v = 0 := by rw [← map_nsmul, hV, map_zero]
      have h1 : (Additive.toMul (φ.toAddMonoidHom v : Additive (rootsOfUnity N Kb))) ^ (p ^ m) =
          1 := by
        rw [← toMul_nsmul, ← AddSubmonoidClass.coe_nsmul, h0]
        rfl
      have hx : (((Additive.toMul (φ.toAddMonoidHom v : Additive (rootsOfUnity N Kb)) :
          rootsOfUnity N Kb) : Kbˣ) : Kb) ^ (p ^ m) = 1 := by
        rw [← Units.val_pow_eq_pow_val, ← SubmonoidClass.coe_pow, h1]
        rfl
      have : NeZero (p ^ m) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
      obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one hx
      refine ⟨(i : ZMod (p ^ m)), Subtype.ext (additive_rootsOfUnity_ext ?_)⟩
      rw [rootHom_apply, ZMod.val_natCast, ← pow_eq_pow_mod _ hζ.pow_eq_one, hi]
    let f : V →+ ZMod (p ^ m) :=
      (AddMonoidHom.ofInjective (rootHom_injective (K := K) hpS hN hζ)).symm.toAddMonoidHom.comp
        (φ.toAddMonoidHom.codRestrict _ hmem)
    have hf : ∀ v, rootHom (K := K) hpS hN hζ (f v) = φ.toAddMonoidHom v := fun v =>
      AddMonoidHom.apply_ofInjective_symm (rootHom_injective (K := K) hpS hN hζ) _
    obtain ⟨w, hw, -⟩ := hperf f
    exact ⟨w, InternalHom.ext (AddMonoidHom.ext fun v => by rw [hF, hw, hf])⟩
  refine ⟨AddEquiv.ofBijective F ⟨hinj, hsurj⟩, fun g w => ?_, fun v w => rfl⟩
  change F (g • w) = g • F w
  obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective g
  refine InternalHom.ext (AddMonoidHom.ext fun v => ?_)
  rw [InternalHom.toAddMonoidHom_smul, homAction_apply, hF, hF]
  have hσ : Standard.galSMk S σ = (σ : PartI.GalS K Kb S) := rfl
  have h := hB σ ((σ : PartI.GalS K Kb S)⁻¹ • v) w
  rw [hσ, smul_inv_smul] at h
  rw [h, rootHom_smul]
  rfl

end SectionConjecture
