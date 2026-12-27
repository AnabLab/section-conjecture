import SectionConjecture.Standard.GlobalEulerProduct
import SectionConjecture.Standard.SIdeles

/-!
# Evaluation on the Cartier dual

For a finite module `M` killed by `n` and a module `N` isomorphic as an abelian group to
`μ_n`, evaluation identifies `M` with `Hom(Hom(M, N), N)`. If `N` is the `n`-torsion of a
larger module `B`, we can replace the outer target by `B`. In the global case of
Milne, *Arithmetic Duality Theorems*, Chapter I, Lemma 4.12, `B` is the group of
`S`-units and all the prime factors of `n` belong to `S`.
-/

namespace SectionConjecture.Standard

open CategoryTheory PartI TauCeti TauCeti.ContCohomology

section Bidual

variable (G : Type) [Group G] (M N : Type) [AddCommGroup M] [AddCommGroup N]
  [DistribMulAction G M] [DistribMulAction G N]

/-- The equivariant map to the double dual, sending `m` to evaluation at `m`. -/
def cartierBidual : M →+[G] InternalHom G (InternalHom G M N) N where
  toFun m := InternalHom.of G ((InternalHom.evalPairing G).flip m)
  map_zero' := by rw [map_zero, InternalHom.of_zero]
  map_add' m m' := by rw [map_add, InternalHom.of_add]
  map_smul' g m := by
    refine InternalHom.ext (AddMonoidHom.ext fun φ ↦ ?_)
    change φ.toAddMonoidHom (g • m) = g • (g⁻¹ • φ).toAddMonoidHom m
    simp

variable {G M N} {F : Type} [Field F] [CharZero F] [IsAlgClosed F] {n : ℕ}

/-- Evaluation on characters with values in `μ_n` is bijective for finite modules killed by
`n`. The identification of the target with roots of unity need only be additive. -/
theorem bijective_cartierBidual [Finite M] (e : N ≃+ Additive (rootsOfUnity n F))
    (hM : ∀ m : M, n • m = 0) : Function.Bijective (cartierBidual G M N) := by
  have hcard := card_internalHom_of_addEquiv (G := G) e hM
  have : Finite (InternalHom G M N) := Nat.finite_of_card_ne_zero (hcard.trans_ne Nat.card_pos.ne')
  have hD : ∀ φ : InternalHom G M N, n • φ = 0 :=
    InternalHom.nsmul_eq_zero_of_domain hM
  have hcard' := card_internalHom_of_addEquiv (G := G) e hD
  have : Finite (InternalHom G (InternalHom G M N) N) :=
    Nat.finite_of_card_ne_zero (hcard'.trans_ne Nat.card_pos.ne')
  refine (Nat.bijective_iff_injective_and_card _).mpr ⟨?_, (hcard'.trans hcard).symm⟩
  intro x y h
  -- Characters separate points, and every character takes values in the n-th roots of unity.
  have hexp : Monoid.exponent (Multiplicative M) ≠ 0 := Monoid.exponent_ne_zero_of_finite
  have : NeZero (Monoid.exponent (Multiplicative M) : F) := ⟨Nat.cast_ne_zero.mpr hexp⟩
  change Multiplicative.ofAdd x = Multiplicative.ofAdd y
  refine (CommGroup.forall_apply_eq_apply_iff (Multiplicative M) (M := F)).mp fun χ ↦ ?_
  let χ' : Multiplicative M →* rootsOfUnity n F := χ.codRestrict _ fun m ↦ by
    rw [mem_rootsOfUnity, ← map_pow]
    convert map_one χ
    exact hM m.toAdd
  let φ := InternalHom.of G (e.symm.toAddMonoidHom.comp (AddMonoidHom.toMultiplicativeLeft.symm χ'))
  have he := congrArg (fun ψ ↦ (InternalHom.evalPairing G ψ) φ) h
  change e.symm (Additive.ofMul (χ' _)) = e.symm (Additive.ofMul (χ' _)) at he
  exact congrArg Subtype.val (Additive.ofMul.injective (e.symm.injective he))

end Bidual

section Units

variable (K Kb : Type) [Field K] [Field Kb] [Algebra K Kb] (S : Finset ℕ) {n : ℕ}

/-- The inclusion of the roots of unity into the `S`-units in the algebraic closure. -/
def rootsToSUnits (hn : n ≠ 0) : RootsCoeff Kb n →+[Gal(Kb/K)] SUnitCoeff Kb S where
  toFun z := Additive.ofMul (⟨z.toMul.val, by
    have hint (w : rootsOfUnity n Kb) : IsIntegral ℤ ((w : Kbˣ) : Kb) := by
      apply IsIntegral.of_pow (Nat.pos_of_ne_zero hn)
      rw [← Units.val_pow_eq_pow_val, (mem_rootsOfUnity _ _).mp w.2, Units.val_one]
      exact isIntegral_one
    exact ⟨0, by rw [pow_zero, one_mul]; exact hint z.toMul,
      by rw [pow_zero, one_mul]; exact hint z.toMul⁻¹⟩⟩ : sUnits Kb S)
  map_zero' := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

set_option hygiene false in
local notation "μS" => FixedPoints.addSubgroup (ramKernel K Kb S) (RootsCoeff Kb n)
set_option hygiene false in
local notation "ES" => FixedPoints.addSubgroup (ramKernel K Kb S) (SUnitCoeff Kb S)

variable [IsAlgClosure K Kb]

/-- Evaluation on the Cartier dual with values in the `S`-units of `K_S`. -/
noncomputable def cartierEvalUnits (M : Type) [AddCommGroup M] [DistribMulAction (GalS K Kb S) M]
    (hn : n ≠ 0) :
    M →+[GalS K Kb S] InternalHom (GalS K Kb S) (InternalHom (GalS K Kb S) M μS) ES :=
  (InternalHom.postcomp _ (fixedPointsMap (rootsToSUnits K Kb S hn))).comp
    (cartierBidual _ M μS)

/-- Evaluation identifies `M` with `Hom(M^D, E_S)` when `M` is killed by `n` supported on `S`. -/
theorem bijective_cartierEvalUnits [CharZero Kb] (M : Type) [AddCommGroup M]
    [DistribMulAction (GalS K Kb S) M] [Finite M] (hn : n ≠ 0)
    (hS : ∀ q : ℕ, q.Prime → q ∣ n → q ∈ S) (hM : ∀ m : M, n • m = 0) :
    Function.Bijective (cartierEvalUnits K Kb S M hn) := by
  have : IsAlgClosed Kb := IsAlgClosure.isAlgClosed K
  have htop := fixedPoints_ramKernel_rootsOfUnity_eq_top K Kb (S : Set ℕ) hn hS
  let e : μS ≃+ RootsCoeff Kb n := by
    rw [htop]
    exact AddSubgroup.topEquiv
  have hi : Function.Injective (rootsToSUnits K Kb S hn) := by
    intro x y h
    exact Additive.toMul.injective (Subtype.ext
      (congrArg (fun z : SUnitCoeff Kb S ↦ (Additive.toMul z : sUnits Kb S).val) h))
  -- Since n kills the dual, every homomorphism from it to E_S lands in μ_n.
  have hpost : Function.Bijective (InternalHom.postcomp (GalS K Kb S)
      (fixedPointsMap (N := ramKernel K Kb S) (rootsToSUnits K Kb S hn))
      (M := InternalHom (GalS K Kb S) M μS)) := by
    refine InternalHom.postcomp_bijective_of_forall_nsmul_eq_zero (fixedPointsMap_injective hi)
      (InternalHom.nsmul_eq_zero_of_domain hM) ?_
    intro z hz
    let u := (Additive.toMul z.val : sUnits Kb S)
    have hu : u.val ∈ rootsOfUnity n Kb := by
      rw [mem_rootsOfUnity]
      exact congrArg (fun y : ES ↦ (Additive.toMul y.val : sUnits Kb S).val) hz
    refine ⟨⟨Additive.ofMul (⟨u.val, hu⟩ : rootsOfUnity n Kb), ?_⟩, rfl⟩
    rw [htop]
    trivial
  exact hpost.comp (bijective_cartierBidual (G := GalS K Kb S) e hM)

variable [CharZero Kb] (M : Type) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction (GalS K Kb S) M] [Finite M]

set_option hygiene false in
local notation "MD" => InternalHom (GalS K Kb S) M
  (FixedPoints.addSubgroup (ramKernel K Kb S) (RootsCoeff Kb (Nat.card M)))

/-- Evaluation as an isomorphism `M ≅ Hom(M^D, E_S)` of coefficient objects. -/
noncomputable def cartierEvalUnitsIso
    (hS : ∀ q : ℕ, q.Prime → q ∣ Nat.card M → q ∈ S) :
    ofDiscreteModule ℤ (GalS K Kb S) M ≅
      ofDiscreteModule ℤ (GalS K Kb S) (InternalHom (GalS K Kb S) MD ES) :=
  let f := cartierEvalUnits K Kb S M (n := Nat.card M) Nat.card_pos.ne'
  let e := AddEquiv.ofBijective f
    (bijective_cartierEvalUnits K Kb S M Nat.card_pos.ne' hS fun _ ↦ card_nsmul_eq_zero')
  ofDiscreteModuleIso e.toIntLinearEquiv fun g x ↦ map_smul f g x

/-- In every degree, the inverse of the map on cohomology induced by evaluation. -/
noncomputable def cartierUnitsCohomologyEquiv
    (hS : ∀ q : ℕ, q.Prime → q ∣ Nat.card M → q ∈ S) (r : ℕ) :
    continuousCohomology r
      (ofDiscreteModule ℤ (GalS K Kb S) (InternalHom (GalS K Kb S) MD ES)) ≃+
      continuousCohomology r (ofDiscreteModule ℤ (GalS K Kb S) M) :=
  ((ContinuousCohomology.continuousCohomologyFunctor ℤ (GalS K Kb S) r).mapIso
    (cartierEvalUnitsIso K Kb S M hS)).symm.toContinuousLinearEquiv.toLinearEquiv.toAddEquiv

end Units

end SectionConjecture.Standard
