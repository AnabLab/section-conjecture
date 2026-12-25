import SectionConjecture.Ported.TauCeti.ClassFieldTheory.Local.DualityFiniteModule
import SectionConjecture.Standard.CycloLevels
import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Naturality
import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.RestrictScalars

/-!
# Local Tate duality for finite modules, in the form of `Standard/TateDuality.lean`

Let `L` be a nonarchimedean local field of characteristic zero, `G_L = Field.absoluteGaloisGroup L`
and `β : M × M' → μ_n` an equivariant pairing of finite smooth discrete `G_L`-modules which is
nondegenerate on both sides. A class of `H¹(G_L, M)` whose cup product with every class of
`H¹(G_L, M')` has invariant zero is zero
(`SectionConjecture.Standard.eq_zero_of_forall_inv_cup_eq_zero_of_finite`).

The proof reads both cohomology groups and the cup product in explicit cochains, moves them along
the restriction isomorphism `G_L ≅ Gal(Lˢ/L)` and the inclusion `μ_n(L̄) ≅ μ_n(Lˢ)`, and applies
Tate's duality theorem `TauCeti.ClassFieldTheory.dualityMap1_kummerCoeff_bijective`, ported from
TauCeti. The pairing `β` identifies `M'` with `Hom(M, μ_n)`: it is injective by nondegeneracy, and
`M`, `M'` and `Hom(M, μ_n)` have the same order since `μ_n` is cyclic of order `n` and both modules
are killed by `n`.

## Main results

* `SectionConjecture.Standard.pairingToInternalHom_bijective`: such a pairing identifies `M'` with
  `Hom(M, μ_n)`.
* `SectionConjecture.Standard.eq_zero_of_forall_explicitCup11_eq_zero`: the abstract form, over a
  topological group whose duality map `α₁` is injective.
* `SectionConjecture.Standard.eq_zero_of_forall_inv_cup_eq_zero_of_finite`: the statement over
  `G_L`.

## References

* J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., Corollary I.2.3.
* J.-P. Serre, *Galois Cohomology*, II.5.2, Theorem 2.
-/

open TauCeti TauCeti.ClassFieldTheory TauCeti.ContCohomology CategoryTheory

namespace SectionConjecture.Standard

noncomputable section

section Abstract

variable {Γ : Type} [Group Γ] {A : Type} [AddCommGroup A] [DistribMulAction Γ A]
  {B : Type} [AddCommGroup B] [DistribMulAction Γ B] {N : Type} [AddCommGroup N]
  [DistribMulAction Γ N]

/-- A pairing `μ : A × B → N`, read as the map `B → Hom(A, N)`, `b ↦ μ (-) b`. It is equivariant
for the conjugation action on the internal hom when `μ` is. -/
def pairingToInternalHom (μ : A →+ B →+ N)
    (hequiv : ∀ (g : Γ) (a : A) (b : B), μ (g • a) (g • b) = g • μ a b) :
    B →+[Γ] InternalHom Γ A N where
  toFun b := InternalHom.of Γ (μ.flip b)
  map_zero' := by
    ext a
    simp [InternalHom.toAddMonoidHom_zero]
  map_add' b b' := by
    ext a
    simp [InternalHom.toAddMonoidHom_add]
  map_smul' g b := by
    ext a
    rw [MonoidHom.id_apply, InternalHom.smul_of, homAction_apply, AddMonoidHom.flip_apply,
      AddMonoidHom.flip_apply, ← hequiv, smul_inv_smul]

/-- `pairingToInternalHom` evaluates the pairing. -/
theorem pairingToInternalHom_apply (μ : A →+ B →+ N)
    (hequiv : ∀ (g : Γ) (a : A) (b : B), μ (g • a) (g • b) = g • μ a b) (a : A) (b : B) :
    (pairingToInternalHom μ hequiv b).toAddMonoidHom a = μ a b :=
  rfl

/-- Both modules of a pairing `μ : A × B → N ≅ ℤ/n` nondegenerate on both sides are killed by
`n`. -/
theorem nsmul_eq_zero_of_pairing {n : ℕ} (e : N ≃+ ZMod n) (μ : A →+ B →+ N)
    (hl : ∀ a, (∀ b, μ a b = 0) → a = 0) (hr : ∀ b, (∀ a, μ a b = 0) → b = 0) :
    (∀ a : A, n • a = 0) ∧ ∀ b : B, n • b = 0 := by
  have hN (z : N) : n • z = 0 :=
    e.injective (by rw [map_nsmul, map_zero, nsmul_eq_mul, ZMod.natCast_self, zero_mul])
  exact ⟨fun a ↦ hl _ fun b ↦ by rw [map_nsmul, AddMonoidHom.nsmul_apply, hN],
    fun b ↦ hr _ fun a ↦ by rw [map_nsmul, hN]⟩

/-- A pairing `μ : A × B → N ≅ ℤ/n` of finite modules, nondegenerate on both sides, identifies `B`
with `Hom(A, N)`: `pairingToInternalHom` is injective by nondegeneracy, and bijective by
counting. -/
theorem pairingToInternalHom_bijective [Finite A] [Finite B] {n : ℕ} [NeZero n]
    (e : N ≃+ ZMod n) (μ : A →+ B →+ N)
    (hequiv : ∀ (g : Γ) (a : A) (b : B), μ (g • a) (g • b) = g • μ a b)
    (hl : ∀ a, (∀ b, μ a b = 0) → a = 0) (hr : ∀ b, (∀ a, μ a b = 0) → b = 0) :
    Function.Bijective (pairingToInternalHom μ hequiv) := by
  obtain ⟨hA, hB⟩ := nsmul_eq_zero_of_pairing e μ hl hr
  have : Finite N := Finite.of_equiv _ e.symm.toEquiv
  have : Finite (B →+ N) :=
    Finite.of_injective (fun f : B →+ N ↦ (f : B → N)) DFunLike.coe_injective
  let φ := pairingToInternalHom μ hequiv
  have hφinj : Function.Injective φ := (injective_iff_map_eq_zero φ).2 fun b hb ↦
    hr b fun a ↦ by
      rw [← pairingToInternalHom_apply μ hequiv, show φ b = 0 from hb,
        InternalHom.toAddMonoidHom_zero, AddMonoidHom.zero_apply]
  have hcardHom : Nat.card (InternalHom Γ A N) = Nat.card A :=
    (Nat.card_congr ⟨InternalHom.toAddMonoidHom, InternalHom.of Γ, fun _ ↦ rfl,
      fun _ ↦ rfl⟩).trans (natCard_addMonoidHom_of_addEquiv_zmod e hA)
  have hAB : Nat.card A ≤ Nat.card B := by
    rw [← natCard_addMonoidHom_of_addEquiv_zmod e hB]
    exact Nat.card_le_card_of_injective μ ((injective_iff_map_eq_zero μ).2 fun a ha ↦
      hl a fun b ↦ by rw [ha, AddMonoidHom.zero_apply])
  exact hφinj.bijective_of_nat_card_le (by rw [hcardHom]; exact hAB)

variable [TopologicalSpace Γ] [IsTopologicalGroup Γ] [TopologicalSpace A] [DiscreteTopology A]
  [ContinuousSMul Γ A] [Finite A] [TopologicalSpace B] [DiscreteTopology B] [ContinuousSMul Γ B]
  [Finite B] [TopologicalSpace N] [DiscreteTopology N] [ContinuousSMul Γ N]

/-- **The abstract duality argument.** Let `μ : A × B → N` be an equivariant pairing of finite
discrete `Γ`-modules into a discrete module `N ≅ ℤ/n`, nondegenerate on both sides. If Tate's
duality map `α₁ : H¹(Γ, A) → Hom(H¹(Γ, Hom(A, N)), H²(Γ, N))` is injective as soon as `A` is
killed by `n`, then a class of `H¹(Γ, A)` whose cup product along `μ` with every class of
`H¹(Γ, B)` vanishes is zero. The pairing identifies `B` with `Hom(A, N)`, by counting. -/
theorem eq_zero_of_forall_explicitCup11_eq_zero {n : ℕ} [NeZero n] (e : N ≃+ ZMod n)
    (μ : A →+ B →+ N) (hequiv : ∀ (g : Γ) (a : A) (b : B), μ (g • a) (g • b) = g • μ a b)
    (hl : ∀ a, (∀ b, μ a b = 0) → a = 0) (hr : ∀ b, (∀ a, μ a b = 0) → b = 0)
    (hd : (∀ a : A, n • a = 0) → Function.Injective (dualityMap1 Γ A N)) (x : H1 Γ A)
    (hx : ∀ y : H1 Γ B,
      explicitCup11 Γ A B N μ continuous_of_discreteTopology hequiv x y = 0) : x = 0 := by
  obtain ⟨hA, -⟩ := nsmul_eq_zero_of_pairing e μ hl hr
  let φ := pairingToInternalHom μ hequiv
  have hφ : Function.Bijective φ := pairingToInternalHom_bijective e μ hequiv hl hr
  -- the cup product along `μ` is `α₁` composed with `φ_*`
  have hcup (y : H1 Γ B) :
      explicitCup11 Γ A B N μ continuous_of_discreteTopology hequiv x y =
        dualityMap1 Γ A N x (explicitCoeff1 Γ B φ continuous_of_discreteTopology y) := by
    have h := explicitCoeff2_explicitCup11 Γ A B N A (InternalHom Γ A N) N μ
      continuous_of_discreteTopology hequiv (InternalHom.evalPairing Γ).flip
      continuous_of_discreteTopology (InternalHom.evalPairing_flip_equivariant (G := Γ))
      (DistribMulActionHom.id Γ) φ (DistribMulActionHom.id Γ) continuous_id
      continuous_of_discreteTopology continuous_id (fun _ _ ↦ rfl) x y
    rw [explicitCoeff2_id, explicitCoeff1_id, AddMonoidHom.id_apply, AddMonoidHom.id_apply] at h
    exact h
  refine (injective_iff_map_eq_zero _).1 (hd hA) x (AddMonoidHom.ext fun F ↦ ?_)
  obtain ⟨y, rfl⟩ := (explicitCoeff1_bijective Γ B hφ).2 F
  rw [← hcup, hx, AddMonoidHom.zero_apply]

end Abstract

section Local

variable {L : Type} [Field L] {n : ℕ} [NeZero (n : L)]

attribute [local instance] TopRep.distribMulAction

/-- The inclusion `μ_n(L̄) → μ_n(Lˢ)` of the roots of unity of an algebraic closure into those of
the separable closure, for `n ≠ 0` in `L`. -/
def muCoeffToKummerCoeff : (muRep L n).V →+ KummerCoeff L n where
  toFun ζ :=
    let ξ : rootsOfUnity n (AlgebraicClosure L) := Additive.toMul (show MuCoeff L n from ζ)
    Additive.ofMul ⟨muToUnitsHom L n ξ, (mem_rootsOfUnity n _).2 (by
      have hξ : ξ ^ n = 1 := Subtype.ext ((mem_rootsOfUnity n _).mp ξ.2)
      rw [← map_pow, hξ, map_one])⟩
  map_zero' := Additive.toMul.injective (Subtype.ext (map_one (muToUnitsHom L n)))
  map_add' _ _ := Additive.toMul.injective (Subtype.ext (map_mul (muToUnitsHom L n) _ _))

/-- `muCoeffToKummerCoeff` is the inclusion `μ_n ⊆ (Lˢ)ˣ`, followed by `kummerCoeffIncl`. -/
theorem kummerCoeffIncl_muCoeffToKummerCoeff (ζ : (muRep L n).V) :
    kummerCoeffIncl L n (muCoeffToKummerCoeff ζ) =
      (unitsCoeffEquivUnitsRep L).symm ((muToUnits L n).hom ζ) :=
  rfl

/-- `muCoeffToKummerCoeff` is equivariant along the restriction isomorphism `G_L ≅ Gal(Lˢ/L)`. -/
theorem muCoeffToKummerCoeff_smul (σ : Field.absoluteGaloisGroup L) (γ : AbsoluteGaloisGroup L)
    (hσ : absoluteGaloisGroupRestrictEquiv L σ = γ) (ζ : (muRep L n).V) :
    muCoeffToKummerCoeff (σ • ζ) = γ • muCoeffToKummerCoeff ζ := by
  refine kummerCoeffIncl_injective L n ?_
  have h := unitsCoeffEquivUnitsRep_smul L σ
    ((unitsCoeffEquivUnitsRep L).symm ((muToUnits L n).hom ζ))
  rw [AddEquiv.apply_symm_apply, hσ] at h
  rw [kummerCoeffIncl_equivariant, kummerCoeffIncl_muCoeffToKummerCoeff,
    kummerCoeffIncl_muCoeffToKummerCoeff, muToUnits_smul, TopRep.distribMulAction_smul, ← h,
    AddEquiv.symm_apply_apply]

variable [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]

-- Matching the instances of the two absolute Galois groups exceeds the default heartbeat budget.
set_option maxHeartbeats 400000 in
/-- **Local Tate duality for finite modules**, in the form of `Standard/TateDuality.lean`: for
finite smooth discrete `G_L`-modules `M`, `M'` and an equivariant pairing `β : M × M' → μ_n`
nondegenerate on both sides, a class of `H¹(G_L, M)` whose cup product with every class of
`H¹(G_L, M')` has invariant zero is zero. -/
theorem eq_zero_of_forall_inv_cup_eq_zero_of_finite
    {M M' : TopRep ℤ (Field.absoluteGaloisGroup L)} (hM : IsSmoothDiscrete ℤ M)
    (hM' : IsSmoothDiscrete ℤ M') [Finite M] [Finite M'] (β : TopPairing M M' (muRep L n))
    (hl : ∀ a, (∀ b, β.bil a b = 0) → a = 0) (hr : ∀ b, (∀ a, β.bil a b = 0) → b = 0)
    (x : continuousCohomology 1 M) (hx : ∀ y, inv L n (β.cup 1 1 x y) = 0) : x = 0 := by
  have := hM.discreteTopology
  have := hM.continuousSMul
  have := hM'.discreteTopology
  have := hM'.continuousSMul
  have hn : IsUnit (n : L) := (NeZero.ne (n : L)).isUnit
  have : NeZero n := NeZero.of_neZero_natCast L
  let ψ : AbsoluteGaloisGroup L ≃ₜ* Field.absoluteGaloisGroup L :=
    (absoluteGaloisGroupRestrictEquiv L).symm
  let φ : AbsoluteGaloisGroup L →ₜ* Field.absoluteGaloisGroup L := ψ
  have hφ (γ : AbsoluteGaloisGroup L) : absoluteGaloisGroupRestrictEquiv L (φ γ) = γ :=
    (absoluteGaloisGroupRestrictEquiv L).apply_symm_apply γ
  -- the pairing as a biadditive map on the carriers
  let μ : M.V →+ M'.V →+ (muRep L n).V :=
    AddMonoidHom.mk' (fun a ↦ (β.bil a).toAddMonoidHom) fun a a' ↦ by
      ext b
      simp
  have hμ (a : M.V) (b : M'.V) : μ a b = β.bil a b := rfl
  have hequiv := β.equivariant_of_eq μ hμ
  -- the class `x` and the cup product in explicit cochains
  obtain ⟨x, rfl⟩ := M.explicitH1AddEquivContinuousCohomologyOfDiscrete.surjective x
  have hx' (y : H1 (Field.absoluteGaloisGroup L) M'.V) :
      explicitCup11 _ M.V M'.V (muRep L n).V μ continuous_of_discreteTopology hequiv x y = 0 := by
    have h := hx (M'.explicitH1AddEquivContinuousCohomologyOfDiscrete y)
    have h0 : inv L n 0 = 0 := by
      have := inv_add (K := L) (n := n) 0 0
      rwa [add_zero, left_eq_add] at this
    rw [β.cup_one_one_explicitH1AddEquivContinuousCohomologyOfDiscrete μ hμ, ← h0] at h
    exact (muRep L n).explicitH2AddEquivContinuousCohomologyOfDiscrete.map_eq_zero_iff.1
      (inv_mu_injective L n h)
  rw [EmbeddingLike.map_eq_zero_iff]
  -- the modules over `Gal(Lˢ/L)`, through `φ : Gal(Lˢ/L) ≃ G_L`
  let : DistribMulAction (AbsoluteGaloisGroup L) M.V := DistribMulAction.compHom _ φ.toMonoidHom
  let : DistribMulAction (AbsoluteGaloisGroup L) M'.V := DistribMulAction.compHom _ φ.toMonoidHom
  have : ContinuousSMul (AbsoluteGaloisGroup L) M.V := ⟨by
    change Continuous fun p : AbsoluteGaloisGroup L × M.V ↦ φ p.1 • p.2
    exact (continuous_smul (M := Field.absoluteGaloisGroup L)).comp
      ((φ.continuous.comp continuous_fst).prodMk continuous_snd)⟩
  have : ContinuousSMul (AbsoluteGaloisGroup L) M'.V := ⟨by
    change Continuous fun p : AbsoluteGaloisGroup L × M'.V ↦ φ p.1 • p.2
    exact (continuous_smul (M := Field.absoluteGaloisGroup L)).comp
      ((φ.continuous.comp continuous_fst).prodMk continuous_snd)⟩
  -- pullback along `ψ` is a bijection on explicit `H¹`
  let fA := explicitMap1 _ M.V _ M.V φ (AddEquiv.refl M.V).toAddMonoidHom
    continuous_of_discreteTopology fun _ _ ↦ rfl
  let fB := explicitMap1 _ M'.V _ M'.V φ (AddEquiv.refl M'.V).toAddMonoidHom
    continuous_of_discreteTopology fun _ _ ↦ rfl
  have hfA : Function.Injective fA :=
    (explicitMap1Equiv _ M.V _ M.V ψ (AddEquiv.refl _) continuous_of_discreteTopology
      continuous_of_discreteTopology fun _ _ ↦ rfl).injective
  have hfB : Function.Surjective fB :=
    (explicitMap1Equiv _ M'.V _ M'.V ψ (AddEquiv.refl _) continuous_of_discreteTopology
      continuous_of_discreteTopology fun _ _ ↦ rfl).surjective
  let μ' : M.V →+ M'.V →+ KummerCoeff L n :=
    (AddMonoidHom.compHom (muCoeffToKummerCoeff (L := L) (n := n))).comp μ
  have hμ' (a : M.V) (b : M'.V) : μ' a b = muCoeffToKummerCoeff (μ a b) := rfl
  have hequiv' (γ : AbsoluteGaloisGroup L) (a : M.V) (b : M'.V) :
      μ' (γ • a) (γ • b) = γ • μ' a b := by
    rw [hμ', hμ']
    exact (congrArg muCoeffToKummerCoeff (hequiv (φ γ) a b)).trans
      (muCoeffToKummerCoeff_smul (φ γ) γ (hφ γ) (μ a b))
  have hmuinj : Function.Injective (muCoeffToKummerCoeff (L := L) (n := n)) := fun ζ ζ' h ↦
    (muToUnits_injective L n) (congrArg (fun z ↦ unitsCoeffEquivUnitsRep L (kummerCoeffIncl L n z))
      h)
  have hl' (a : M.V) (ha : ∀ b, μ' a b = 0) : a = 0 :=
    hl a fun b ↦ hmuinj (((hμ' a b).symm.trans (ha b)).trans (map_zero _).symm)
  have hr' (b : M'.V) (hb : ∀ a, μ' a b = 0) : b = 0 :=
    hr b fun a ↦ hmuinj (((hμ' a b).symm.trans (hb a)).trans (map_zero _).symm)
  have hd (hA : ∀ a : M.V, n • a = 0) :
      Function.Injective (dualityMap1 (AbsoluteGaloisGroup L) M.V (KummerCoeff L n)) :=
    (dualityMap1_kummerCoeff_bijective hn M.V hA).injective
  have key := eq_zero_of_forall_explicitCup11_eq_zero (Γ := AbsoluteGaloisGroup L) (A := M.V)
    (B := M'.V) (kummerCoeffAddEquivZMod hn) μ' hequiv' hl' hr'
  refine hfA ((key hd (fA x) fun y ↦ ?_).trans (map_zero fA).symm)
  obtain ⟨y, rfl⟩ := hfB y
  have h := explicitMap2_explicitCup11 _ M.V M'.V (muRep L n).V μ continuous_of_discreteTopology
    hequiv _ M.V M'.V (KummerCoeff L n) μ' continuous_of_discreteTopology hequiv' φ
    (AddEquiv.refl M.V).toAddMonoidHom (AddEquiv.refl M'.V).toAddMonoidHom
    muCoeffToKummerCoeff continuous_of_discreteTopology continuous_of_discreteTopology
    continuous_of_discreteTopology (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun γ ζ ↦ muCoeffToKummerCoeff_smul (φ γ) γ (hφ γ) ζ) (fun _ _ ↦ rfl) x y
  rw [hx' y, map_zero] at h
  exact h.symm

end Local

end

end SectionConjecture.Standard
