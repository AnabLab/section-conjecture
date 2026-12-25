import SectionConjecture.Standard.FiniteLocalDualityOne
import SectionConjecture.Standard.TateModuleH2
import SectionConjecture.Standard.LocalInvariant
import OAI.NumberTheory.ShaAV.Statement.Points
import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Graded
import TauCeti.RepresentationTheory.Homological.ContCohomology.SmoothDiscrete

/-!
# Finite local duality in degree two, and the Weil pairing at `p`-power levels

The two inputs of `exists_dual_finite_tate_H2` (`Standard/FiniteTateDuality.lean`):

* `nonempty_continuousCohomology_two_addEquiv`: local Tate duality for finite modules in degree
  two, `H²(G_L, M) ≅ H⁰(G_L, M')^*` for finite discrete `G_L`-modules `M`, `M'` in perfect
  duality into `μ_n` (J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., I, Corollary 2.3).
* `exists_dual_topPairing_levelZ`: the Weil pairings `A[p^n] × Aᵛ[p^n] → μ_{p^n}` of an abelian
  variety and its dual over a field of characteristic zero (J. S. Milne, *Abelian Varieties*,
  course notes, I, §13).

Galois descent identifies `H⁰(G_L, A[p^n](L̄))` with `A(L)[p^n]`
(`nonempty_continuousCohomology_zero_levelZ_addEquiv`).
-/

open TauCeti SAV CategoryTheory ContCohomology

noncomputable section

namespace SectionConjecture.Standard

section DegreeTwo

variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] {A : Type}
  [AddCommGroup A] [DistribMulAction Γ A] [TopologicalSpace A] [DiscreteTopology A]
  [ContinuousSMul Γ A] [Finite A] {B : Type} [AddCommGroup B] [DistribMulAction Γ B] [Finite B]
  {N : Type} [AddCommGroup N] [DistribMulAction Γ N] [TopologicalSpace N] [DiscreteTopology N]
  [ContinuousSMul Γ N]

/-- **The abstract duality argument in degree two.** Let `μ : A × B → N` be an equivariant pairing
of finite `Γ`-modules into a discrete module `N ≅ ℤ/n`, nondegenerate on both sides. If Tate's
duality map `α₂ : H²(Γ, A) → Hom(H⁰(Γ, Hom(A, N)), H²(Γ, N))` is bijective as soon as `A` is
killed by `n`, then `H²(Γ, A) ≅ Hom(H⁰(Γ, B), H²(Γ, N))`, since the pairing identifies `B` with
`Hom(A, N)`. -/
theorem nonempty_H2_addEquiv_of_dualityMap2_bijective {n : ℕ} [NeZero n] (e : N ≃+ ZMod n)
    (μ : A →+ B →+ N) (hequiv : ∀ (g : Γ) (a : A) (b : B), μ (g • a) (g • b) = g • μ a b)
    (hl : ∀ a, (∀ b, μ a b = 0) → a = 0) (hr : ∀ b, (∀ a, μ a b = 0) → b = 0)
    (hd : (∀ a : A, n • a = 0) → Function.Bijective (dualityMap2 Γ A N)) :
    Nonempty (H2 Γ A ≃+ (H0 Γ B →+ H2 Γ N)) := by
  obtain ⟨hA, -⟩ := nsmul_eq_zero_of_pairing e μ hl hr
  let φ := pairingToInternalHom μ hequiv
  have hφ : Function.Bijective φ := pairingToInternalHom_bijective e μ hequiv hl hr
  let f₀ := explicitMap0 Γ B (MonoidHom.id Γ) φ.toAddMonoidHom fun g b ↦ map_smul φ g b
  have hf₀ : Function.Bijective f₀ := by
    refine ⟨fun x y h ↦ Subtype.ext (hφ.1 (congrArg Subtype.val h)), fun y ↦ ?_⟩
    obtain ⟨b, hb⟩ := hφ.2 y
    refine ⟨⟨b, (FixedPoints.mem_addSubgroup Γ B b).2 fun g ↦ hφ.1 ?_⟩, Subtype.ext hb⟩
    rw [map_smul, hb, (FixedPoints.mem_addSubgroup _ _ _).1 y.2 g]
  exact ⟨(AddEquiv.ofBijective _ (hd hA)).trans
    (AddEquiv.addMonoidHomCongrLeft (AddEquiv.ofBijective f₀ hf₀).symm)⟩

end DegreeTwo

/-- Homomorphisms into `ℤ/n` from a group killed by `n` are homomorphisms into `ℚ/ℤ`, through
`k ↦ k/n`. -/
theorem nonempty_addMonoidHom_zmod_addEquiv {X : Type} [AddCommGroup X] {n : ℕ} [NeZero n]
    (hX : ∀ x : X, n • x = 0) : Nonempty ((X →+ ZMod n) ≃+ (X →+ AddCircle (1 : ℚ))) := by
  let ι := ZMod.toRatAddCircle n
  have hι : Function.Injective ι := ZMod.toRatAddCircle_injective n
  refine ⟨AddEquiv.ofBijective (AddMonoidHom.compHom ι) ⟨fun f g h ↦ AddMonoidHom.ext fun x ↦
    hι (DFunLike.congr_fun h x), fun f ↦ ?_⟩⟩
  have hf (x : X) : f x ∈ ι.range := by
    rw [ZMod.toRatAddCircle_range]
    exact AddSubgroup.torsionBy.nsmul_iff.2 (by rw [← map_nsmul, hX, map_zero])
  exact ⟨(AddMonoidHom.ofInjective hι).symm.toAddMonoidHom.comp (f.codRestrict ι.range hf),
    AddMonoidHom.ext fun x ↦ congrArg Subtype.val ((AddMonoidHom.ofInjective hι).apply_symm_apply
      ⟨f x, hf x⟩)⟩

section DegreeTwoLocal

variable {L : Type} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]

open TauCeti.ClassFieldTheory

attribute [local instance] TopRep.distribMulAction

/-- **Local Tate duality for finite modules, in degree two**: the statement of
`nonempty_continuousCohomology_two_addEquiv`, deduced from Tate's duality theorem
`TauCeti.ClassFieldTheory.dualityMap2_kummerCoeff_bijective` along the restriction isomorphism
`G_L ≅ Gal(Lˢ/L)` and the normalized invariant `H²(Gal(Lˢ/L), μ_n) ≅ ℤ/n`. -/
theorem nonempty_continuousCohomology_two_addEquiv_of_finite {n : ℕ} [NeZero (n : L)]
    {M M' : TopRep ℤ (Field.absoluteGaloisGroup L)} (hM : IsSmoothDiscrete ℤ M) [Finite M]
    [Finite M'] (β : TopPairing M M' (muRep L n)) (hl : ∀ a, (∀ b, β.bil a b = 0) → a = 0)
    (hr : ∀ b, (∀ a, β.bil a b = 0) → b = 0) :
    Nonempty (continuousCohomology 2 M ≃+
      (continuousCohomology 0 M' →+ AddCircle (1 : ℚ))) := by
  have := hM.discreteTopology
  have := hM.continuousSMul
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
  -- the modules over `Gal(Lˢ/L)`, through `φ : Gal(Lˢ/L) ≃ G_L`
  let : DistribMulAction (AbsoluteGaloisGroup L) M.V := DistribMulAction.compHom _ φ.toMonoidHom
  let : DistribMulAction (AbsoluteGaloisGroup L) M'.V := DistribMulAction.compHom _ φ.toMonoidHom
  have : ContinuousSMul (AbsoluteGaloisGroup L) M.V := ⟨by
    change Continuous fun p : AbsoluteGaloisGroup L × M.V ↦ φ p.1 • p.2
    exact (continuous_smul (M := Field.absoluteGaloisGroup L)).comp
      ((φ.continuous.comp continuous_fst).prodMk continuous_snd)⟩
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
  obtain ⟨E⟩ := nonempty_H2_addEquiv_of_dualityMap2_bijective (Γ := AbsoluteGaloisGroup L)
    (A := M.V) (B := M'.V) (kummerCoeffAddEquivZMod hn) μ' hequiv' hl' hr'
    fun hA ↦ dualityMap2_kummerCoeff_bijective hn M.V hA
  -- `H²` in explicit cochains, moved to `Gal(Lˢ/L)`
  let e₂ : continuousCohomology 2 M ≃+ H2 (AbsoluteGaloisGroup L) M.V :=
    M.explicitH2AddEquivContinuousCohomologyOfDiscrete.symm.trans
      (explicitMap2Equiv _ M.V _ M.V ψ (AddEquiv.refl M.V) continuous_of_discreteTopology
        continuous_of_discreteTopology fun _ _ ↦ rfl)
  -- `H⁰` as the invariants, for `G_L` and for `Gal(Lˢ/L)`
  let e₀' := AddEquiv.ofBijective
    (ContinuousCohomology.zeroIso M').hom.hom.toAddMonoidHom
    (ConcreteCategory.bijective_of_isIso (ContinuousCohomology.zeroIso M').hom)
  have hmem (y : H0 (AbsoluteGaloisGroup L) M'.V) (g : Field.absoluteGaloisGroup L) :
      g • (y : M'.V) = y := by
    have h := (FixedPoints.mem_addSubgroup _ _ _).1 y.2 (ψ.symm g)
    change φ (ψ.symm g) • (y : M'.V) = y at h
    rwa [show φ (ψ.symm g) = g from ψ.apply_symm_apply g] at h
  let e₀ : continuousCohomology 0 M' ≃+ H0 (AbsoluteGaloisGroup L) M'.V :=
    { toFun x := ⟨((e₀' x : _) : M'.V),
        (FixedPoints.mem_addSubgroup _ _ _).2 fun γ ↦ (e₀' x).2 (φ γ)⟩
      invFun y := e₀'.symm ⟨(y : M'.V), hmem y⟩
      left_inv x := e₀'.symm_apply_apply x
      right_inv y := by
        apply Subtype.ext
        have h := congrArg Subtype.val (e₀'.apply_symm_apply ⟨(y : M'.V), hmem y⟩)
        exact h
      map_add' x y := by
        apply Subtype.ext
        have h := congrArg Subtype.val (map_add e₀' x y)
        exact h }
  have hB (x : H0 (AbsoluteGaloisGroup L) M'.V) : n • x = 0 :=
    Subtype.ext (by
      rw [AddSubgroup.coe_nsmul, (nsmul_eq_zero_of_pairing (kummerCoeffAddEquivZMod hn) μ' hl'
        hr').2, AddSubgroup.coe_zero])
  obtain ⟨c⟩ := nonempty_addMonoidHom_zmod_addEquiv hB
  exact ⟨e₂.trans (E.trans ((AddEquiv.addMonoidHomCongrRight
    (explicitH2MuEquivZMod L hn)).trans
    (c.trans (AddEquiv.addMonoidHomCongrLeft e₀.symm))))⟩

end DegreeTwoLocal

section FiniteDuality

variable {L : Type} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [CharZero L]

/-- **Standard result.** Local Tate duality for finite modules, in degree two: for finite
discrete `G_L`-modules `M`, `M'` and an equivariant pairing `β : M × M' → μ_n` that is
nondegenerate on both sides (so `M ≅ Hom(M', μ_n)`, the Cartier dual of `M'`), the group
`H²(G_L, M)` is the character group of `H⁰(G_L, M')`. J. S. Milne, *Arithmetic Duality
Theorems*, 2nd ed., I, Corollary 2.3 (the case `r = 2` for the finite module `M'`: cup product
`H²(G, M'^D) × H⁰(G, M') → H²(G, μ) = ℚ/ℤ` is a perfect pairing of finite groups); J. Neukirch,
A. Schmidt and K. Wingberg, *Cohomology of Number Fields*, 2nd ed., (7.2.6); J.-P. Serre,
*Galois Cohomology*, II.5.2, Theorem 2. Searched Mathlib, TauCeti and openai/math: TauCeti has
the duality maps `dualityMap2` and reduces their bijectivity to coinduced modules, but proves no
local duality; the project states the degree-one case (`eq_zero_of_forall_inv_cup_eq_zero`). -/
theorem nonempty_continuousCohomology_two_addEquiv {n : ℕ} [NeZero (n : L)]
    {M M' : TopRep ℤ (Field.absoluteGaloisGroup L)} (hM : IsSmoothDiscrete ℤ M)
    (hM' : IsSmoothDiscrete ℤ M') [Finite M] [Finite M'] (β : TopPairing M M' (muRep L n))
    (hl : ∀ a, (∀ b, β.bil a b = 0) → a = 0) (hr : ∀ b, (∀ a, β.bil a b = 0) → b = 0) :
    Nonempty (continuousCohomology 2 M ≃+
      (continuousCohomology 0 M' →+ AddCircle (1 : ℚ))) :=
  nonempty_continuousCohomology_two_addEquiv_of_finite hM β hl hr

end FiniteDuality

namespace TateLevels

variable {k : Type} [Field k] (A : AbVar k) (L : Type) [Field L] [Algebra k L]
  (p : ℕ) [Fact p.Prime] (n : ℕ)

omit [Fact p.Prime] in
/-- **Galois descent for torsion points**: `H⁰(G_L, A[p^n](L̄)) = A(L)[p^n]`. -/
theorem nonempty_continuousCohomology_zero_levelZ_addEquiv [CharZero L] :
    Nonempty (continuousCohomology 0 (levelZ A L p n) ≃+ TateModuleLevel p (A.Point L) n) := by
  let X := levelZ A L p n
  let e₀ : continuousCohomology 0 X ≃+ X.ρ.invariants :=
    AddEquiv.ofBijective (ContinuousCohomology.zeroIso X).hom.hom.toLinearMap.toAddMonoidHom
      (ConcreteCategory.bijective_of_isIso (ContinuousCohomology.zeroIso X).hom)
  let j := TateModule.levelMap (p := p) (A.map (toClosure k L)) n
  have hj (x : TateModuleLevel p (A.Point L) n) : (j x : X.V) ∈ X.ρ.invariants := fun σ ↦
    Subtype.ext (A.act_toClosure (K := L) σ (x : A.Point L))
  let f : TateModuleLevel p (A.Point L) n →+ X.ρ.invariants :=
    { toFun x := ⟨j x, hj x⟩
      map_zero' := Subtype.ext (map_zero j)
      map_add' x y := Subtype.ext (map_add j x y) }
  have hf : Function.Bijective f := by
    refine ⟨fun x y h ↦ Subtype.ext (A.map_injective (toClosure k L) ?_), fun t ↦ ?_⟩
    · exact congrArg (fun z : X.ρ.invariants ↦
        ((z : X.V) : TateModuleLevel p (A.Point (AlgebraicClosure L)) n).val) h
    · let P : A.Point (AlgebraicClosure L) :=
        ((t : X.V) : TateModuleLevel p (A.Point (AlgebraicClosure L)) n).val
      obtain ⟨Q, hQ⟩ := A.descent (K := L) P fun σ ↦ congrArg
        (fun z : X.V ↦ (z : TateModuleLevel p (A.Point (AlgebraicClosure L)) n).val)
        (t.property σ)
      have hQt : (p ^ n : ℕ) • Q = 0 := by
        apply A.map_injective (toClosure k L)
        rw [map_nsmul, hQ, map_zero]
        exact AddSubgroup.torsionBy.nsmul_iff.mp
          ((t : X.V) : TateModuleLevel p (A.Point (AlgebraicClosure L)) n).property
      exact ⟨⟨Q, AddSubgroup.torsionBy.nsmul_iff.mpr hQt⟩, Subtype.ext (Subtype.ext hQ)⟩
  exact ⟨e₀.trans (AddEquiv.ofBijective f hf).symm⟩

end TateLevels

/-- **Standard result.** The Weil pairings of an abelian variety. Let `A` be an abelian variety
over a field `k` of characteristic zero. There is an abelian variety `Aᵛ` over `k`, the dual of
`A`, such that for every field `L` over `k` and all `m ≠ 0` the Weil pairing
`e_m : A(L̄)[m] × Aᵛ(L̄)[m] → μ_m(L̄)` is bilinear, nondegenerate on both sides and commutes
with `Gal(L̄/L)`; here it is taken at `m = p^n`. J. S. Milne, *Abelian Varieties*, course notes,
I, §13, p. 57, applied to `A_L`, whose dual is `Aᵛ_L` (the dual represents a functor on
`k`-schemes, Milne, I, §8, so its formation commutes with extension of the base field);
D. Mumford, *Abelian Varieties*, §20, p. 184. Equivalently, `Aᵛ[m]` is the Cartier dual of
`A[m]` (Milne, I, Theorem 9.1, for the isogeny `m_A`). Searched Mathlib, TauCeti and
openai/math: openai/math constructs a scheme-theoretic Weil pairing for abelian schemes with
`DualData` and an isogeny to the dual
(`AbelianScheme.CartierDuality.WeilPairing.Construction.KernelCharacters.weilPairing`), and the
project has `nonempty_dualData` (`Standard/DualAbelianVariety.lean`), but nothing relates these to
`AbVar` and its points over `L̄`. -/
theorem exists_dual_topPairing_levelZ {k : Type} [Field k] [CharZero k] (A : AbVar k) :
    ∃ D : AbVar k, ∀ (L : Type) [Field L] [Algebra k L] (p : ℕ) [Fact p.Prime] (n : ℕ),
      ∃ β : TopPairing (TateLevels.levelZ A L p n) (TateLevels.levelZ D L p n)
          (muRep L (p ^ n)),
        (∀ a, (∀ b, β.bil a b = 0) → a = 0) ∧ (∀ b, (∀ a, β.bil a b = 0) → b = 0) := by
  sorry

end SectionConjecture.Standard
