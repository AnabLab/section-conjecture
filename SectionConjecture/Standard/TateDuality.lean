import SectionConjecture.Standard.IsotropicRank
import SectionConjecture.Standard.KummerLocalization
import SectionConjecture.Standard.CocycleRepresentatives
import SectionConjecture.Standard.LocalInvariant
import SectionConjecture.Standard.FiniteTateDuality
import SectionConjecture.Standard.TateFormAlgClosed
import SectionConjecture.Standard.TateModuleH1
import SectionConjecture.Standard.TateProjection
import SectionConjecture.Standard.SectionCokernel
import SectionConjecture.PartI.LocalTower
import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Cohomology
import TauCeti.RepresentationTheory.Homological.ContCohomology.RestrictScalars
import TauCeti.RingTheory.RootsOfUnity.PadicTateTwist
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.Padics.LocalField
import SectionConjecture.Standard.TateRank
import TauCeti.RepresentationTheory.Homological.ContCohomology.Additive
import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Functoriality
import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.RestrictScalars
import TauCeti.RepresentationTheory.Homological.ContCohomology.SmoothDiscrete
import TauCeti.Topology.Algebra.GroupAction.QuotientAddGroup
import Mathlib.RepresentationTheory.Homological.ContCohomology.LowDegree
import SectionConjecture.Standard.CycloLevels
import SectionConjecture.Standard.FiniteLocalDualityOne

/-!
# Local Tate duality and global reciprocity for `V_pA` (statements)

The duality statements that the proof of Theorem 5.1 uses (item LD of the plan on #557, #706),
in the form posted on #706. They take the pairing on the Tate module as a parameter, so they do
not depend on the construction of the Weil pairing (#700).

**Coefficients.** `cycloRep L p` is `ℤ_p(1) = T_p(L̄ˣ)`, the Tate module of the units of an
algebraic closure, as a topological representation of `G_L` over `ℤ_p`: TauCeti's
`PadicTateTwist` with its Galois action. `globalCycloRep K Kb p` is the same over `Gal(K̄/K)`, and
`locCyclo ι n` localizes its cohomology along `ι : K̄ → L̄`, as `locTate` does for `T_pA`
(`Standard/KummerLocalization.lean`).

**Invariants.** For a nonarchimedean local field `L` of characteristic zero, the invariant of
`ℤ_p(1)`-classes at level `p^k` is `cycloInv L p k : H²(G_L, ℤ_p(1)) →+ ℚ/ℤ`: project to
`μ_{p^k}` and take the local invariant `inv` of `Standard/LocalInvariant.lean`. Since `inv` is
defined for representations over `ℤ`, the class is first read in the cohomology of the underlying
additive representation (TauCeti's `restrictScalarsIntEquiv`). Together the levels form the trace
`H²(G_L, ℤ_p(1)) ≅ ℤ_p`; that they detect classes is `eq_zero_of_forall_cycloInv_eq_zero`.

**The pairing.** A pairing `e : TopPairing T T ℤ_p(1)` on `T = T_pA` is a continuous,
`ℤ_p`-bilinear, Galois-equivariant map (TauCeti's `TopPairing`), and
`e.cup 1 1 : H¹(T) → H¹(T) → H²(ℤ_p(1))` is its cup product (TauCeti's `TopPairing.cup`). The
statements ask only that `e` be nondegenerate,
`∀ x, (∀ y, e x y = 0) → x = 0`, and not that it be perfect over `ℤ_p` or alternating: for an
isogeny factor such as `F_n` the polarization induced from `J_n` need not be principal, and its Weil
pairing is perfect only after `⊗ ℚ_p`. Rationally, a nondegenerate equivariant `e` is an
isomorphism `V ≅ V^*(1)`. The subspace `H¹_f` is functorial in `V` and is its own annihilator under
local duality (Bloch–Kato, Prop. 3.8), and for abelian varieties it is the Kummer image
(Bloch–Kato, Example 3.11). So the Kummer form holds for every such `e`, the Weil pairing of a
polarization being one of them. The statements are rational, written integrally "up to torsion":
at a finite level `p^n` the Kummer half would be false for a general pairing, since the Kummer
image of `A(L)/p^n` is not determined by the Galois module `A[p^n]`.

## Statements

Local, for an abelian variety `A` over `k` and a nonarchimedean local field `L ⊇ k` of
characteristic zero (of any residue characteristic):
* `subsingleton_tateRep_H0`, `exists_nsmul_eq_zero_tateRep_H2`, `finite_tateRep_H1`:
  `H⁰(G_L, T_pA) = 0`, `H²(G_L, T_pA)` is torsion and `H¹(G_L, T_pA)` is finitely generated; so
  `H⁰ = H² = 0` for `V_pA`.
* `exists_nsmul_eq_zero_of_forall_cup_eq_zero`: local Tate duality, as nondegeneracy of the cup
  product pairing on `H¹(G_L, V_pA)`.
* `cup_kummer_kummer`: the Kummer image is isotropic. That it is its own annihilator up to torsion
  (fact 1 of the comment on #650) is `exists_nsmul_mem_kummerImage_of_forall_cup_kummer_eq_zero`
  in `Standard/KummerOrthogonality.lean`, next to the rank count it uses.
* `eq_zero_of_forall_cycloInv_eq_zero`: the invariants at all levels detect classes in
  `H²(G_L, ℤ_p(1))`.

`EmbQp p σ` is `ℚ_p` as a `K`-algebra through an embedding `σ : K →+* ℚ_p`: when `p` splits
completely in `K`, these are the completions of `K` at the places over `p`.

Reciprocity against global points and Poitou–Tate duality in its self-annihilator form are in
`Standard/PoitouTate.lean`.

## References

* J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., Chapter I, §2 (local Tate duality) and §3
  (abelian varieties over local fields).
* J. Neukirch, A. Schmidt and K. Wingberg, *Cohomology of Number Fields*, 2nd ed., (8.1.17)
  (the sum formula `0 → Br(k) → ⊕_v Br(k_v) → ℚ/ℤ → 0`, used in `Standard/PoitouTate.lean`).
* S. Bloch and K. Kato, *L-functions and Tamagawa numbers of motives*, The Grothendieck
  Festschrift I (1990), §3, Proposition 3.8 and Example 3.11.
* J.-P. Serre, *Local Fields*, Chapter XIII, §3 (`H²(G_L, μ_n) ≅ ℤ/n` by the invariant).
-/

open TauCeti SAV CategoryTheory Filter Topology ContCohomology

namespace SectionConjecture.Standard

noncomputable section

/-! ### `ℤ_p(1)` as a representation -/

section Cyclotomic

variable (K : Type) [Field K] (Ω : Type) [Field Ω] [Algebra K Ω] (p : ℕ) [Fact p.Prime]

/-- The action of `σ ∈ Gal(Ω/K)` on `ℤ_p(1) = T_p(Ωˣ)` is continuous: it is induced by a map of
the torsion levels. -/
theorem continuous_galoisRepresentation_apply (σ : Ω ≃ₐ[K] Ω) :
    Continuous (PadicTateTwist.galoisRepresentation (p := p) (F := K) σ) :=
  TateModule.continuous_map _

/-- **`ℤ_p(1) = T_p(Ωˣ)` as a topological representation** of `Gal(Ω/K)` over `ℤ_p`: TauCeti's
`PadicTateTwist p Ω` with its Galois action `PadicTateTwist.galoisRepresentation`. For an algebraic
closure `Ω` of a field of characteristic zero the action is jointly continuous
(`PadicTateTwist.continuous_galoisRepresentation`). -/
def galCycloRep : TopRep ℤ_[p] (Ω ≃ₐ[K] Ω) :=
  TopRep.of (ContRepresentation.ofMonoidHom
    { toFun σ := ⟨PadicTateTwist.galoisRepresentation (p := p) (F := K) σ,
        continuous_galoisRepresentation_apply K Ω p σ⟩
      map_one' := ContinuousLinearMap.ext fun x ↦ by simp
      map_mul' σ τ := ContinuousLinearMap.ext fun x ↦ by simp [map_mul] })

end Cyclotomic

/-- **`ℤ_p(1)` over a field `L`**: the Tate module of `L̄ˣ` as a topological representation of
`G_L` over `ℤ_p`. -/
abbrev cycloRep (L : Type) [Field L] (p : ℕ) [Fact p.Prime] :
    TopRep ℤ_[p] (Field.absoluteGaloisGroup L) :=
  galCycloRep L (AlgebraicClosure L) p

/-- **`ℤ_p(1)` over `K`**, as a topological representation of `Gal(K̄/K)` for an algebraic closure
`K̄ = Kb`. -/
abbrev globalCycloRep (K : Type) [Field K] (Kb : Type) [Field Kb] [Algebra K Kb] (p : ℕ)
    [Fact p.Prime] : TopRep ℤ_[p] Gal(Kb/K) :=
  galCycloRep K Kb p

/-! ### Localization of `ℤ_p(1)`-classes -/

section Localization

variable {K : Type} [Field K] {Kb : Type} [Field Kb] [Algebra K Kb] [IsAlgClosure K Kb]
  {p : ℕ} [Fact p.Prime] {L : Type} [Field L] [Algebra K L]

/-- **The comparison** `T_p(K̄ˣ) → T_p(L̄ˣ)` induced by `ι : K̄ → L̄`, a morphism of
representations of `G_L` when `Gal(K̄/K)` acts through the decomposition map of `ι`. -/
def cycloComparison (ι : Kb →ₐ[K] AlgebraicClosure L) :
    TopRep.res (decompHom ι : Field.absoluteGaloisGroup L →* Gal(Kb/K)) (globalCycloRep K Kb p) ⟶
      cycloRep L p :=
  TopRep.ofHom
    { toLinearMap := TateModule.mapLinearMap (Units.map (ι : Kb →* AlgebraicClosure L)).toAdditive
      cont := TateModule.continuous_map _
      isIntertwining' σ := ContinuousLinearMap.ext fun _ ↦ TateModule.ext fun _ ↦ Subtype.ext
        (Units.ext (decompHom_spec ι σ _)) }

/-- **Localization with `ℤ_p(1)` coefficients** `Hⁿ(Gal(K̄/K), ℤ_p(1)) ⟶ Hⁿ(G_L, ℤ_p(1))`:
restriction along the decomposition map of `ι`, followed by `cycloComparison ι`. -/
abbrev locCyclo (ι : Kb →ₐ[K] AlgebraicClosure L) (n : ℕ) :
    continuousCohomology n (globalCycloRep K Kb p) ⟶ continuousCohomology n (cycloRep L p) :=
  ContinuousCohomology.map (decompHom ι) (cycloComparison ι) n

end Localization

/-! ### Invariants of `ℤ_p(1)`-classes -/

section Invariant

variable (L : Type) [Field L] (p : ℕ) [Fact p.Prime]

/-- **The projection `ℤ_p(1) → μ_{p^k}`** (TauCeti's `PadicTateTwist.proj`), as a morphism of
representations of `G_L` over `ℤ` from the underlying additive representation of `ℤ_p(1)`. -/
def cycloToMu (k : ℕ) : TopRep.restrictScalarsInt.obj (cycloRep L p) ⟶ muRep L (p ^ k) :=
  TopRep.ofHom
    { toLinearMap := (PadicTateTwist.proj (p := p) (K := AlgebraicClosure L) k).toIntLinearMap
      cont := ((TateModule.isLocallyConstant_proj k).comp
        (PadicTateTwist.levelAddEquivRootsOfUnity k)).continuous
      isIntertwining' _ := ContinuousLinearMap.ext fun _ ↦ rfl }

variable [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [CharZero L]

/-- **The invariant at level `p^k`** of a class in `H²(G_L, ℤ_p(1))`, for a nonarchimedean local
field `L` of characteristic zero: the invariant `inv` of its image in `H²(G_L, μ_{p^k})`. It lies in
`p^{-k}ℤ/ℤ`, and the levels together are the trace `H²(G_L, ℤ_p(1)) → ℤ_p`. -/
def cycloInv (k : ℕ) : continuousCohomology 2 (cycloRep L p) →+ AddCircle (1 : ℚ) :=
  haveI : NeZero ((p ^ k : ℕ) : L) :=
    ⟨Nat.cast_ne_zero.2 (pow_ne_zero k (Fact.out : p.Prime).ne_zero)⟩
  AddMonoidHom.mk' (fun x ↦ inv L (p ^ k) (ContinuousCohomology.coeffMap (cycloToMu L p k) 2
      ((restrictScalarsIntEquiv (cycloRep L p) 2).symm x)))
    fun x y ↦ by simp [map_add, inv_add]

end Invariant

/-! ### Detection by the Brauer classes of the finite levels

We work in the homogeneous cochain complex. At each level a vanishing Brauer class
gives a primitive with values in units. Hilbert 90 lets us correct these primitives
by coboundaries to make them compatible, starting at zero. Thus their values are
automatically roots of unity of the required orders.
-/

section CycloDetection

open TauCeti.ClassFieldTheory

variable (L : Type) [Field L] [CharZero L] (p : ℕ) [Fact p.Prime]

private abbrev cycloZ := TopRep.restrictScalarsInt.obj (cycloRep L p)

private def cycloToUnits (n : ℕ) : cycloZ L p ⟶ unitsRep L :=
  have : NeZero ((p ^ n : ℕ) : L) :=
    ⟨Nat.cast_ne_zero.2 (pow_ne_zero n (Fact.out : p.Prime).ne_zero)⟩
  cycloToMu L p n ≫ muToUnits L (p ^ n)

attribute [local instance] TopRep.distribMulAction

-- Transport TauCeti's Hilbert 90 instance along restriction to the separable closure.
omit [CharZero L] in
private theorem subsingleton_units_H1 : Subsingleton (continuousCohomology 1 (unitsRep L)) := by
  let e := (explicitMap1Equiv (AbsoluteGaloisGroup L) (UnitsCoeff L) (Field.absoluteGaloisGroup L)
      (unitsRep L).V (absoluteGaloisGroupRestrictEquiv L) (unitsCoeffEquivUnitsRep L)
      continuous_of_discreteTopology continuous_of_discreteTopology
      fun g x ↦ (unitsCoeffEquivUnitsRep_smul L g x).trans
        (TopRep.distribMulAction_smul _ g _).symm).trans
    (unitsRep L).explicitH1AddEquivContinuousCohomologyOfDiscrete
  exact e.symm.injective.subsingleton

private abbrev unitCochains := TopRep.homogeneousCochains (unitsRep L)

open Limits in
omit [CharZero L] in
private theorem exists_primitive_units (x : (unitCochains L).X 1)
    (hx : (unitCochains L).d 1 2 x = 0) :
    ∃ t : (unitCochains L).X 0, (unitCochains L).d 0 1 t = x := by
  let e := kerIsoCocycles (unitsRep L)
  let c : TopModuleCat.ker ((unitCochains L).d 1 2) := ⟨x, hx⟩
  have hc : (unitCochains L).homologyπ 1 (e.hom c) = 0 := (subsingleton_units_H1 L).elim _ _
  obtain ⟨t, ht⟩ := ((unitCochains L).homologyπ_eq_zero_iff 1 (m := 0) (by simp)).mp hc
  refine ⟨t, ?_⟩
  have he := ConcreteCategory.congr_hom (IsLimit.conePointUniqueUpToIso_inv_comp
    (TopModuleCat.isLimitKer _) ((unitCochains L).cyclesIsKernel 1 2 (by simp))
    WalkingParallelPair.zero) (((unitCochains L).toCycles 0 1) t)
  have he' := ConcreteCategory.congr_hom ((unitCochains L).toCycles_i 0 1) t
  simp only [Fork.ofι_π_app, ConcreteCategory.comp_apply] at he he'
  have hd : (e.inv ((unitCochains L).toCycles 0 1 t)).val = (unitCochains L).d 0 1 t := he.trans he'
  change (unitCochains L).toCycles 0 1 t = e.hom c at ht
  rw [ht, Iso.hom_inv_id_apply] at hd
  exact hd.symm

private theorem exists_unitCochain_root (x : (unitCochains L).X 0) :
    ∃ t : (unitCochains L).X 0, p • t = x := by
  let e := cochainEquiv0 (Field.absoluteGaloisGroup L) (unitsRep L).V
  let u : (SeparableClosure L)ˣ := Additive.toMul (e.symm x : Additive (SeparableClosure L)ˣ)
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (u : SeparableClosure L) (Fact.out : p.Prime).pos
  have h : y ≠ 0 := by
    intro hz
    rw [hz, zero_pow (Fact.out : p.Prime).ne_zero] at hy
    exact u.ne_zero hy.symm
  let a : (unitsRep L).V := (Additive.ofMul (Units.mk0 y h) : Additive (SeparableClosure L)ˣ)
  have ha : p • a = e.symm x := by
    change ((Units.mk0 y h) ^ p : (SeparableClosure L)ˣ) = u
    exact Units.ext ((Units.val_pow_eq_pow_val _ _).trans hy)
  exact ⟨e a, (map_nsmul e p a).symm.trans ((congrArg e ha).trans (e.apply_symm_apply x))⟩

/-- Given a primitive `x` at level `n` and any primitive `y` at the next level,
write `p • y - x = d z` by Hilbert 90. Subtracting `d t` for `p • t = z` corrects `y`. -/
private theorem exists_compatible_primitives {u : ℕ → (unitCochains L).X 2} (h0 : u 0 = 0)
    (hs : ∀ n, p • u (n + 1) = u n) (hu : ∀ n, ∃ t, (unitCochains L).d 1 2 t = u n) :
    ∃ f : ℕ → (unitCochains L).X 1, f 0 = 0 ∧ (∀ n, p • f (n + 1) = f n) ∧
      ∀ n, (unitCochains L).d 1 2 (f n) = u n := by
  let F (n : ℕ) := {x : (unitCochains L).X 1 // (unitCochains L).d 1 2 x = u n}
  have step (n : ℕ) (x : F n) : ∃ y : F (n + 1), p • y.val = x.val := by
    obtain ⟨y, hy⟩ := hu (n + 1)
    have hxy : (unitCochains L).d 1 2 (p • y - x.val) = 0 := by
      rw [map_sub, map_nsmul, hy, hs, x.property, sub_self]
    obtain ⟨z, hz⟩ := exists_primitive_units L _ hxy
    obtain ⟨t, ht⟩ := exists_unitCochain_root L p z
    have hd := ConcreteCategory.congr_hom ((unitCochains L).d_comp_d 0 1 2) t
    change (unitCochains L).d 1 2 ((unitCochains L).d 0 1 t) = 0 at hd
    refine ⟨⟨y - (unitCochains L).d 0 1 t, by rw [map_sub, hd, sub_zero, hy]⟩, ?_⟩
    change p • (y - (unitCochains L).d 0 1 t) = x.val
    rw [smul_sub, ← map_nsmul, ht, hz, sub_sub_cancel]
  let f : ∀ n, F n := Nat.rec ⟨0, by rw [map_zero, h0]⟩ fun n x ↦ (step n x).choose
  exact ⟨fun n ↦ (f n).val, rfl, fun n ↦ (step n (f n)).choose_spec, fun n ↦ (f n).property⟩

private def includeUnits : (unitsRep L).V →+ Additive (AlgebraicClosure L)ˣ :=
  (Units.map (algebraMap (SeparableClosure L) (AlgebraicClosure L) : _ →* _)).toAdditive

omit [CharZero L] in
private theorem includeUnits_injective : Function.Injective (includeUnits L) := by
  intro a b h
  change (Additive.toMul (a : Additive (SeparableClosure L)ˣ)) = Additive.toMul b
  exact Units.ext (Subtype.ext (congrArg (fun x ↦ (Additive.toMul x).val) h))

private theorem includeUnits_proj (n : ℕ) (x : cycloZ L p) :
    includeUnits L ((cycloToUnits L p n).hom x) =
      (TateModule.proj n (x : PadicTateTwist p (AlgebraicClosure L))).val :=
  Additive.toMul.injective (Units.ext rfl)

private theorem cycloToUnits_succ (n : ℕ) (x : cycloZ L p) :
    p • (cycloToUnits L p (n + 1)).hom x = (cycloToUnits L p n).hom x := by
  apply includeUnits_injective
  rw [map_nsmul, includeUnits_proj, includeUnits_proj]
  exact congrArg Subtype.val (TateModule.proj_succ _ n)

private theorem cycloToUnits_zero (x : cycloZ L p) : (cycloToUnits L p 0).hom x = 0 := by
  apply includeUnits_injective
  rw [includeUnits_proj, map_zero]
  have h := AddSubgroup.torsionBy.nsmul_iff.mp
    (TateModule.proj 0 (x : PadicTateTwist p (AlgebraicClosure L))).property
  exact (one_smul ℕ _).symm.trans h

private theorem cycloToUnits_ext {x y : cycloZ L p}
    (h : ∀ n, (cycloToUnits L p n).hom x = (cycloToUnits L p n).hom y) : x = y := by
  refine TateModule.ext fun n ↦ Subtype.ext ?_
  exact (includeUnits_proj L p n x).symm.trans
    ((congrArg (includeUnits L) (h n)).trans (includeUnits_proj L p n y))

/-- Compatible continuous maps into discrete units define a continuous Tate twist map
when their zeroth component vanishes. -/
private theorem exists_continuous_cyclo {X : Type} [TopologicalSpace X] (f : ℕ → X → (unitsRep L).V)
    (hc : ∀ n, Continuous (f n)) (h0 : ∀ x, f 0 x = 0)
    (hs : ∀ n x, p • f (n + 1) x = f n x) :
    ∃ g : C(X, (cycloZ L p).V), ∀ n x, (cycloToUnits L p n).hom (g x) = f n x := by
  let a := fun n x ↦ includeUnits L (f n x)
  have h (n : ℕ) (x : X) : p • a (n + 1) x = a n x :=
    (map_nsmul (includeUnits L) p _).symm.trans (congrArg (includeUnits L) (hs n x))
  have ht (n : ℕ) (x : X) : p ^ n • a n x = 0 := by
    induction n with
    | zero => simp [a, h0]
    | succ n ih => rw [pow_succ, mul_smul, h, ih]
  let g : X → PadicTateTwist p (AlgebraicClosure L) := fun x ↦
    TateModule.mk (fun n ↦ ⟨a n x, AddSubgroup.torsionBy.nsmul_iff.mpr (ht n x)⟩)
      fun n ↦ Subtype.ext (h n x)
  have hg : Continuous g := by
    apply TateModule.continuous_iff.mpr
    intro n
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp
      ((IsLocallyConstant.iff_continuous _).mpr (hc n)) x] with y hy
    exact Subtype.ext (congrArg (includeUnits L) hy)
  refine ⟨⟨g, hg⟩, fun n x ↦ includeUnits_injective L ?_⟩
  exact includeUnits_proj L p n (g x)

private abbrev cycloCochains := TopRep.homogeneousCochains (cycloZ L p)

private abbrev projectCochains (n : ℕ) : cycloCochains L p ⟶ unitCochains L :=
  ContinuousCohomology.cochainsMap (ContinuousMonoidHom.id _) (cycloToUnits L p n)

/-- Equivariance of a homogeneous cochain can be checked on its components. -/
private theorem exists_cyclo_cochain (f : ℕ → (unitCochains L).X 1) (h0 : f 0 = 0)
    (hs : ∀ n, p • f (n + 1) = f n) :
    ∃ g : (cycloCochains L p).X 1, ∀ n, (projectCochains L p n).f 1 g = f n := by
  let G := Field.absoluteGaloisGroup L
  let F (n : ℕ) : C(G × G, (unitsRep L).V) := (f n).val.uncurry
  have zero (x : G × G) : F 0 x = 0 := by
    change (f 0).val x.1 x.2 = 0
    rw [h0]
    rfl
  have step (n : ℕ) (x : G × G) : p • F (n + 1) x = F n x :=
    congrArg (fun c : (unitCochains L).X 1 ↦ c.val x.1 x.2) (hs n)
  obtain ⟨g, hg⟩ :=
    exists_continuous_cyclo L p (fun n ↦ ⇑(F n)) (fun n ↦ (F n).continuous) zero step
  have hmem : g.curry ∈ (cycloZ L p).ρ.coind₁.coind₁.invariants := by
    intro σ
    ext x y
    change (cycloZ L p).ρ σ (g (σ⁻¹ * x, σ⁻¹ * y)) = g (x, y)
    apply cycloToUnits_ext
    intro n
    have e : (cycloToUnits L p n).hom ((cycloZ L p).ρ σ (g (σ⁻¹ * x, σ⁻¹ * y))) =
        (unitsRep L).ρ σ ((cycloToUnits L p n).hom (g (σ⁻¹ * x, σ⁻¹ * y))) :=
      congr($((cycloToUnits L p n).hom.isIntertwining' σ) _)
    rw [e, hg, hg]
    exact congrArg (fun c : C(G, C(G, (unitsRep L).V)) ↦ c x y) ((f n).property σ)
  refine ⟨⟨g.curry, hmem⟩, fun n ↦ ?_⟩
  apply Subtype.ext
  ext x y
  exact hg n (x, y)

private theorem primitive_of_coeffMap_eq_zero {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {X Y : TopRep ℤ G} (f : X ⟶ Y)
    (z : ContinuousCohomology.cocycles X 2)
    (h : ContinuousCohomology.coeffMap f 2 (ContinuousCohomology.π X 2 z) = 0) :
    ∃ t, Y.homogeneousCochains.d 1 2 t =
      (ContinuousCohomology.cochainsMap (X := X) (ContinuousMonoidHom.id G) f).f 2
        (X.homogeneousCochains.iCycles 2 z) := by
  have hπ :=
    (ContinuousCohomology.map_π_apply (X := X) (ContinuousMonoidHom.id G) f 2 z).symm.trans h
  obtain ⟨t, ht⟩ := (Y.homogeneousCochains.homologyπ_eq_zero_iff 2 (m := 1) (by simp)).mp hπ
  have e := ConcreteCategory.congr_hom (Y.homogeneousCochains.toCycles_i 1 2) t
  refine ⟨t, e.symm.trans ?_⟩
  rw [ConcreteCategory.comp_apply]
  change Y.homogeneousCochains.toCycles 1 2 t = _ at ht
  rw [ht]
  exact ContinuousCohomology.iCycles_cocyclesMap_apply (X := X) (ContinuousMonoidHom.id G) f 2 z

private theorem eq_zero_of_forall_units_eq_zero (x : continuousCohomology 2 (cycloZ L p))
    (hx : ∀ n, ContinuousCohomology.coeffMap (cycloToUnits L p n) 2 x = 0) : x = 0 := by
  obtain ⟨z, rfl⟩ := (cycloCochains L p).homologyπ_surjective 2 x
  let c := (cycloCochains L p).iCycles 2 z
  let u := fun n ↦ (projectCochains L p n).f 2 c
  have h0 : u 0 = 0 := by
    apply Subtype.ext
    ext a b d
    exact cycloToUnits_zero L p (c.val a b d)
  have hs (n : ℕ) : p • u (n + 1) = u n := by
    apply Subtype.ext
    ext a b d
    exact cycloToUnits_succ L p n (c.val a b d)
  have hu (n : ℕ) : ∃ t, (unitCochains L).d 1 2 t = u n :=
    primitive_of_coeffMap_eq_zero (cycloToUnits L p n) z (hx n)
  obtain ⟨f, hf0, hfs, hf⟩ := exists_compatible_primitives L p h0 hs hu
  obtain ⟨g, hg⟩ := exists_cyclo_cochain L p f hf0 hfs
  apply ((cycloCochains L p).homologyπ_eq_zero_iff 2 (m := 1) (by simp)).mpr
  refine ⟨g, (cycloCochains L p).iCycles_injective 2 ?_⟩
  have he := ConcreteCategory.congr_hom ((cycloCochains L p).toCycles_i 1 2) g
  refine he.trans ?_
  have hproj (n : ℕ) : (projectCochains L p n).f 2 ((cycloCochains L p).d 1 2 g) = u n := by
    have e := ConcreteCategory.congr_hom ((projectCochains L p n).comm 1 2) g
    simp only [ConcreteCategory.comp_apply] at e
    rw [← e, hg, hf]
  apply Subtype.ext
  ext a b d
  apply cycloToUnits_ext
  intro n
  exact congrArg (fun v : (unitCochains L).X 2 ↦ v.val a b d) (hproj n)

end CycloDetection

/-! ### Local Tate duality -/

section TateForm

section Continuity

variable {p : ℕ} [Fact p.Prime]

/-- **A `ℤ_p`-bilinear map of Tate modules is jointly continuous**: modulo `p^n` it depends only on
the arguments modulo `p^n`, because the kernel of `T_pM → M[p^n]` is `p^n T_pM`
(`TateModule.proj_eq_zero_iff`). -/
theorem TateModule.continuous_bilinear {M N P : Type*} [AddCommGroup M] [AddCommGroup N]
    [AddCommGroup P] (f : TateModule p M →ₗ[ℤ_[p]] TateModule p N →ₗ[ℤ_[p]] TateModule p P) :
    Continuous fun q : TateModule p M × TateModule p N ↦ f q.1 q.2 := by
  refine TateModule.continuous_iff.2 fun n ↦ (IsLocallyConstant.iff_eventually_eq _).2 fun q₀ ↦ ?_
  have h₁ := (continuous_fst.tendsto q₀).eventually ((IsLocallyConstant.iff_eventually_eq _).1
    (TateModule.isLocallyConstant_proj (p := p) (A := M) n) q₀.1)
  have h₂ := (continuous_snd.tendsto q₀).eventually ((IsLocallyConstant.iff_eventually_eq _).1
    (TateModule.isLocallyConstant_proj (p := p) (A := N) n) q₀.2)
  filter_upwards [h₁, h₂] with q hq₁ hq₂
  obtain ⟨u, hu⟩ := (TateModule.proj_eq_zero_iff n (q.1 - q₀.1)).1 (by rw [map_sub, hq₁, sub_self])
  obtain ⟨v, hv⟩ := (TateModule.proj_eq_zero_iff n (q.2 - q₀.2)).1 (by rw [map_sub, hq₂, sub_self])
  set c := (p : ℤ_[p]) ^ n
  have hf : f q.1 q.2 = f q₀.1 q₀.2 + c • (f q₀.1 v + f u q.2) := by
    rw [show q.1 = q₀.1 + c • u by rw [hu]; abel, show q.2 = q₀.2 + c • v by rw [hv]; abel]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_add]
    abel
  rw [hf, map_add, (TateModule.proj_eq_zero_iff n _).2 ⟨_, rfl⟩, add_zero]

end Continuity

variable {k : Type} [Field k] [CharZero k] (A : AbVar k) (L : Type) [Field L] [Algebra k L]
  (p : ℕ) [Fact p.Prime]

/-- **A nondegenerate equivariant pairing `T_pA × T_pA → ℤ_p(1)` over `L`**, from the Tate form
of `A` over `L̄` (`hasTateForm_of_isAlgClosed`): `G_L` acts on `T_pA` through `Aut(L̄/k)`, and on
`ℤ_p(1) ≅ ℤ_p` (`PadicTateTwist.nonempty_linearEquiv`) by the cyclotomic character, as on the
values of the form. -/
theorem exists_topPairing_tateRep :
    ∃ e : TopPairing (tateRep A L p) (tateRep A L p) (cycloRep L p),
      ∀ x, (∀ y, e.bil x y = 0) → x = 0 := by
  obtain ⟨e, he, hnd⟩ := hasTateForm_of_isAlgClosed A (AlgebraicClosure L) p
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  have : CharZero (AlgebraicClosure L) :=
    charZero_of_injective_algebraMap (algebraMap L (AlgebraicClosure L)).injective
  obtain ⟨ψ⟩ := PadicTateTwist.nonempty_linearEquiv p (AlgebraicClosure L)
  let bil : tateRep A L p →ₗ[ℤ_[p]] tateRep A L p →ₗ[ℤ_[p]] cycloRep L p :=
    (LinearMap.flip e).compr₂ ψ.symm.toLinearMap
  have hbil (σ : Field.absoluteGaloisGroup L) (x y : tateRep A L p) :
      bil ((tateRep A L p).ρ σ x) ((tateRep A L p).ρ σ y) = (cycloRep L p).ρ σ (bil x y) := by
    have h1 := PadicTateTwist.galoisRepresentation_apply_eq_smul (p := p) (F := L) σ
      (ψ.symm (e y x))
    have h2 := he (AlgEquiv.restrictScalars k σ) y x
    change ψ.symm (e (TateModule.mapLinearMap (A.map ↑(AlgEquiv.restrictScalars k σ)) y)
      (TateModule.mapLinearMap (A.map ↑(AlgEquiv.restrictScalars k σ)) x)) =
        PadicTateTwist.galoisRepresentation σ (ψ.symm (e y x))
    rw [h1, h2, ← smul_eq_mul, map_smul]
    rfl
  exact ⟨⟨bil, TateModule.continuous_bilinear bil, hbil⟩,
    fun x hx ↦ hnd x fun y ↦ ψ.symm.injective ((hx y).trans (map_zero _).symm)⟩

end TateForm

section Local

variable {k : Type} [Field k] [CharZero k] (A : AbVar k) (L : Type) [Field L] [Algebra k L]
  [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [CharZero L]
  (p : ℕ) [Fact p.Prime]

/-- **Standard result.** `H⁰(G_L, T_pA) = 0` (draft §5, `splitglobal.tex` l.343 and §6,
`cuttest.tex` l.21). Each level of a fixed Tate vector descends to an `L`-point. These points
form a compatible division tower, which vanishes by separation by finite quotients. -/
theorem subsingleton_tateRep_H0 : Subsingleton (continuousCohomology 0 (tateRep A L p)) := by
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  let e := (ContinuousCohomology.zeroIso (tateRep A L p)).hom
  apply (ConcreteCategory.bijective_of_isIso e).injective
  rw [map_zero]
  let t : (tateRep A L p).ρ.invariants := e x
  let v : TateMod A L p := t.val
  have hd (n : ℕ) : ∃ P : A.Point L, A.map (toClosure k L) P = (TateModule.proj n v).val := by
    apply A.descent
    intro σ
    rw [← proj_tateRep (A := A) (L := L) (p := p) σ t.val n, t.property σ]
  choose P hP using hd
  have ht (n : ℕ) : p ^ n • P n = 0 := by
    apply A.map_injective (toClosure k L)
    rw [map_nsmul, hP, map_zero]
    exact AddSubgroup.torsionBy.nsmul_iff.mp (TateModule.proj n v).property
  have hs (n : ℕ) : p • P (n + 1) = P n := by
    apply A.map_injective (toClosure k L)
    rw [map_nsmul, hP, hP]
    exact congrArg Subtype.val (TateModule.proj_succ v n)
  have hzero := PartI.eq_zero_of_compatible_tower
    (AV.Local.eq_zero_of_forall_nsmul_nonarchimedean_local_field (G := A))
    (Fact.out : p.Prime) P ht hs
  change t = 0
  refine Subtype.ext (TateModule.ext fun n ↦ Subtype.ext ?_)
  change (TateModule.proj n v).val = 0
  rw [← hP, hzero, map_zero]

/-- **Standard result.** `H¹(G_L, T_pA)` is finitely generated over `ℤ_p` (Tate; Milne, *Arithmetic
Duality Theorems*, I.2). No Lean proof: Mathlib, TauCeti and openai/math have no local Tate duality
and no local cohomology of abelian varieties. -/
theorem finite_tateRep_H1 : Module.Finite ℤ_[p] (continuousCohomology 1 (tateRep A L p)) :=
  finite_tateRep_H1_of_isNonarchimedeanLocalField

variable {A L p}

end Local

/-! ### Local Tate duality for `V_pA`, from the finite levels -/

namespace LocalTate

section LinearAlgebra

open Matrix

variable {p : ℕ} [Fact p.Prime]

theorem exists_bil_eq_det_smul {ι T : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup T]
    [Module ℤ_[p] T] (b : Module.Basis ι ℤ_[p] T) (e : T →ₗ[ℤ_[p]] T →ₗ[ℤ_[p]] ℤ_[p])
    (ψ : T →ₗ[ℤ_[p]] ℤ_[p]) :
    ∃ c : T, ∀ t, e c t = (LinearMap.toMatrix₂ b b e).det * ψ t := by
  set B := LinearMap.toMatrix₂ b b e with hB
  have key : ∀ c t, e c t = ∑ i, ∑ j, b.equivFun c i * B i j * b.equivFun t j := by
    intro c t
    conv_lhs => rw [← b.sum_equivFun c, ← b.sum_equivFun t]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hB,
      LinearMap.toMatrix₂_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  let u : ι → ℤ_[p] := fun j ↦ ψ (b j)
  refine ⟨b.equivFun.symm (vecMul u B.adjugate), fun t ↦ ?_⟩
  have hψ : ψ t = ∑ j, u j * b.equivFun t j := by
    conv_lhs => rw [← b.sum_equivFun t]
    simp only [map_sum, map_smul, smul_eq_mul, u, mul_comm]
  have hv : vecMul (vecMul u B.adjugate) B = B.det • u := by
    rw [Matrix.vecMul_vecMul, Matrix.adjugate_mul, Matrix.vecMul_smul, Matrix.vecMul_one]
  rw [key, hψ, Finset.mul_sum, Finset.sum_comm, LinearEquiv.apply_symm_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have := congrFun hv j
  simp only [Matrix.vecMul, dotProduct, Pi.smul_apply, smul_eq_mul] at this
  rw [← Finset.sum_mul, ← mul_assoc, ← this]
  rfl


theorem exists_nsmul_eq_bil {T C : Type*} [AddCommGroup T] [Module ℤ_[p] T] [Module.Free ℤ_[p] T]
    [Module.Finite ℤ_[p] T] [AddCommGroup C] [Module ℤ_[p] C] (eC : C ≃ₗ[ℤ_[p]] ℤ_[p])
    (e : T →ₗ[ℤ_[p]] T →ₗ[ℤ_[p]] C) (he : ∀ x, (∀ y, e x y = 0) → x = 0) :
    (∀ y, (∀ x, e x y = 0) → y = 0) ∧ ∃ N : ℕ, N ≠ 0 ∧
      (∀ φ : T →ₗ[ℤ_[p]] C, ∃ c, ∀ t, N • φ t = e c t) ∧
      (∀ φ : T →ₗ[ℤ_[p]] C, ∃ c, ∀ t, N • φ t = e t c) := by
  classical
  let b := Module.Free.chooseBasis ℤ_[p] T
  let e' := e.compr₂ eC.toLinearMap
  have hl : e'.SeparatingLeft := fun x hx ↦ he x fun y ↦ eC.injective (by simpa [e'] using hx y)
  have hd₁ := (LinearMap.separatingLeft_iff_det_ne_zero b).1 hl
  have hr : e'.SeparatingRight := (LinearMap.separatingRight_iff_det_ne_zero b).2 hd₁
  have hl' : e'.flip.SeparatingLeft := fun y hy ↦ hr y fun x ↦ hy x
  have hd₂ := (LinearMap.separatingLeft_iff_det_ne_zero b).1 hl'
  set d₁ := (LinearMap.toMatrix₂ b b e').det
  set d₂ := (LinearMap.toMatrix₂ b b e'.flip).det
  have hd : d₁ * d₂ ≠ 0 := mul_ne_zero hd₁ hd₂
  set u := PadicInt.unitCoeff hd
  have hu := PadicInt.unitCoeff_spec hd
  refine ⟨fun y hy ↦ hr y fun x ↦ by simp [e', hy x], p ^ (d₁ * d₂).valuation,
    pow_ne_zero _ (Fact.out : p.Prime).ne_zero, fun φ ↦ ?_, fun φ ↦ ?_⟩
  · obtain ⟨c, hc⟩ := exists_bil_eq_det_smul b e' (eC.toLinearMap ∘ₗ φ)
    refine ⟨((↑u⁻¹ : ℤ_[p]) * d₂) • c, fun t ↦ eC.injective ?_⟩
    have h1 : eC (e c t) = d₁ * eC (φ t) := hc t
    simp only [map_nsmul, LinearMap.map_smul, LinearMap.smul_apply, LinearEquiv.map_smul,
      smul_eq_mul, nsmul_eq_mul]
    rw [h1]
    calc ((p ^ (d₁ * d₂).valuation : ℕ) : ℤ_[p]) * eC (φ t)
        = (↑u⁻¹ : ℤ_[p]) * (↑u * (p : ℤ_[p]) ^ (d₁ * d₂).valuation) * eC (φ t) := by
          rw [← mul_assoc, Units.inv_mul, one_mul]; push_cast; ring
      _ = _ := by rw [← hu]; ring
  · obtain ⟨c, hc⟩ := exists_bil_eq_det_smul b e'.flip (eC.toLinearMap ∘ₗ φ)
    refine ⟨((↑u⁻¹ : ℤ_[p]) * d₁) • c, fun t ↦ eC.injective ?_⟩
    have h1 : eC (e t c) = d₂ * eC (φ t) := hc t
    simp only [map_nsmul, LinearMap.map_smul, LinearEquiv.map_smul, smul_eq_mul, nsmul_eq_mul]
    rw [h1]
    calc ((p ^ (d₁ * d₂).valuation : ℕ) : ℤ_[p]) * eC (φ t)
        = (↑u⁻¹ : ℤ_[p]) * (↑u * (p : ℤ_[p]) ^ (d₁ * d₂).valuation) * eC (φ t) := by
          rw [← mul_assoc, Units.inv_mul, one_mul]; push_cast; ring
      _ = _ := by rw [← hu]; ring


/-- Division by `m` in a torsion-free module, when every value of `f` is divisible by `m`. -/
theorem exists_linearMap_nsmul_eq {T C : Type*} [AddCommGroup T] [Module ℤ_[p] T]
    [AddCommGroup C] [Module ℤ_[p] C] {m : ℕ} (hinj : Function.Injective fun z : C ↦ m • z)
    (f : T →ₗ[ℤ_[p]] C) (hf : ∀ y, ∃ z, m • z = f y) :
    ∃ φ : T →ₗ[ℤ_[p]] C, ∀ y, m • φ y = f y := by
  choose g hg using hf
  refine ⟨{ toFun := g, map_add' := fun y y' ↦ hinj ?_, map_smul' := fun r y ↦ hinj ?_ }, hg⟩
  · change m • g (y + y') = m • (g y + g y')
    rw [smul_add, hg, hg, hg, map_add]
  · change m • g (r • y) = m • (r • g y)
    rw [hg, smul_comm, hg, map_smul]

end LinearAlgebra

section Level

variable {k : Type} [Field k] [CharZero k] (A : AbVar k) (L : Type) [Field L] [Algebra k L]
  (p : ℕ) [Fact p.Prime]

/-- The torsion level `A[p^n](L̄)`, as a discrete abelian group. -/
def LevelPt (n : ℕ) : Type := TateModuleLevel p (A.Point (AlgebraicClosure L)) n

instance (n : ℕ) : AddCommGroup (LevelPt A L p n) :=
  inferInstanceAs (AddCommGroup (TateModuleLevel p _ n))

instance (n : ℕ) : TopologicalSpace (LevelPt A L p n) := ⊥

instance (n : ℕ) : DiscreteTopology (LevelPt A L p n) := ⟨rfl⟩

variable {A L p} in
/-- The underlying point of an element of `A[p^n]`. -/
abbrev LevelPt.val {n : ℕ} (x : LevelPt A L p n) : A.Point (AlgebraicClosure L) :=
  ((show TateModuleLevel p (A.Point (AlgebraicClosure L)) n from x) : A.Point _)

omit [CharZero k] [Fact p.Prime] in
variable {A L p} in
theorem LevelPt.val_injective {n : ℕ} :
    Function.Injective (LevelPt.val : LevelPt A L p n → A.Point (AlgebraicClosure L)) :=
  Subtype.val_injective

instance (n : ℕ) : DistribMulAction (Field.absoluteGaloisGroup L) (LevelPt A L p n) where
  smul σ x := TateModule.levelMap (p := p) (A.act (K := L) σ) n x
  one_smul _ := Subtype.ext (A.act_one (K := L) _)
  mul_smul σ τ _ := Subtype.ext (A.act_mul (K := L) σ τ _)
  smul_zero _ := map_zero _
  smul_add _ x y := map_add _ x y

omit [CharZero k] [Fact p.Prime] in
variable {A L p} in
theorem LevelPt.coe_smul {n : ℕ} (σ : Field.absoluteGaloisGroup L) (x : LevelPt A L p n) :
    (σ • x : LevelPt A L p n).val = A.act (K := L) σ x.val :=
  rfl

instance (n : ℕ) : ContinuousSMul (Field.absoluteGaloisGroup L) (LevelPt A L p n) := by
  refine ⟨continuous_prod_of_discrete_right.2 fun x ↦ ?_⟩
  refine IsLocallyConstant.continuous ?_
  have h := A.continuous_action (K := L) x.val
  exact IsLocallyConstant.desc _ LevelPt.val h LevelPt.val_injective

/-- **The level `A[p^n](L̄)` as a discrete representation** of `G_L` over `ℤ`. -/
abbrev levelRep (n : ℕ) : TopRep ℤ (Field.absoluteGaloisGroup L) :=
  ofDiscreteModule ℤ (Field.absoluteGaloisGroup L) (LevelPt A L p n)

/-- The projection `T_pA → A[p^n]`. -/
def levelProjHom (n : ℕ) : tateRep A L p →+ LevelPt A L p n :=
  TateModule.proj (p := p) (A := A.Point (AlgebraicClosure L)) n

omit [CharZero k] in
theorem continuous_levelProjHom (n : ℕ) : Continuous (levelProjHom A L p n) :=
  IsLocallyConstant.continuous (Y := LevelPt A L p n) (TateModule.isLocallyConstant_proj n)

/-- The projection `T_pA → A[p^n]`, as a morphism of representations over `ℤ`. -/
def levelProj (n : ℕ) : TopRep.restrictScalarsInt.obj (tateRep A L p) ⟶ levelRep A L p n :=
  TopRep.ofHom
    { toLinearMap := (levelProjHom A L p n).toIntLinearMap
      cont := continuous_levelProjHom A L p n
      isIntertwining' _ := ContinuousLinearMap.ext fun _ ↦ rfl }

theorem levelProjHom_surjective (n : ℕ) : Function.Surjective (levelProjHom A L p n) :=
  TateModule.proj_surjective (fun m ↦ TateModule.tateModuleTransition_surjective_of_natCard
    (Fact.out : p.Prime).ne_zero (card_tateModuleLevel_eq A (AlgebraicClosure L) p) m) n

variable {A L p}

omit [CharZero k] in
theorem levelProjHom_pow_nsmul (n : ℕ) (x : tateRep A L p) :
    levelProjHom A L p n (p ^ n • x) = 0 := by
  rw [map_nsmul]
  exact AddSubgroup.torsionBy.nsmul _

variable (e : TopPairing (tateRep A L p) (tateRep A L p) (cycloRep L p))

/-- `(x, y) ↦ e(x, y) mod p^n`, with values in `μ_{p^n}`. -/
def levelPairAux (n : ℕ) : tateRep A L p →+ tateRep A L p →+ MuCoeff L (p ^ n) :=
  AddMonoidHom.mk' (fun x ↦ (PadicTateTwist.proj (p := p) (K := AlgebraicClosure L) n).comp
      (e.bil x).toAddMonoidHom) fun x y ↦ AddMonoidHom.ext fun z ↦ by
    change PadicTateTwist.proj n (e.bil (x + y) z) =
      PadicTateTwist.proj n (e.bil x z) + PadicTateTwist.proj n (e.bil y z)
    rw [map_add, LinearMap.add_apply]
    exact map_add (PadicTateTwist.proj (p := p) (K := AlgebraicClosure L) n) _ _

omit [CharZero k] in
theorem levelPairAux_apply (n : ℕ) (x y : tateRep A L p) :
    levelPairAux e n x y = PadicTateTwist.proj (p := p) (K := AlgebraicClosure L) n (e.bil x y) :=
  rfl

omit [Fact p.Prime] in
theorem proj_pow_nsmul_cyclo (n : ℕ) (z : PadicTateTwist p (AlgebraicClosure L)) :
    PadicTateTwist.proj (p := p) (K := AlgebraicClosure L) n (p ^ n • z) = 0 := by
  rw [PadicTateTwist.proj_def, map_nsmul, AddSubgroup.torsionBy.nsmul, map_zero]

omit [CharZero k] in
theorem levelPairAux_eq_zero_left {n : ℕ} {x : tateRep A L p} (hx : levelProjHom A L p n x = 0)
    (y : tateRep A L p) : levelPairAux e n x y = 0 := by
  obtain ⟨x', hx'⟩ := exists_pow_nsmul_eq_of_proj_eq_zero (p := p) (k := n)
    (x := (x : TateMod A L p)) hx
  have hxx : x = p ^ n • (show tateRep A L p from x') := hx'.symm
  rw [hxx, levelPairAux_apply, map_nsmul, LinearMap.smul_apply]
  exact proj_pow_nsmul_cyclo n _

omit [CharZero k] in
theorem levelPairAux_eq_zero_right {n : ℕ} {y : tateRep A L p} (hy : levelProjHom A L p n y = 0)
    (x : tateRep A L p) : levelPairAux e n x y = 0 := by
  obtain ⟨y', hy'⟩ := exists_pow_nsmul_eq_of_proj_eq_zero (p := p) (k := n)
    (x := (y : TateMod A L p)) hy
  have hyy : y = p ^ n • (show tateRep A L p from y') := hy'.symm
  rw [hyy, levelPairAux_apply, map_nsmul]
  exact proj_pow_nsmul_cyclo n _

/-- A lift of a point of `A[p^n]` to `T_pA`. -/
def levelLift (n : ℕ) (a : LevelPt A L p n) : tateRep A L p :=
  Function.surjInv (levelProjHom_surjective A L p n) a

theorem levelProjHom_levelLift (n : ℕ) (a : LevelPt A L p n) :
    levelProjHom A L p n (levelLift n a) = a :=
  Function.surjInv_eq (levelProjHom_surjective A L p n) a

theorem levelPairAux_levelLift (n : ℕ) (x y : tateRep A L p) :
    levelPairAux e n (levelLift n (levelProjHom A L p n x)) (levelLift n (levelProjHom A L p n y)) =
      levelPairAux e n x y := by
  have h1 : levelProjHom A L p n (levelLift n (levelProjHom A L p n x) - x) = 0 := by
    rw [map_sub, levelProjHom_levelLift, sub_self]
  have h2 : levelProjHom A L p n (levelLift n (levelProjHom A L p n y) - y) = 0 := by
    rw [map_sub, levelProjHom_levelLift, sub_self]
  have e1 := levelPairAux_eq_zero_left e h1 (levelLift n (levelProjHom A L p n y))
  have e2 := levelPairAux_eq_zero_right e h2 x
  rw [map_sub, AddMonoidHom.sub_apply, sub_eq_zero] at e1
  rw [map_sub, sub_eq_zero] at e2
  rw [e1, e2]

/-- **The pairing `e mod p^n`** on `A[p^n]`, with values in `μ_{p^n}`. -/
def levelPairHom (n : ℕ) : LevelPt A L p n →+ LevelPt A L p n →+ MuCoeff L (p ^ n) :=
  AddMonoidHom.mk' (fun a ↦ AddMonoidHom.mk' (fun b ↦ levelPairAux e n (levelLift n a)
      (levelLift n b)) fun b b' ↦ by
        conv_lhs => rw [← levelProjHom_levelLift n b, ← levelProjHom_levelLift n b', ← map_add,
          ← levelProjHom_levelLift n a, levelPairAux_levelLift]
        rw [map_add])
    fun a a' ↦ AddMonoidHom.ext fun b ↦ by
      change levelPairAux e n (levelLift n (a + a')) (levelLift n b) =
        levelPairAux e n (levelLift n a) (levelLift n b) +
          levelPairAux e n (levelLift n a') (levelLift n b)
      conv_lhs => rw [← levelProjHom_levelLift n a, ← levelProjHom_levelLift n a', ← map_add,
        ← levelProjHom_levelLift n b, levelPairAux_levelLift]
      rw [map_add, AddMonoidHom.add_apply]

theorem levelPairHom_levelProjHom (n : ℕ) (x y : tateRep A L p) :
    levelPairHom e n (levelProjHom A L p n x) (levelProjHom A L p n y) =
      PadicTateTwist.proj (p := p) (K := AlgebraicClosure L) n (e.bil x y) :=
  levelPairAux_levelLift e n x y

omit [CharZero k] in
theorem levelRep_ρ_levelProjHom (n : ℕ) (g : Field.absoluteGaloisGroup L) (x : tateRep A L p) :
    (levelRep A L p n).ρ g (levelProjHom A L p n x) =
      levelProjHom A L p n ((tateRep A L p).ρ g x) :=
  LevelPt.val_injective (proj_tateRep g x n).symm

theorem proj_cycloRep_ρ (n : ℕ) (g : Field.absoluteGaloisGroup L) (z : cycloRep L p) :
    PadicTateTwist.proj (p := p) (K := AlgebraicClosure L) n ((cycloRep L p).ρ g z) =
      (muRep L (p ^ n)).ρ g (PadicTateTwist.proj (p := p) (K := AlgebraicClosure L) n z) :=
  TopRep.hom_comm_apply (cycloToMu L p n) g z

/-- **The pairing `e mod p^n`** on `A[p^n]`, as a coefficient pairing over `ℤ`. -/
def levelPair (n : ℕ) : TopPairing (levelRep A L p n) (levelRep A L p n) (muRep L (p ^ n)) where
  bil := LinearMap.mk₂ ℤ (fun a b ↦ levelPairHom e n a b)
    (fun a a' b ↦ DFunLike.congr_fun (map_add (levelPairHom e n) a a') b)
    (fun c a b ↦ DFunLike.congr_fun (map_zsmul (levelPairHom e n) c a) b)
    (fun a b b' ↦ map_add _ _ _) (fun c a b ↦ map_zsmul _ _ _)
  cont := continuous_of_discreteTopology
  equivariant g a b := by
    obtain ⟨x, rfl⟩ := levelProjHom_surjective A L p n a
    obtain ⟨y, rfl⟩ := levelProjHom_surjective A L p n b
    show levelPairHom e n ((levelRep A L p n).ρ g (levelProjHom A L p n x))
        ((levelRep A L p n).ρ g (levelProjHom A L p n y)) =
      (muRep L (p ^ n)).ρ g (levelPairHom e n (levelProjHom A L p n x) (levelProjHom A L p n y))
    rw [levelRep_ρ_levelProjHom, levelRep_ρ_levelProjHom, levelPairHom_levelProjHom,
      levelPairHom_levelProjHom, e.equivariant, proj_cycloRep_ρ]

theorem levelPair_bil (n : ℕ) (x y : tateRep A L p) :
    (levelPair e n).bil (levelProjHom A L p n x) (levelProjHom A L p n y) =
      PadicTateTwist.proj (p := p) (K := AlgebraicClosure L) n (e.bil x y) :=
  levelPairHom_levelProjHom e n x y

theorem levelPairHom_smul (n : ℕ) (g : Field.absoluteGaloisGroup L) (a b : LevelPt A L p n) :
    levelPairHom e n (g • a) (g • b) = (muRep L (p ^ n)).ρ g (levelPairHom e n a b) :=
  (levelPair e n).equivariant g a b

/-- The left kernel of `e mod p^n`. -/
abbrev leftKer (n : ℕ) : AddSubgroup (LevelPt A L p n) := (levelPairHom e n).ker

/-- The right kernel of `e mod p^n`. -/
abbrev rightKer (n : ℕ) : AddSubgroup (LevelPt A L p n) := (levelPairHom e n).flip.ker

theorem leftKer_stable (n : ℕ) :
    ∀ g : Field.absoluteGaloisGroup L, ∀ a ∈ leftKer e n, g • a ∈ leftKer e n := by
  intro g a ha
  rw [AddMonoidHom.mem_ker] at ha ⊢
  refine AddMonoidHom.ext fun b ↦ ?_
  have h := levelPairHom_smul e n g a (g⁻¹ • b)
  rw [smul_inv_smul, ha, AddMonoidHom.zero_apply] at h
  exact h.trans (map_zero _)

theorem rightKer_stable (n : ℕ) :
    ∀ g : Field.absoluteGaloisGroup L, ∀ b ∈ rightKer e n, g • b ∈ rightKer e n := by
  intro g b hb
  rw [AddMonoidHom.mem_ker] at hb ⊢
  refine AddMonoidHom.ext fun a ↦ ?_
  have h := levelPairHom_smul e n g (g⁻¹ • a) b
  have hb' : levelPairHom e n (g⁻¹ • a) b = 0 := DFunLike.congr_fun hb (g⁻¹ • a)
  rw [smul_inv_smul, hb'] at h
  exact h.trans (map_zero _)

instance (n : ℕ) : SeparatelyContinuousAdd (LevelPt A L p n) := inferInstance

instance (n : ℕ) : DistribMulAction (Field.absoluteGaloisGroup L) (LevelPt A L p n ⧸ leftKer e n) :=
  (leftKer e n).quotientDistribMulAction (leftKer_stable e n)

instance (n : ℕ) :
    DistribMulAction (Field.absoluteGaloisGroup L) (LevelPt A L p n ⧸ rightKer e n) :=
  (rightKer e n).quotientDistribMulAction (rightKer_stable e n)

instance (n : ℕ) : DiscreteTopology (LevelPt A L p n ⧸ leftKer e n) :=
  QuotientAddGroup.discreteTopology (isOpen_discrete _)

instance (n : ℕ) : DiscreteTopology (LevelPt A L p n ⧸ rightKer e n) :=
  QuotientAddGroup.discreteTopology (isOpen_discrete _)

instance (n : ℕ) :
    ContinuousSMul (Field.absoluteGaloisGroup L) (LevelPt A L p n ⧸ leftKer e n) :=
  (leftKer e n).quotientDistribMulAction_continuousSMul (leftKer_stable e n)

instance (n : ℕ) :
    ContinuousSMul (Field.absoluteGaloisGroup L) (LevelPt A L p n ⧸ rightKer e n) :=
  (rightKer e n).quotientDistribMulAction_continuousSMul (rightKer_stable e n)

/-- `A[p^n]` modulo the left kernel of `e mod p^n`. -/
abbrev leftRep (n : ℕ) : TopRep ℤ (Field.absoluteGaloisGroup L) :=
  ofDiscreteModule ℤ (Field.absoluteGaloisGroup L) (LevelPt A L p n ⧸ leftKer e n)

/-- `A[p^n]` modulo the right kernel of `e mod p^n`. -/
abbrev rightRep (n : ℕ) : TopRep ℤ (Field.absoluteGaloisGroup L) :=
  ofDiscreteModule ℤ (Field.absoluteGaloisGroup L) (LevelPt A L p n ⧸ rightKer e n)

/-- The projection onto `leftRep`. -/
def leftMk (n : ℕ) : levelRep A L p n ⟶ leftRep e n :=
  TopRep.ofHom
    { toLinearMap := (QuotientAddGroup.mk' (leftKer e n)).toIntLinearMap
      cont := continuous_of_discreteTopology
      isIntertwining' _ := ContinuousLinearMap.ext fun _ ↦ rfl }

/-- The projection onto `rightRep`. -/
def rightMk (n : ℕ) : levelRep A L p n ⟶ rightRep e n :=
  TopRep.ofHom
    { toLinearMap := (QuotientAddGroup.mk' (rightKer e n)).toIntLinearMap
      cont := continuous_of_discreteTopology
      isIntertwining' _ := ContinuousLinearMap.ext fun _ ↦ rfl }

variable {e} in
/-- The kernels of `e mod p^n` are killed by one integer `N`, independent of `n`. -/
theorem exists_nsmul_eq_zero_of_mem_ker (he : ∀ x, (∀ y, e.bil x y = 0) → x = 0) :
    ∃ N : ℕ, N ≠ 0 ∧ ∀ n, (∀ a ∈ leftKer e n, N • a = 0) ∧ (∀ b ∈ rightKer e n, N • b = 0) := by
  have hcard := card_tateModuleLevel_eq A (AlgebraicClosure L) p
  have : Module.Free ℤ_[p] (tateRep A L p) :=
    (TateModule.free_of_natCard hcard : Module.Free ℤ_[p] (TateMod A L p))
  have : Module.Finite ℤ_[p] (tateRep A L p) :=
    (TateModule.finite_of_natCard hcard : Module.Finite ℤ_[p] (TateMod A L p))
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  have : CharZero (AlgebraicClosure L) :=
    charZero_of_injective_algebraMap (algebraMap L (AlgebraicClosure L)).injective
  have : NeZero (p : AlgebraicClosure L) :=
    ⟨Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero⟩
  obtain ⟨eC₀⟩ := PadicTateTwist.nonempty_linearEquiv p (AlgebraicClosure L)
  let eC : cycloRep L p ≃ₗ[ℤ_[p]] ℤ_[p] := eC₀
  obtain ⟨hr, N, hN, hNl, hNr⟩ := exists_nsmul_eq_bil eC e.bil he
  have hinj (n : ℕ) : Function.Injective fun z : cycloRep L p ↦ p ^ n • z := by
    intro z z' h
    apply eC.injective
    have h' : eC (p ^ n • z) = eC (p ^ n • z') := congrArg eC h
    rw [map_nsmul, map_nsmul] at h'
    exact nsmul_right_injective (pow_ne_zero n (Fact.out : p.Prime).ne_zero) h'
  have hdiv (n : ℕ) (z : PadicTateTwist p (AlgebraicClosure L))
      (hz : PadicTateTwist.proj (p := p) (K := AlgebraicClosure L) n z = 0) :
      ∃ w : PadicTateTwist p (AlgebraicClosure L), p ^ n • w = z := by
    rw [PadicTateTwist.proj_def] at hz
    exact exists_pow_nsmul_eq_of_proj_eq_zero
      ((AddEquiv.map_eq_zero_iff _).1 hz)
  refine ⟨N, hN, fun n ↦ ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩⟩
  · obtain ⟨x, rfl⟩ := levelProjHom_surjective A L p n a
    have hxy (y : tateRep A L p) :
        ∃ z : cycloRep L p, p ^ n • z = e.bil x y := by
      refine hdiv n _ ?_
      rw [← levelPairHom_levelProjHom, (AddMonoidHom.mem_ker).1 ha, AddMonoidHom.zero_apply]
    obtain ⟨φ, hφ⟩ := exists_linearMap_nsmul_eq (hinj n) (e.bil x) hxy
    obtain ⟨c, hc⟩ := hNl φ
    have hx : N • x = p ^ n • c := by
      refine sub_eq_zero.1 (he _ fun t ↦ ?_)
      have h : N • e.bil x t = p ^ n • e.bil c t :=
        (congrArg (N • ·) (hφ t)).symm.trans ((smul_comm N (p ^ n) (φ t)).trans
          (congrArg (p ^ n • ·) (hc t)))
      rw [map_sub, LinearMap.sub_apply, sub_eq_zero, map_nsmul, map_nsmul]
      exact h
    rw [← map_nsmul, hx, levelProjHom_pow_nsmul]
  · obtain ⟨y, rfl⟩ := levelProjHom_surjective A L p n b
    have hxy (x : tateRep A L p) :
        ∃ z : cycloRep L p, p ^ n • z = e.bil.flip y x := by
      refine hdiv n _ ?_
      rw [LinearMap.flip_apply, ← levelPairHom_levelProjHom]
      exact DFunLike.congr_fun ((AddMonoidHom.mem_ker).1 hb) _
    obtain ⟨φ, hφ⟩ := exists_linearMap_nsmul_eq (hinj n) (e.bil.flip y) hxy
    obtain ⟨c, hc⟩ := hNr φ
    have hy : N • y = p ^ n • c := by
      refine sub_eq_zero.1 (hr _ fun t ↦ ?_)
      have h : N • e.bil t y = p ^ n • e.bil t c :=
        (congrArg (N • ·) (hφ t)).symm.trans ((smul_comm N (p ^ n) (φ t)).trans
          (congrArg (p ^ n • ·) (hc t)))
      rw [map_sub, sub_eq_zero, map_nsmul, map_nsmul]
      exact h
    rw [← map_nsmul, hy, levelProjHom_pow_nsmul]

/-- Multiplication by `N`, from `leftRep` back to `A[p^n]`. -/
def leftMul (n N : ℕ) (hN : ∀ a ∈ leftKer e n, N • a = 0) : leftRep e n ⟶ levelRep A L p n :=
  TopRep.ofHom
    { toLinearMap := (QuotientAddGroup.lift (leftKer e n) (N • AddMonoidHom.id _)
        fun a ha ↦ AddMonoidHom.mem_ker.2 (hN a ha)).toIntLinearMap
      cont := continuous_of_discreteTopology
      isIntertwining' g := ContinuousLinearMap.ext fun a ↦ by
        induction a using QuotientAddGroup.induction_on with
        | H a => exact (smul_comm g N a).symm }

/-- Multiplication by `N`, from `rightRep` back to `A[p^n]`. -/
def rightMul (n N : ℕ) (hN : ∀ b ∈ rightKer e n, N • b = 0) : rightRep e n ⟶ levelRep A L p n :=
  TopRep.ofHom
    { toLinearMap := (QuotientAddGroup.lift (rightKer e n) (N • AddMonoidHom.id _)
        fun b hb ↦ AddMonoidHom.mem_ker.2 (hN b hb)).toIntLinearMap
      cont := continuous_of_discreteTopology
      isIntertwining' g := ContinuousLinearMap.ext fun b ↦ by
        induction b using QuotientAddGroup.induction_on with
        | H b => exact (smul_comm g N b).symm }

theorem leftMk_leftMul (n N : ℕ) (hN : ∀ a ∈ leftKer e n, N • a = 0) :
    leftMk e n ≫ leftMul e n N hN = (N : ℤ) • 𝟙 _ := by
  ext a
  exact (natCast_zsmul a N).symm

theorem rightMul_rightMk (n N : ℕ) (hN : ∀ b ∈ rightKer e n, N • b = 0) :
    rightMul e n N hN ≫ rightMk e n = (N : ℤ) • 𝟙 _ := by
  ext b
  induction b using QuotientAddGroup.induction_on with
  | H b => exact (natCast_zsmul (b : LevelPt A L p n ⧸ rightKer e n) N).symm

/-- `e mod p^n` on the quotients by its kernels. -/
def quotPairHom (n : ℕ) :
    LevelPt A L p n ⧸ leftKer e n →+ LevelPt A L p n ⧸ rightKer e n →+ MuCoeff L (p ^ n) :=
  QuotientAddGroup.lift (leftKer e n)
    (QuotientAddGroup.lift (rightKer e n) (levelPairHom e n).flip le_rfl).flip fun a ha ↦ by
      refine AddMonoidHom.ext fun b ↦ ?_
      induction b using QuotientAddGroup.induction_on with
      | H b => exact DFunLike.congr_fun ((AddMonoidHom.mem_ker).1 ha) b

theorem quotPairHom_mk (n : ℕ) (a b : LevelPt A L p n) :
    quotPairHom e n (a : LevelPt A L p n ⧸ leftKer e n) (b : LevelPt A L p n ⧸ rightKer e n) =
      levelPairHom e n a b :=
  rfl

/-- **The perfect pairing** induced by `e mod p^n` on the quotients by its kernels. -/
def quotPair (n : ℕ) : TopPairing (leftRep e n) (rightRep e n) (muRep L (p ^ n)) where
  bil := LinearMap.mk₂ ℤ (fun a b ↦ quotPairHom e n a b)
    (fun a a' b ↦ DFunLike.congr_fun (map_add (quotPairHom e n) a a') b)
    (fun c a b ↦ DFunLike.congr_fun (map_zsmul (quotPairHom e n) c a) b)
    (fun a b b' ↦ map_add _ _ _) (fun c a b ↦ map_zsmul _ _ _)
  cont := continuous_of_discreteTopology
  equivariant g a b := by
    induction a using QuotientAddGroup.induction_on with
    | H a =>
      induction b using QuotientAddGroup.induction_on with
      | H b => exact levelPairHom_smul e n g a b

theorem quotPair_left (n : ℕ) (a : leftRep e n) (ha : ∀ b, (quotPair e n).bil a b = 0) : a = 0 := by
  induction a using QuotientAddGroup.induction_on with
  | H a =>
    refine (QuotientAddGroup.eq_zero_iff a).2
      ((AddMonoidHom.mem_ker).2 (AddMonoidHom.ext fun b ↦ ?_))
    exact ha (b : LevelPt A L p n ⧸ rightKer e n)

theorem quotPair_right (n : ℕ) (b : rightRep e n) (hb : ∀ a, (quotPair e n).bil a b = 0) :
    b = 0 := by
  induction b using QuotientAddGroup.induction_on with
  | H b =>
    refine (QuotientAddGroup.eq_zero_iff b).2
      ((AddMonoidHom.mem_ker).2 (AddMonoidHom.ext fun a ↦ ?_))
    exact hb (a : LevelPt A L p n ⧸ leftKer e n)

theorem quotPair_bil (n : ℕ) (a b : LevelPt A L p n) :
    (quotPair e n).bil (leftMk e n a) (rightMk e n b) = (levelPair e n).bil a b :=
  rfl

end Level

/-! ### Uniform bounds for `H²(G_L, A[p^n])` -/

section LevelH2

variable {k : Type} [Field k] [CharZero k] (A : AbVar k) (L : Type) [Field L] [Algebra k L]
  [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [CharZero L]
  (p : ℕ) [Fact p.Prime]

omit [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [CharZero L] in
/-- `A[p^n](L̄)` is finite, of order `p^{nr}` (`AV.tate_card`). -/
theorem finite_levelPt (n : ℕ) : Finite (LevelPt A L p n) := by
  obtain ⟨r, hr⟩ := AV.tate_card A (AlgebraicClosure L) p
  refine Nat.finite_of_card_ne_zero ?_
  rw [show Nat.card (LevelPt A L p n) = (p ^ n) ^ r from hr n]
  exact pow_ne_zero _ (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)

/-- **One integer kills the `G_L`-equivariant homomorphisms `A[p^n](L̄) → μ_{p^n}`, for every
`n`.** Take a Tate form `e` (`exists_topPairing_tateRep`) and `N` killing the kernels of
`e mod p^n` for all `n` (`exists_nsmul_eq_zero_of_mem_ker`). On the quotients by its kernels,
`e mod p^n` is perfect (`quotPair`), so by counting (`natCard_addMonoidHom_of_addEquiv_zmod`)
`N φ = e(·, b) mod p^n` for some `b ∈ A[p^n]`. Equivariance of `φ` puts `σ b - b` in the right
kernel, so `N b` is fixed by `G_L`: it is an `L`-rational point, killed by the integer `m` of
`exists_nsmul_eq_zero_local_torsion`. Hence `m N² φ = 0`. -/
theorem exists_nsmul_eq_zero_of_equivariant :
    ∃ m : ℕ, m ≠ 0 ∧ ∀ (n : ℕ) (φ : LevelPt A L p n →+ (muRep L (p ^ n)).V),
      (∀ (g : Field.absoluteGaloisGroup L) (a : LevelPt A L p n),
        φ (g • a) = (muRep L (p ^ n)).ρ g (φ a)) → m • φ = 0 := by
  obtain ⟨e, he⟩ := exists_topPairing_tateRep A L p
  obtain ⟨N, hN0, hN⟩ := exists_nsmul_eq_zero_of_mem_ker he
  obtain ⟨m, hm0, hm⟩ := exists_nsmul_eq_zero_local_torsion A L p
  refine ⟨m * N * N, mul_ne_zero (mul_ne_zero hm0 hN0) hN0, fun n φ hφ ↦ ?_⟩
  let φ' : LevelPt A L p n →+ MuCoeff L (p ^ n) := φ
  have := finite_levelPt A L p n
  have : NeZero ((p ^ n : ℕ) : L) :=
    ⟨Nat.cast_ne_zero.2 (pow_ne_zero n (Fact.out : p.Prime).ne_zero)⟩
  have : NeZero (p ^ n) := ⟨pow_ne_zero n (Fact.out : p.Prime).ne_zero⟩
  obtain ⟨eμ⟩ := nonempty_muCoeff_addEquiv_zmod (L := L) (p ^ n)
  have : Finite (MuCoeff L (p ^ n)) := Finite.of_equiv _ eμ.symm.toEquiv
  have : Finite (LevelPt A L p n ⧸ leftKer e n →+ MuCoeff L (p ^ n)) :=
    Finite.of_injective _ DFunLike.coe_injective
  have : Finite (LevelPt A L p n ⧸ rightKer e n →+ MuCoeff L (p ^ n)) :=
    Finite.of_injective _ DFunLike.coe_injective
  have hpn (a : LevelPt A L p n) : p ^ n • a = 0 := AddSubgroup.torsionBy.nsmul a
  have hX (x : LevelPt A L p n ⧸ leftKer e n) : p ^ n • x = 0 := by
    induction x using QuotientAddGroup.induction_on with
    | H a => rw [← QuotientAddGroup.mk_nsmul, hpn, QuotientAddGroup.mk_zero]
  have hY (y : LevelPt A L p n ⧸ rightKer e n) : p ^ n • y = 0 := by
    induction y using QuotientAddGroup.induction_on with
    | H b => rw [← QuotientAddGroup.mk_nsmul, hpn, QuotientAddGroup.mk_zero]
  have hl : Function.Injective (quotPairHom e n) :=
    (injective_iff_map_eq_zero _).2 fun x hx ↦ quotPair_left e n x fun y ↦ DFunLike.congr_fun hx y
  have hr : Function.Injective (quotPairHom e n).flip :=
    (injective_iff_map_eq_zero _).2 fun y hy ↦
      quotPair_right e n y fun x ↦ DFunLike.congr_fun hy x
  have hcard : Nat.card (LevelPt A L p n ⧸ leftKer e n →+ MuCoeff L (p ^ n)) ≤
      Nat.card (LevelPt A L p n ⧸ rightKer e n) := by
    rw [natCard_addMonoidHom_of_addEquiv_zmod eμ hX]
    calc Nat.card (LevelPt A L p n ⧸ leftKer e n)
        ≤ Nat.card (LevelPt A L p n ⧸ rightKer e n →+ MuCoeff L (p ^ n)) :=
          Nat.card_le_card_of_injective _ hl
      _ = _ := natCard_addMonoidHom_of_addEquiv_zmod eμ hY
  let ψ : LevelPt A L p n ⧸ leftKer e n →+ MuCoeff L (p ^ n) :=
    QuotientAddGroup.lift (leftKer e n) (N • φ') fun a ha ↦ AddMonoidHom.mem_ker.2 (by
      rw [AddMonoidHom.nsmul_apply, ← map_nsmul, (hN n).1 a ha, map_zero])
  obtain ⟨y, hy⟩ := (hr.bijective_of_nat_card_le hcard).2 ψ
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective y
  have hb (a : LevelPt A L p n) : levelPairHom e n a b = N • φ' a :=
    DFunLike.congr_fun hy (a : LevelPt A L p n ⧸ leftKer e n)
  have hinv (g : Field.absoluteGaloisGroup L) : g • (N • b) = N • b := by
    have hk : g • b - b ∈ rightKer e n := by
      rw [AddMonoidHom.mem_ker]
      refine AddMonoidHom.ext fun a ↦ ?_
      change levelPairHom e n a (g • b - b) = 0
      have h1 := levelPairHom_smul e n g (g⁻¹ • a) b
      rw [smul_inv_smul] at h1
      have h3 : φ a = (muRep L (p ^ n)).ρ g (φ (g⁻¹ • a)) := by
        rw [← hφ, smul_inv_smul]
      have h4 : (muRep L (p ^ n)).ρ g (levelPairHom e n (g⁻¹ • a) b) = N • φ a := by
        rw [h3]
        exact (congrArg ((muRep L (p ^ n)).ρ g) (hb _)).trans (map_nsmul _ _ _)
      have h2 : (muRep L (p ^ n)).ρ g (levelPairHom e n (g⁻¹ • a) b) = levelPairHom e n a b :=
        h4.trans (hb a).symm
      rw [map_sub, h1, h2, sub_self]
    have h3 := (hN n).2 _ hk
    rwa [smul_sub, sub_eq_zero, smul_comm] at h3
  obtain ⟨Q, hQ⟩ := A.descent (K := L) (N • b).val fun σ ↦
    (LevelPt.coe_smul σ (N • b)).symm.trans (congrArg LevelPt.val (hinv σ))
  have hQn : p ^ n • Q = 0 := by
    apply A.map_injective (toClosure k L)
    rw [map_nsmul, hQ, map_zero]
    exact AddSubgroup.torsionBy.nsmul_iff.mp
      (show TateModuleLevel p (A.Point (AlgebraicClosure L)) n from N • b).property
  have hmb : m • N • b = 0 := by
    apply LevelPt.val_injective
    change ((m • (show TateModuleLevel p (A.Point (AlgebraicClosure L)) n from N • b) :
      TateModuleLevel p (A.Point (AlgebraicClosure L)) n) : A.Point (AlgebraicClosure L)) = 0
    rw [AddSubgroup.coe_nsmul]
    change m • (N • b).val = 0
    rw [← hQ, ← map_nsmul, hm n Q hQn, map_zero]
  refine AddMonoidHom.ext fun a ↦ ?_
  rw [AddMonoidHom.nsmul_apply, AddMonoidHom.zero_apply, ← smul_smul, ← smul_smul]
  change m • N • (N • φ' a) = 0
  rw [← hb, ← map_nsmul, ← map_nsmul, hmb, map_zero]

attribute [local instance] TopRep.distribMulAction in
/-- **One integer kills `H²(G_L, A[p^n])` for every `n`, and the orders of these groups are
bounded.** By duality against the Cartier dual
(`nonempty_continuousCohomology_two_addEquiv_equivariantHom`), `H²(G_L, A[p^n])` is the character
group of the `G_L`-equivariant homomorphisms `A[p^n] → μ_{p^n}`, which one integer `m` kills
(`exists_nsmul_eq_zero_of_equivariant`). Such a homomorphism factors through `A[p^n]/m A[p^n]`,
whose order is that of `A[p^n][m] ⊆ A(L̄)[m]`; this bounds the orders independently of `n`. -/
theorem exists_nsmul_eq_zero_and_card_le_H2_levelZ :
    ∃ m : ℕ, m ≠ 0 ∧ ∃ B : ℕ, ∀ n,
      (∀ x : continuousCohomology 2 (TateLevels.levelZ A L p n), m • x = 0) ∧
        Nat.card (continuousCohomology 2 (TateLevels.levelZ A L p n)) ≤ B := by
  obtain ⟨m, hm0, hm⟩ := exists_nsmul_eq_zero_of_equivariant A L p
  let S := {x : A.Point (AlgebraicClosure L) | m • x = 0}
  have : Finite S := (PowAPI.finite A (AlgebraicClosure L) (Nat.pos_of_ne_zero hm0)).to_subtype
  let T := {u : AddCircle (1 : ℚ) | m • u = 0}
  have : Finite T := (AddCircle.finite_torsion (1 : ℚ) (Nat.pos_of_ne_zero hm0)).to_subtype
  refine ⟨m, hm0, Nat.card T ^ Nat.card S, fun n ↦ ?_⟩
  have := finite_levelPt A L p n
  have : NeZero ((p ^ n : ℕ) : L) :=
    ⟨Nat.cast_ne_zero.2 (pow_ne_zero n (Fact.out : p.Prime).ne_zero)⟩
  have : NeZero (p ^ n) := ⟨pow_ne_zero n (Fact.out : p.Prime).ne_zero⟩
  obtain ⟨eμ⟩ := nonempty_muCoeff_addEquiv_zmod (L := L) (p ^ n)
  have hpn (a : LevelPt A L p n) : p ^ n • a = 0 := AddSubgroup.torsionBy.nsmul a
  have : DiscreteTopology (TateLevels.rep A L p n).V :=
    inferInstanceAs (DiscreteTopology (TateLevels.Level A L p n))
  have hEq : levelRep A L p n = TateLevels.levelZ A L p n :=
    ofDiscreteModule_eq_restrictScalarsInt_obj (TateLevels.rep A L p n)
  rw [← hEq]
  obtain ⟨d⟩ := nonempty_continuousCohomology_two_addEquiv_equivariantHom (L := L)
    (LevelPt A L p n) hpn
  let E := equivariantHom (levelRep A L p n) (p ^ n)
  have hE (φ : E) : m • φ = 0 := Subtype.ext (hm n φ.1 φ.2)
  have hχ (χ : E →+ AddCircle (1 : ℚ)) : m • χ = 0 :=
    AddMonoidHom.ext fun φ ↦ by rw [AddMonoidHom.nsmul_apply, ← map_nsmul, hE, map_zero]; rfl
  refine ⟨fun x ↦ d.injective ?_, ?_⟩
  · rw [map_nsmul, map_zero, hχ]
  -- the order of `E`
  let R := (nsmulAddMonoidHom (α := LevelPt A L p n) m).range
  let K := (nsmulAddMonoidHom (α := LevelPt A L p n) m).ker
  let Φ : E → (LevelPt A L p n ⧸ R →+ (muRep L (p ^ n)).V) := fun φ ↦
    QuotientAddGroup.lift R φ.1 (by
      rintro _ ⟨y, rfl⟩
      refine AddMonoidHom.mem_ker.2 ?_
      rw [nsmulAddMonoidHom_apply]
      exact (map_nsmul φ.1 m y).trans (DFunLike.congr_fun (congrArg Subtype.val (hE φ)) y))
  have hΦ : Function.Injective Φ := fun φ ψ h ↦
    Subtype.ext (AddMonoidHom.ext fun a ↦
      DFunLike.congr_fun h (QuotientAddGroup.mk (a : LevelPt A L p n)))
  have : Finite (muRep L (p ^ n)).V := Finite.of_equiv _ eμ.symm.toEquiv
  have : Finite (LevelPt A L p n ⧸ R →+ (muRep L (p ^ n)).V) :=
    Finite.of_injective _ DFunLike.coe_injective
  have hQ (x : LevelPt A L p n ⧸ R) : p ^ n • x = 0 := by
    induction x using QuotientAddGroup.induction_on with
    | H a => rw [← QuotientAddGroup.mk_nsmul, hpn, QuotientAddGroup.mk_zero]
  have hR := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup R
  have hK := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup K
  rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivRange
    (nsmulAddMonoidHom (α := LevelPt A L p n) m)).toEquiv] at hK
  have hRpos : 0 < Nat.card R := Nat.card_pos
  have hQK : Nat.card (LevelPt A L p n ⧸ R) = Nat.card K :=
    Nat.eq_of_mul_eq_mul_right hRpos (by rw [← hR, hK, mul_comm])
  have hKS : Nat.card K ≤ Nat.card S :=
    Nat.card_le_card_of_injective (fun x ↦ ⟨LevelPt.val (x.1 : LevelPt A L p n),
      congrArg LevelPt.val (x.2 : m • (x.1 : LevelPt A L p n) = 0)⟩)
      fun x y h ↦ Subtype.ext (LevelPt.val_injective (congrArg Subtype.val h :))
  have hES : Nat.card E ≤ Nat.card S := by
    calc Nat.card E ≤ Nat.card (LevelPt A L p n ⧸ R →+ (muRep L (p ^ n)).V) :=
          Nat.card_le_card_of_injective Φ hΦ
      _ = Nat.card (LevelPt A L p n ⧸ R) := natCard_addMonoidHom_of_addEquiv_zmod eμ hQ
      _ ≤ Nat.card S := hQK ▸ hKS
  have : Finite E := Finite.of_injective Φ hΦ
  have : Nonempty T := ⟨⟨0, smul_zero m⟩⟩
  rw [Nat.card_congr d.toEquiv]
  calc Nat.card (E →+ AddCircle (1 : ℚ)) ≤ Nat.card (E → T) :=
        Nat.card_le_card_of_injective (fun χ φ ↦ ⟨χ φ, by
          change m • χ φ = 0
          rw [← AddMonoidHom.nsmul_apply, hχ, AddMonoidHom.zero_apply]⟩)
          fun χ χ' h ↦ AddMonoidHom.ext fun φ ↦ congrArg Subtype.val (congrFun h φ)
    _ = Nat.card T ^ Nat.card E := Nat.card_fun
    _ ≤ Nat.card T ^ Nat.card S :=
        Nat.pow_le_pow_right (Nat.card_pos (α := T)) hES

/-- **Standard result.** A common annihilator for local cohomology in degree two, obtained at
finite levels (`exists_nsmul_eq_zero_and_card_le_H2_levelZ`) and then applied to the Tate module,
whose classes are detected by the finite levels (`TateLevels.eq_zero_of_forall_proj_eq_zero`). -/
theorem _root_.SectionConjecture.Standard.exists_annihilator_tateRep_H2 :
    ∃ m : ℕ, m ≠ 0 ∧ ∀ x : continuousCohomology 2 (tateRep A L p), m • x = 0 := by
  obtain ⟨m, hm, _, h⟩ := exists_nsmul_eq_zero_and_card_le_H2_levelZ A L p
  refine ⟨m, hm, fun x ↦ ?_⟩
  apply (restrictScalarsIntEquiv (tateRep A L p) 2).symm.injective
  rw [map_zero, map_nsmul]
  refine TateLevels.eq_zero_of_forall_proj_eq_zero A L p _ fun n ↦ ?_
  rw [map_nsmul]
  exact (h n).1 _

/-- **Standard result.** `H²(G_L, T_pA)` is torsion. Finite local Tate duality (J. S. Milne,
*Arithmetic Duality Theorems*, 2nd ed., I, Corollary 2.3) bounds the exponents at all levels
(`exists_annihilator_tateRep_H2`). The finite-level projections detect classes by finiteness of
local `H¹` with finite coefficients. -/
theorem _root_.SectionConjecture.Standard.exists_nsmul_eq_zero_tateRep_H2
    (x : continuousCohomology 2 (tateRep A L p)) : ∃ m : ℕ, m ≠ 0 ∧ m • x = 0 := by
  obtain ⟨m, hm, h⟩ := exists_annihilator_tateRep_H2 A L p
  exact ⟨m, hm, h x⟩

end LevelH2

section FiniteDuality

variable {L : Type} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [CharZero L]

/-- **Standard result.** Local Tate duality for finite modules: for finite discrete
`G_L`-modules `M`, `M'` and an equivariant pairing `β : M × M' → μ_n` that is nondegenerate on
both sides (so `M' ≅ Hom(M, μ_n)`), the cup product pairing
`H¹(G_L, M) × H¹(G_L, M') → H²(G_L, μ_n) → ℚ/ℤ` is perfect; in particular a class of
`H¹(G_L, M)` pairing to zero with every class is zero (J. S. Milne, *Arithmetic Duality
Theorems*, 2nd ed., Corollary I.2.3; J. Neukirch, A. Schmidt and K. Wingberg, *Cohomology of
Number Fields*, 2nd ed., (7.2.6); J.-P. Serre, *Galois Cohomology*, II.5.2, Theorem 2). No Lean
proof: Mathlib, TauCeti and openai/math have the invariant but no local Tate duality. -/
theorem eq_zero_of_forall_inv_cup_eq_zero {n : ℕ} [NeZero (n : L)]
    {M M' : TopRep ℤ (Field.absoluteGaloisGroup L)} (hM : IsSmoothDiscrete ℤ M)
    (hM' : IsSmoothDiscrete ℤ M') [Finite M] [Finite M'] (β : TopPairing M M' (muRep L n))
    (hl : ∀ a, (∀ b, β.bil a b = 0) → a = 0) (hr : ∀ b, (∀ a, β.bil a b = 0) → b = 0)
    (x : continuousCohomology 1 M) (hx : ∀ y, inv L n (β.cup 1 1 x y) = 0) : x = 0 :=
  eq_zero_of_forall_inv_cup_eq_zero_of_finite hM hM' β hl hr x hx

end FiniteDuality

section LevelCohomology

variable {k : Type} [Field k] [CharZero k] (A : AbVar k) (L : Type) [Field L] [Algebra k L]
  (p : ℕ) [Fact p.Prime]

/-- The image of a class of `H¹(G_L, T_pA)` in `H¹(G_L, A[p^n])`. -/
def levelClass (n : ℕ) :
    continuousCohomology 1 (tateRep A L p) →+ continuousCohomology 1 (levelRep A L p n) :=
  AddMonoidHom.mk' (fun x ↦ ContinuousCohomology.coeffMap (levelProj A L p n) 1
      ((restrictScalarsIntEquiv (tateRep A L p) 1).symm x)) fun x y ↦ by simp [map_add]

/-- A family of continuous equations on the Tate module that admits a simultaneous solution
at every finite level admits a simultaneous solution in the Tate module. -/
private theorem exists_level_solution
    (u : Field.absoluteGaloisGroup L → tateRep A L p → tateRep A L p)
    (hu : ∀ g, Continuous (u g))
    (h : ∀ n : ℕ, ∃ t, ∀ g, levelProjHom A L p n (u g t) = 0) :
    ∃ t, ∀ g, u g t = 0 := by
  let : ∀ n, Finite (TateModuleLevel p (A.Point (AlgebraicClosure L)) n) :=
    fun n ↦ Nat.finite_of_card_ne_zero (by
      rw [card_tateModuleLevel_eq A (AlgebraicClosure L) p n]
      exact pow_ne_zero _ (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))
  let : CompactSpace (tateRep A L p) := inferInstanceAs (CompactSpace (TateMod A L p))
  let S (n : ℕ) : Set (tateRep A L p) := {t | ∀ g, levelProjHom A L p n (u g t) = 0}
  have hclosed (n : ℕ) : IsClosed (S n) := by
    change IsClosed {t : tateRep A L p | ∀ g, levelProjHom A L p n (u g t) = 0}
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun g ↦
      isClosed_eq ((continuous_levelProjHom A L p n).comp (hu g)) continuous_const
  have hstep (n : ℕ) : S (n + 1) ⊆ S n := by
    intro t ht g
    apply LevelPt.val_injective
    let x : TateMod A L p := u g t
    change (TateModule.proj n x : A.Point (AlgebraicClosure L)) = 0
    have hz : (TateModule.proj (n + 1) x : A.Point (AlgebraicClosure L)) = 0 :=
      congrArg LevelPt.val (ht g)
    rw [TateModule.coe_proj_eq_pow_sub_nsmul x (Nat.le_succ n), hz, smul_zero]
  obtain ⟨t, ht⟩ :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed S hstep h
      (hclosed 0).isCompact hclosed
  refine ⟨t, fun g ↦ ?_⟩
  let x : TateMod A L p := u g t
  change x = (0 : TateMod A L p)
  refine TateModule.ext fun n ↦ ?_
  rw [map_zero]
  exact (Set.mem_iInter.mp ht n) g

/-- A class of `H¹(G_L, T_pA)` is determined by its images in `H¹(G_L, A[p^n])`
(Tate, *Relations between K₂ and Galois cohomology*, §2). For a cocycle representing the class,
the possible coboundary witnesses modulo `p^n` form nested nonempty closed subsets of the Tate
module. Compactness supplies a single witness at every level. -/
theorem eq_zero_of_forall_levelClass_eq_zero (x : continuousCohomology 1 (tateRep A L p))
    (hx : ∀ n, levelClass A L p n x = 0) : x = 0 := by
  let G := Field.absoluteGaloisGroup L
  let T := tateRep A L p
  let X := TopRep.restrictScalarsInt.obj T
  have hX : Continuous fun q : G × X ↦ X.ρ q.1 q.2 :=
    continuous_tateRep A L p
  let xZ := (restrictScalarsIntEquiv T 1).symm x
  obtain ⟨z, hz⟩ := cocycleClass_surjective hX xZ
  let c : G → T := z.val
  let u (g : G) (t : T) : T := c g - (T.ρ g t - t)
  have hu (g : G) : Continuous (u g) :=
    continuous_const.sub ((T.ρ g).cont.sub continuous_id)
  have hn (n : ℕ) : ∃ t, ∀ g, levelProjHom A L p n (u g t) = 0 := by
    let Y := levelRep A L p n
    have hY : Continuous fun q : G × Y ↦ Y.ρ q.1 q.2 :=
      (continuous_smul : Continuous fun q : G × LevelPt A L p n ↦ q.1 • q.2)
    let q := levelProj A L p n
    let zₙ : contZ1 Y := ⟨_, comp_mem_contZ1 (ContinuousMonoidHom.id G) q z⟩
    have hzₙ : cocycleClass hY zₙ = 0 := by
      rw [← map_cocycleClass (ContinuousMonoidHom.id G) q hX hY z, hz]
      exact hx n
    obtain ⟨s, hs⟩ := coboundary_of_cocycleClass_eq_zero hY zₙ hzₙ
    obtain ⟨t, ht⟩ := levelProjHom_surjective A L p n s
    refine ⟨t, fun g ↦ ?_⟩
    dsimp only [u]
    rw [map_sub, map_sub, ← levelRep_ρ_levelProjHom, ht]
    exact sub_eq_zero.mpr (hs g)
  obtain ⟨t, ht⟩ := exists_level_solution A L p u hu hn
  let tZ : X := t
  have hc : z = ⟨_, coboundary_mem_contZ1 hX tZ⟩ := by
    apply Subtype.ext
    funext g
    have h : c g = T.ρ g t - t := sub_eq_zero.mp (ht g)
    exact h
  apply (restrictScalarsIntEquiv T 1).symm.injective
  change xZ = (restrictScalarsIntEquiv T 1).symm 0
  rw [map_zero, ← hz, hc]
  exact cocycleClass_coboundary hX tZ

theorem coeffMap_coeffMap_apply {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {X Y Z : TopRep.{0} ℤ G} (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ) (c : continuousCohomology n X) :
    ContinuousCohomology.coeffMap g n (ContinuousCohomology.coeffMap f n c) =
      ContinuousCohomology.coeffMap (f ≫ g) n c := by
  rw [ContinuousCohomology.coeffMap_comp]
  rfl

theorem coeffMap_smul_id_apply {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (X : TopRep.{0} ℤ G) (N : ℤ) (n : ℕ) (c : continuousCohomology n X) :
    ContinuousCohomology.coeffMap (N • 𝟙 X) n c = N • c := by
  have h : ContinuousCohomology.coeffMap (N • 𝟙 X) n = N • 𝟙 _ := by
    have := Functor.Linear.map_smul (F := ContinuousCohomology.continuousCohomologyFunctor ℤ G n)
      (𝟙 X) N
    rw [CategoryTheory.Functor.map_id] at this
    exact this
  rw [h]
  rfl

variable {A L p}

variable (e : TopPairing (tateRep A L p) (tateRep A L p) (cycloRep L p))

omit [CharZero k] in
theorem symm_cup_eq (x y : continuousCohomology 1 (tateRep A L p)) :
    (restrictScalarsIntEquiv (cycloRep L p) 2).symm (e.cup 1 1 x y) =
      e.restrictScalarsInt.cup 1 1 ((restrictScalarsIntEquiv _ 1).symm x)
        ((restrictScalarsIntEquiv _ 1).symm y) := by
  have h := TopPairing.cup_one_one_restrictScalarsInt e ((restrictScalarsIntEquiv _ 1).symm x)
    ((restrictScalarsIntEquiv _ 1).symm y)
  rw [AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply] at h
  rw [← h]
  exact AddEquiv.symm_apply_apply _ _

variable [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [CharZero L]

theorem cycloInv_cup_eq (n : ℕ) (x y : continuousCohomology 1 (tateRep A L p)) :
    haveI : NeZero ((p ^ n : ℕ) : L) :=
      ⟨Nat.cast_ne_zero.2 (pow_ne_zero n (Fact.out : p.Prime).ne_zero)⟩
    cycloInv L p n (e.cup 1 1 x y) =
      inv L (p ^ n) ((levelPair e n).cup 1 1 (levelClass A L p n x) (levelClass A L p n y)) := by
  have h2 := TopPairing.cup_coeffMap e.restrictScalarsInt (levelPair e n) (levelProj A L p n)
    (levelProj A L p n) (cycloToMu L p n) (fun x y ↦ (levelPair_bil e n x y).symm) 1 1
    ((restrictScalarsIntEquiv _ 1).symm x) ((restrictScalarsIntEquiv _ 1).symm y)
  change inv L (p ^ n) (ContinuousCohomology.coeffMap (cycloToMu L p n) 2
    ((restrictScalarsIntEquiv (cycloRep L p) 2).symm (e.cup 1 1 x y))) = _
  rw [symm_cup_eq]
  exact congrArg _ h2

variable (A L p) in
/-- **Standard result.** The cokernels of `H¹(G_L, T_pA) → H¹(G_L, A[p^n])` are killed by one
integer. The sequence `0 → T_pA → T_pA → A[p^n] → 0` (multiplication by `p^n`) has a continuous
section, so it gives an exact sequence `H¹(G_L, T_pA) → H¹(G_L, A[p^n]) → H²(G_L, T_pA)` (J. Tate,
*Relations between K₂ and Galois cohomology*, Invent. Math. 36 (1976), §2), and `H²(G_L, T_pA)`
is finite: by local duality it is dual to the `p`-power torsion of the dual abelian variety over
`L`, which is finite (J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., I.2.3 and I.3). No Lean
proof: Mathlib, TauCeti and openai/math have no local Tate duality and no long exact sequence for
continuous cohomology with profinite coefficients. -/
theorem exists_nsmul_mem_range_levelClass :
    ∃ m : ℕ, m ≠ 0 ∧ ∀ n (w : continuousCohomology 1 (levelRep A L p n)),
      ∃ y, levelClass A L p n y = m • w := by
  obtain ⟨m, hm, hH⟩ := exists_annihilator_tateRep_H2 A L p
  refine ⟨m, hm, fun n w ↦ ?_⟩
  obtain ⟨r, hr⟩ := AV.tate_card A (AlgebraicClosure L) p
  have : ∀ i, Finite (TateModuleLevel p (A.Point (AlgebraicClosure L)) i) := fun i ↦
    Nat.finite_of_card_ne_zero (by
      rw [hr i]
      exact pow_ne_zero _ (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))
  have : CompactSpace (tateRep A L p) :=
    inferInstanceAs (CompactSpace (TateModule p (A.Point (AlgebraicClosure L))))
  have : T2Space (tateRep A L p) :=
    inferInstanceAs (T2Space (TateModule p (A.Point (AlgebraicClosure L))))
  let T := TopRep.restrictScalarsInt.obj (tateRep A L p)
  have : CompactSpace T := inferInstanceAs (CompactSpace (tateRep A L p))
  have : T2Space T := inferInstanceAs (T2Space (tateRep A L p))
  let f : T ⟶ T := ((p ^ n : ℕ) : ℤ) • 𝟙 T
  have hf (x : tateRep A L p) : f.hom x = p ^ n • x := by
    change ((p ^ n : ℕ) : ℤ) • x = p ^ n • x
    exact natCast_zsmul _ _
  have hfg : f ≫ levelProj A L p n = 0 := by
    ext x
    exact (congrArg (levelProjHom A L p n) (hf x)).trans (levelProjHom_pow_nsmul n x)
  let S := ShortComplex.mk f (levelProj A L p n) hfg
  have key (x : TateModule p (A.Point (AlgebraicClosure L))) (hx : p ^ n • x = 0) : x = 0 := by
    refine TateModule.ext fun i ↦ Subtype.ext ?_
    rw [TateModule.coe_proj_eq_pow_nsmul x i n, map_zero]
    have h := congrArg (fun y ↦ ((TateModule.proj (i + n) y : TateModuleLevel p _ _) :
      A.Point (AlgebraicClosure L))) hx
    simpa only [map_nsmul, map_zero, AddSubgroup.coe_nsmul, ZeroMemClass.coe_zero] using h
  have hinj : Function.Injective f.hom := by
    rw [injective_iff_map_eq_zero]
    exact fun x hx ↦ key x ((hf x).symm.trans hx)
  have hemb : IsEmbedding S.f.hom := (f.hom.continuous.isClosedEmbedding hinj).isEmbedding
  have hex : Function.Exact S.f.hom S.g.hom := by
    intro x
    constructor
    · intro hx
      obtain ⟨y, hy⟩ := exists_pow_nsmul_eq_of_proj_eq_zero (k := n) hx
      exact ⟨y, (hf y).trans hy⟩
    · rintro ⟨y, rfl⟩
      exact (congrArg (levelProjHom A L p n) (hf y)).trans (levelProjHom_pow_nsmul n y)
  have h1 : Continuous fun q : Field.absoluteGaloisGroup L × LevelPt A L p n ↦ q.1⁻¹ • q.2 :=
    continuous_fst.inv.smul continuous_snd
  have h2 : Continuous (levelLift (A := A) (L := L) (p := p) n) := continuous_of_discreteTopology
  let σ : C(Field.absoluteGaloisGroup L × LevelPt A L p n, tateRep A L p) :=
    (⟨_, continuous_tateRep A L p⟩ :
      C(Field.absoluteGaloisGroup L × tateRep A L p, tateRep A L p)).comp
      ⟨fun q ↦ (q.1, levelLift n (q.1⁻¹ • q.2)), continuous_fst.prodMk (h2.comp h1)⟩
  have hσ (h : Field.absoluteGaloisGroup L) (z : LevelPt A L p n) : S.g.hom (σ (h, z)) = z := by
    change levelProjHom A L p n ((tateRep A L p).ρ h (levelLift n (h⁻¹ • z))) = z
    rw [← levelRep_ρ_levelProjHom, levelProjHom_levelLift]
    exact smul_inv_smul h z
  have hσ' (g h : Field.absoluteGaloisGroup L) (z : LevelPt A L p n) :
      S.X₂.ρ g (σ (h, z)) = σ (g * h, S.X₃.ρ g z) := by
    change (tateRep A L p).ρ g ((tateRep A L p).ρ h (levelLift n (h⁻¹ • z))) =
      (tateRep A L p).ρ (g * h) (levelLift n ((g * h)⁻¹ • g • z))
    rw [map_mul, mul_inv_rev, mul_smul, inv_smul_smul]
    rfl
  have hm' (x : continuousCohomology 2 S.X₁) : m • x = 0 := by
    apply (restrictScalarsIntEquiv (tateRep A L p) 2).injective
    rw [map_nsmul, map_zero]
    exact hH _
  obtain ⟨y, hy⟩ := exists_coeffMap_eq_nsmul_of_section S hemb hex σ hσ hσ' hm' w
  refine ⟨restrictScalarsIntEquiv (tateRep A L p) 1 y, ?_⟩
  change ContinuousCohomology.coeffMap (levelProj A L p n) 1
    ((restrictScalarsIntEquiv (tateRep A L p) 1).symm
      (restrictScalarsIntEquiv (tateRep A L p) 1 y)) = m • w
  rw [AddEquiv.symm_apply_apply]
  exact hy

theorem levelClass_nsmul_eq_zero (n N m : ℕ) (hNl : ∀ a ∈ leftKer e n, N • a = 0)
    (hNr : ∀ b ∈ rightKer e n, N • b = 0)
    (hm : ∀ w : continuousCohomology 1 (levelRep A L p n), ∃ y, levelClass A L p n y = m • w)
    (x : continuousCohomology 1 (tateRep A L p)) (hx : ∀ y, e.cup 1 1 x y = 0) :
    levelClass A L p n ((N * m * N) • x) = 0 := by
  have : NeZero ((p ^ n : ℕ) : L) :=
    ⟨Nat.cast_ne_zero.2 (pow_ne_zero n (Fact.out : p.Prime).ne_zero)⟩
  have : Finite (TateModuleLevel p (A.Point (AlgebraicClosure L)) n) :=
    Nat.finite_of_card_ne_zero (by
      rw [card_tateModuleLevel_eq A (AlgebraicClosure L) p n]
      exact pow_ne_zero _ (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))
  have : Finite (LevelPt A L p n) := inferInstanceAs (Finite (TateModuleLevel _ _ n))
  have : Finite (leftRep e n) := Finite.of_surjective _ (QuotientAddGroup.mk'_surjective _)
  have : Finite (rightRep e n) := Finite.of_surjective _ (QuotientAddGroup.mk'_surjective _)
  have hcup (u v : continuousCohomology 1 (levelRep A L p n)) :
      (quotPair e n).cup 1 1 (ContinuousCohomology.coeffMap (leftMk e n) 1 u)
        (ContinuousCohomology.coeffMap (rightMk e n) 1 v) = (levelPair e n).cup 1 1 u v := by
    have h := TopPairing.cup_coeffMap (levelPair e n) (quotPair e n) (leftMk e n) (rightMk e n)
      (𝟙 _) (fun a b ↦ rfl) 1 1 u v
    rw [ContinuousCohomology.coeffMap_id] at h
    exact h.symm
  have key : (m * N) • ContinuousCohomology.coeffMap (leftMk e n) 1 (levelClass A L p n x) = 0 := by
    refine eq_zero_of_forall_inv_cup_eq_zero
      (ofDiscreteModule_isSmoothDiscrete ℤ (Field.absoluteGaloisGroup L) _)
      (ofDiscreteModule_isSmoothDiscrete ℤ (Field.absoluteGaloisGroup L) _) (quotPair e n)
      (quotPair_left e n)
      (quotPair_right e n) _ fun w ↦ ?_
    obtain ⟨y, hy⟩ := hm (ContinuousCohomology.coeffMap (rightMul e n N hNr) 1 w)
    have h1 : ContinuousCohomology.coeffMap (rightMk e n) 1 (levelClass A L p n y) =
        (m * N) • w := by
      rw [hy, map_nsmul, coeffMap_coeffMap_apply, rightMul_rightMk, coeffMap_smul_id_apply,
        natCast_zsmul, mul_smul]
    have h2 : (quotPair e n).cup 1 1
        ((m * N) • ContinuousCohomology.coeffMap (leftMk e n) 1 (levelClass A L p n x)) w =
        (quotPair e n).cup 1 1 (ContinuousCohomology.coeffMap (leftMk e n) 1
          (levelClass A L p n x)) ((m * N) • w) := by
      rw [map_nsmul, LinearMap.smul_apply, map_nsmul]
    rw [h2, ← h1, hcup, ← cycloInv_cup_eq, hx, map_zero]
  have h3 := congrArg (ContinuousCohomology.coeffMap (leftMul e n N hNl) 1) key
  rw [← map_nsmul, coeffMap_coeffMap_apply, leftMk_leftMul, coeffMap_smul_id_apply,
    natCast_zsmul, ← mul_smul, map_zero] at h3
  rw [map_nsmul, mul_assoc]
  exact h3

end LevelCohomology

end LocalTate

section Local

variable {k : Type} [Field k] [CharZero k] {A : AbVar k} {L : Type} [Field L] [Algebra k L]
  [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [CharZero L]
  {p : ℕ} [Fact p.Prime]

/-- **Standard result.** Local Tate duality for `V_pA`, as nondegeneracy: for a nondegenerate
equivariant pairing `e : T_pA × T_pA → ℤ_p(1)`, a class of `H¹(G_L, T_pA)` whose cup product with
every class vanishes is torsion. Rationally, `e` identifies `V_pA` with `V_pA^*(1)`, and the cup
product pairing `H¹(G_L, V) × H¹(G_L, V^*(1)) → H²(G_L, ℚ_p(1)) = ℚ_p` is perfect (Milne,
*Arithmetic Duality Theorems*, I.2); `H²(G_L, ℤ_p(1)) ≅ ℤ_p` is torsion free.

The proof works at the finite levels `A[p^n]`: one `N` kills the kernels of `e mod p^n` for every
`n`, duality for the finite quotients (`LocalTate.eq_zero_of_forall_inv_cup_eq_zero`) kills the
image of `N² m x` in `H¹(G_L, A[p^n])`, where `m` bounds the cokernels of
`H¹(G_L, T_pA) → H¹(G_L, A[p^n])` (`LocalTate.exists_nsmul_mem_range_levelClass`), and the levels
detect classes (`LocalTate.eq_zero_of_forall_levelClass_eq_zero`). -/
theorem exists_nsmul_eq_zero_of_forall_cup_eq_zero
    (e : TopPairing (tateRep A L p) (tateRep A L p) (cycloRep L p))
    (he : ∀ x, (∀ y, e.bil x y = 0) → x = 0) (x : continuousCohomology 1 (tateRep A L p))
    (hx : ∀ y, e.cup 1 1 x y = 0) :
    ∃ m : ℕ, m ≠ 0 ∧ m • x = 0 := by
  obtain ⟨N, hN0, hN⟩ := LocalTate.exists_nsmul_eq_zero_of_mem_ker he
  obtain ⟨m, hm0, hm⟩ := LocalTate.exists_nsmul_mem_range_levelClass A L p
  exact ⟨N * m * N, mul_ne_zero (mul_ne_zero hN0 hm0) hN0,
    LocalTate.eq_zero_of_forall_levelClass_eq_zero A L p _ fun n ↦
      LocalTate.levelClass_nsmul_eq_zero e n N m (hN n).1 (hN n).2 (hm n) x hx⟩

/-- **Standard result.** The Kummer image is isotropic: the cup product of two local Kummer classes
vanishes, for every equivariant pairing `e : T_pA × T_pA → ℤ_p(1)`. Rationally, the Kummer image is
`H¹_f` (Bloch–Kato, Example 3.11), `e` maps `H¹_f(V)` into `H¹_f(V^*(1))`, and these are orthogonal
(Bloch–Kato, Proposition 3.8); `H²(G_L, ℤ_p(1))` is torsion free. No Lean proof: Mathlib, TauCeti
and openai/math have no local Tate duality and no local cohomology of abelian varieties. -/
theorem cup_kummer_kummer (e : TopPairing (tateRep A L p) (tateRep A L p) (cycloRep L p))
    (P Q : A.Point L) :
    e.cup 1 1 (kummer A L p P) (kummer A L p Q) = 0 := by
  sorry

variable (L p) in
/-- **Standard result.** `H²(G_L, ℤ_p(1)) ≅ ℤ_p` for a nonarchimedean local field `L` of
characteristic zero. By local class field theory, `H²(G_L, μ_{p^k}) = Br(L)[p^k] ≅ ℤ/p^k` through
the invariant, compatibly in `k` (J.-P. Serre, *Local Fields*, Chapter XIII, §3); and the
continuous cohomology of `ℤ_p(1) = lim μ_{p^k}` is the limit of these, since the groups
`H¹(G_L, μ_{p^k}) = Lˣ/(Lˣ)^{p^k}` are finite, so that the `lim¹` term vanishes (J. Tate,
*Relations between K₂ and Galois cohomology*, Invent. Math. 36 (1976), §2). No Lean proof:
Mathlib, TauCeti and openai/math have no computation of `H²(G_L, ℤ_p(1))`. -/
theorem nonempty_linearEquiv_cycloRep_H2 :
    Nonempty (continuousCohomology 2 (cycloRep L p) ≃ₗ[ℤ_[p]] ℤ_[p]) := by
  -- The invariants `cycloInv L p k` identify `H²(G_L, ℤ_p(1))` with the compatible families in
  -- `ℚ/ℤ` (`nonempty_linearEquiv_padicInt`): they detect classes by Hilbert 90 (as in
  -- `eq_zero_of_forall_cycloInv_eq_zero` below) and attain every family by `lim¹ = 0`
  -- (`exists_inv_coeffMap_eq`).
  have (j : ℕ) : NeZero ((p ^ j : ℕ) : L) :=
    ⟨Nat.cast_ne_zero.2 (pow_ne_zero j (Fact.out : p.Prime).ne_zero)⟩
  let E := restrictScalarsIntEquiv (cycloRep L p) 2
  have he (m : ℕ) (x : cycloZ L p) : (cycloToMu L p m).hom x =
      PadicTateTwist.proj m ((Homeomorph.refl (PadicTateTwist p (AlgebraicClosure L))) x) := rfl
  refine nonempty_linearEquiv_padicInt (fun k ↦ cycloInv L p k) (fun k x ↦ nsmul_inv _)
    (fun k x ↦ inv_coeffMap_succ _ he (E.symm x) k) (fun x hx ↦ ?_) fun a ha hs ↦ ?_
  · apply E.symm.injective
    rw [map_zero]
    refine eq_zero_of_forall_units_eq_zero L p _ fun n ↦ (brInv_bijective L).injective ?_
    have hz : brInv L 0 = 0 := by
      have h := brInv_add L 0 0
      rwa [add_zero, left_eq_add] at h
    rw [hz, cycloToUnits, ContinuousCohomology.coeffMap_comp, ConcreteCategory.comp_apply]
    exact hx n
  · obtain ⟨z, hz⟩ := exists_inv_coeffMap_eq _ he a ha hs
    exact ⟨E z, fun k ↦ (congrArg (fun y ↦ inv L (p ^ k)
      (ContinuousCohomology.coeffMap (cycloToMu L p k) 2 y)) (E.symm_apply_apply z)).trans (hz k)⟩

/-- **Standard result.** The invariants detect `ℤ_p(1)`-classes: a class of `H²(G_L, ℤ_p(1))` whose
invariants vanish at every level is zero. That is, `H²(G_L, ℤ_p(1)) → lim H²(G_L, μ_{p^k}) ≅ ℤ_p` is
injective (Serre, *Local Fields*, XIII §3, with Kummer theory). For the integral trace in
draft §5 (`splitglobal.tex`, l.333–334), use injectivity of the Brauer invariant at each level
and lift the resulting primitives compatibly by Hilbert 90. -/
theorem eq_zero_of_forall_cycloInv_eq_zero (x : continuousCohomology 2 (cycloRep L p))
    (hx : ∀ k, cycloInv L p k x = 0) : x = 0 := by
  apply (restrictScalarsIntEquiv (cycloRep L p) 2).symm.injective
  rw [map_zero]
  apply eq_zero_of_forall_units_eq_zero
  intro n
  apply (brInv_bijective L).injective
  have hz : brInv L 0 = 0 := by
    have h := brInv_add L 0 0
    rwa [add_zero, left_eq_add] at h
  rw [hz, cycloToUnits, ContinuousCohomology.coeffMap_comp, ConcreteCategory.comp_apply]
  exact hx n

end Local

/-! ### The completions at split places -/

/-- `ℚ_p` as an algebra over `K` through an embedding `σ : K →+* ℚ_p`. When `p` splits completely
in `K`, this is the completion of `K` at the place over `p` given by `σ`. -/
def EmbQp (p : ℕ) [Fact p.Prime] {K : Type} [Field K] (_σ : K →+* ℚ_[p]) : Type := ℚ_[p]

namespace EmbQp

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] (σ : K →+* ℚ_[p])

instance : Field (EmbQp p σ) := inferInstanceAs (Field ℚ_[p])
instance : CharZero (EmbQp p σ) := inferInstanceAs (CharZero ℚ_[p])
instance : ValuativeRel (EmbQp p σ) := inferInstanceAs (ValuativeRel ℚ_[p])
instance : TopologicalSpace (EmbQp p σ) := inferInstanceAs (TopologicalSpace ℚ_[p])
instance : IsNonarchimedeanLocalField (EmbQp p σ) :=
  inferInstanceAs (IsNonarchimedeanLocalField ℚ_[p])
instance : Algebra K (EmbQp p σ) := σ.toAlgebra

end EmbQp

end

end SectionConjecture.Standard
