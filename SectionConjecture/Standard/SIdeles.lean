import SectionConjecture.Standard.DiscreteExt
import SectionConjecture.PartI.HermiteMinkowski
import TauCeti.GroupTheory.GroupAction.FixedPoints
import TauCeti.Algebra.GroupAction.TypeTags
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.NumberTheory.Padics.PadicNumbers

/-!
# The `S`-units, `S`-idèles and `S`-idèle classes of `K_S`

Let `K` be a number field, `K̄` an algebraic closure, `S` a finite set of rational primes and
`K_S ⊆ K̄` the maximal extension of `K` unramified outside `S` and the archimedean places, with
Galois group `G_S = G_{K,S}` (`PartI.GalS`). This file defines the three discrete `G_S`-modules of
J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., Chapter I, §4, p. 49, in the sequence
`0 → E_S → J_S → C_S → 0`:
* `unitsS`: the `S`-units `E_S` of `K_S`, the units of `K_S` at all finite places not above `S`;
* `idelesS`: the `S`-idèles `J_S = ∏_{p ∈ S} (K_S ⊗_ℚ ℚ_p)^× × (K_S ⊗_ℚ ℝ)^×`;
* `ideleClassesS`: the `S`-idèle classes `C_S = J_S / E_S`, the cokernel of the diagonal
  embedding `unitsToIdelesS`.

Milne defines `J_S` as the direct limit of the groups `J_{L,S} = ∏_{w ∈ S_L} L_w^×` over the finite
subextensions `L` of `K_S`; since `L ⊗_ℚ ℚ_p = ∏_{w | p} L_w` and `L ⊗_ℚ ℝ = ∏_{w | ∞} L_w`, that
limit is the group above. The three modules are taken inside `K̄`: each is the subgroup fixed by
`ramKernel`, the kernel of `Gal(K̄/K) → G_S`, of a discrete `Gal(K̄/K)`-module built from `K̄`
(`sUnits`, `IdeleCoeff`). They are objects of `DiscreteMod G_S`, so their `Ext` groups are
defined (`Standard/DiscreteExt.lean`), and the sequence is short exact
(`shortExact_ideleClassesS`).

An element `u` of `K̄ˣ` is an `S`-unit if `N^k u` and `N^k u⁻¹` are integral for some `k`, where
`N` is the product of the primes in `S`: this says that `u` is a unit at every finite place not
above `S`. The archimedean places count as places of `S`, as in Milne.
-/

namespace SectionConjecture.Standard

open CategoryTheory Limits PartI TauCeti
open scoped TensorProduct

section QuotientFixed

variable {G : Type*} [Group G] (N : Subgroup G) [N.Normal]

/-- The fixed points of a normal subgroup `N` in a discrete `G`-module form a discrete
`G ⧸ N`-module. -/
theorem continuousSMul_quotient_fixedPoints_addSubgroup [TopologicalSpace G]
    [IsTopologicalGroup G] (M : Type*) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] [ContinuousSMul G M] :
    ContinuousSMul (G ⧸ N) (FixedPoints.addSubgroup N M) := by
  rw [continuousSMul_iff_stabilizer_isOpen]
  intro w
  have h : IsOpen (MulAction.stabilizer G (w : M) : Set G) := stabilizer_isOpen _ _
  convert QuotientGroup.isOpenMap_coe _ h using 1
  ext q
  induction q using QuotientGroup.induction_on with
  | H g =>
    simp only [SetLike.mem_coe, MulAction.mem_stabilizer_iff, Set.mem_image]
    constructor
    · intro hg
      refine ⟨g, ?_, rfl⟩
      have := congrArg Subtype.val hg
      rwa [coe_quotient_smul_fixedPoints_addSubgroup] at this
    · rintro ⟨g', hg', hgg'⟩
      rw [← hgg']
      exact Subtype.ext hg'

variable {N}

/-- An equivariant homomorphism maps the fixed points of `N` to the fixed points of `N`,
equivariantly for `G ⧸ N`. -/
def fixedPointsMap {M M' : Type*} [AddCommGroup M] [AddCommGroup M'] [DistribMulAction G M]
    [DistribMulAction G M'] (f : M →+[G] M') :
    FixedPoints.addSubgroup N M →+[G ⧸ N] FixedPoints.addSubgroup N M' where
  toFun m := ⟨f m, fun n ↦ (map_smul f (n : G) (m : M)).symm.trans (congrArg f (m.2 n))⟩
  map_zero' := Subtype.ext (map_zero f)
  map_add' _ _ := Subtype.ext (map_add f _ _)
  map_smul' q m := by
    induction q using QuotientGroup.induction_on with
    | H g =>
      apply Subtype.ext
      change f (((g : G ⧸ N) • m : FixedPoints.addSubgroup N M) : M) = _
      rw [coe_quotient_smul_fixedPoints_addSubgroup, MonoidHom.id_apply,
        coe_quotient_smul_fixedPoints_addSubgroup]
      exact map_smul f g (m : M)

@[simp]
theorem coe_fixedPointsMap {M M' : Type*} [AddCommGroup M] [AddCommGroup M']
    [DistribMulAction G M] [DistribMulAction G M'] (f : M →+[G] M')
    (m : FixedPoints.addSubgroup N M) : (fixedPointsMap f m : M') = f m :=
  rfl

theorem fixedPointsMap_injective {M M' : Type*} [AddCommGroup M] [AddCommGroup M']
    [DistribMulAction G M] [DistribMulAction G M'] {f : M →+[G] M'}
    (hf : Function.Injective f) : Function.Injective (fixedPointsMap (N := N) f) :=
  fun _ _ h ↦ Subtype.ext (hf (congrArg Subtype.val h))

end QuotientFixed

section Galois

variable {K : Type} [Field K] {Kb : Type} [Field Kb] [Algebra K Kb]

/-- An element of `K̄ ⊗_ℚ A` is fixed by an open subgroup of `Gal(K̄/K)`. -/
theorem exists_isOpen_forall_tensor_fixed [Algebra.IsAlgebraic K Kb] [CharZero Kb] (A : Type)
    [CommRing A] [Algebra ℚ A] (t : Kb ⊗[ℚ] A) :
    ∃ U : Set Gal(Kb/K), IsOpen U ∧ (1 : Gal(Kb/K)) ∈ U ∧ ∀ σ ∈ U,
      Algebra.TensorProduct.congr (σ : Kb ≃+* Kb).toRatAlgEquiv AlgEquiv.refl t = t := by
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨Set.univ, isOpen_univ, trivial, fun σ _ ↦ map_zero _⟩
  | tmul a b =>
    let E := IntermediateField.adjoin K {a}
    have : FiniteDimensional K E :=
      IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
    refine ⟨E.fixingSubgroup, E.fixingSubgroup_isOpen, one_mem _, fun σ hσ ↦ ?_⟩
    have h := (IntermediateField.mem_fixingSubgroup_iff _ _).mp hσ _
      (IntermediateField.mem_adjoin_simple_self K a)
    simp only [Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul]
    exact congrArg (· ⊗ₜ[ℚ] b) h
  | add x y hx hy =>
    obtain ⟨U, hU, h1U, hxU⟩ := hx
    obtain ⟨V, hV, h1V, hyV⟩ := hy
    exact ⟨U ∩ V, hU.inter hV, ⟨h1U, h1V⟩, fun σ hσ ↦ by
      rw [map_add, hxU σ hσ.1, hyV σ hσ.2]⟩

variable (K) [CharZero Kb]

/-- The action `σ ⊗ id` of `Gal(K̄/K)` on `K̄ ⊗_ℚ A`. -/
noncomputable def tensorGal (A : Type) [CommRing A] [Algebra ℚ A] :
    Gal(Kb/K) →* (Kb ⊗[ℚ] A ≃ₐ[ℚ] Kb ⊗[ℚ] A) where
  toFun σ := Algebra.TensorProduct.congr (σ : Kb ≃+* Kb).toRatAlgEquiv AlgEquiv.refl
  map_one' := AlgEquiv.coe_toAlgHom_injective (Algebra.TensorProduct.ext' fun _ _ ↦ rfl)
  map_mul' _ _ := AlgEquiv.coe_toAlgHom_injective (Algebra.TensorProduct.ext' fun _ _ ↦ rfl)

theorem tensorGal_tmul (A : Type) [CommRing A] [Algebra ℚ A] (σ : Gal(Kb/K)) (a : Kb) (b : A) :
    tensorGal K A σ (a ⊗ₜ b) = σ a ⊗ₜ b :=
  rfl

end Galois

section Ideles

variable (Kb : Type) [Field Kb] [CharZero Kb]

/-- The elements of `S.filter Nat.Prime` are prime. -/
local instance fact_prime_of_mem_filter_prime {S : Finset ℕ} (p : S.filter Nat.Prime) :
    Fact (p : ℕ).Prime :=
  ⟨(Finset.mem_filter.mp p.2).2⟩

/-- The ring `∏_{p ∈ S} (K̄ ⊗_ℚ ℚ_p) × (K̄ ⊗_ℚ ℝ)`, over the primes `p` of `S`. Its units are
the `S`-idèles of `K̄`. -/
def SAdeleRing (S : Finset ℕ) : Type :=
  (∀ p : S.filter Nat.Prime, Kb ⊗[ℚ] ℚ_[p]) × (Kb ⊗[ℚ] ℝ)

variable (S : Finset ℕ)

noncomputable instance : CommRing (SAdeleRing Kb S) :=
  inferInstanceAs (CommRing ((∀ p : S.filter Nat.Prime, Kb ⊗[ℚ] ℚ_[p]) × (Kb ⊗[ℚ] ℝ)))

noncomputable instance : Algebra ℚ (SAdeleRing Kb S) :=
  inferInstanceAs (Algebra ℚ ((∀ p : S.filter Nat.Prime, Kb ⊗[ℚ] ℚ_[p]) × (Kb ⊗[ℚ] ℝ)))

/-- The diagonal embedding `K̄ → ∏_{p ∈ S} (K̄ ⊗_ℚ ℚ_p) × (K̄ ⊗_ℚ ℝ)`, `x ↦ ((x ⊗ 1)_p, x ⊗ 1)`. -/
noncomputable def sAdeleDiag : Kb →+* SAdeleRing Kb S :=
  RingHom.prod (RingHom.pi fun _ ↦ Algebra.TensorProduct.includeLeftRingHom)
    Algebra.TensorProduct.includeLeftRingHom

variable (K : Type) [Field K] [Algebra K Kb]

/-- The action of `Gal(K̄/K)` on `∏_{p ∈ S} (K̄ ⊗_ℚ ℚ_p) × (K̄ ⊗_ℚ ℝ)` through `K̄`. -/
noncomputable def sAdeleGal : Gal(Kb/K) →* (SAdeleRing Kb S ≃ₐ[ℚ] SAdeleRing Kb S) where
  toFun σ := AlgEquiv.prodCongr (AlgEquiv.piCongrRight fun p ↦ tensorGal K ℚ_[p] σ)
    (tensorGal K ℝ σ)
  map_one' := AlgEquiv.ext fun x ↦ by simp only [map_one]; rfl
  map_mul' σ τ := AlgEquiv.ext fun x ↦ by simp only [map_mul]; rfl

noncomputable instance : MulSemiringAction Gal(Kb/K) (SAdeleRing Kb S) :=
  MulSemiringAction.compHom _ (sAdeleGal Kb S K)

theorem smul_sAdeleDiag (σ : Gal(Kb/K)) (x : Kb) :
    σ • sAdeleDiag Kb S x = sAdeleDiag Kb S (σ x) :=
  rfl

/-- An element of `∏_{p ∈ S} (K̄ ⊗_ℚ ℚ_p) × (K̄ ⊗_ℚ ℝ)` has an open stabilizer in
`Gal(K̄/K)`. -/
theorem isOpen_stabilizer_sAdeleRing [Algebra.IsAlgebraic K Kb] (x : SAdeleRing Kb S) :
    IsOpen (MulAction.stabilizer Gal(Kb/K) x : Set Gal(Kb/K)) := by
  choose U hU h1U hfix using fun p : S.filter Nat.Prime ↦
    exists_isOpen_forall_tensor_fixed (K := K) ℚ_[p] (x.1 p)
  obtain ⟨V, hV, h1V, hfixV⟩ := exists_isOpen_forall_tensor_fixed (K := K) ℝ x.2
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) (Filter.mem_of_superset
    (((isOpen_iInter_of_finite hU).inter hV).mem_nhds ⟨Set.mem_iInter.mpr h1U, h1V⟩) ?_)
  rintro σ ⟨hσ, hσV⟩
  exact Prod.ext (funext fun p ↦ hfix p σ (Set.mem_iInter.mp hσ p)) (hfixV σ hσV)

/-- The `S`-idèles `∏_{p ∈ S} (K̄ ⊗_ℚ ℚ_p)^× × (K̄ ⊗_ℚ ℝ)^×` of `K̄`, written additively, with the
discrete topology and the action of `Gal(K̄/K)`. -/
def IdeleCoeff : Type :=
  Additive (SAdeleRing Kb S)ˣ

noncomputable instance : AddCommGroup (IdeleCoeff Kb S) :=
  inferInstanceAs (AddCommGroup (Additive (SAdeleRing Kb S)ˣ))

instance : TopologicalSpace (IdeleCoeff Kb S) := ⊥

instance : DiscreteTopology (IdeleCoeff Kb S) := ⟨rfl⟩

noncomputable instance : DistribMulAction Gal(Kb/K) (IdeleCoeff Kb S) :=
  letI := Units.mulDistribMulActionRight (M := Gal(Kb/K)) (N := SAdeleRing Kb S)
  inferInstanceAs (DistribMulAction Gal(Kb/K) (Additive (SAdeleRing Kb S)ˣ))

instance [Algebra.IsAlgebraic K Kb] : ContinuousSMul Gal(Kb/K) (IdeleCoeff Kb S) := by
  refine continuousSMul_iff_stabilizer_isOpen.mpr fun x ↦ ?_
  refine Subgroup.isOpen_mono (fun σ hσ ↦ ?_) (isOpen_stabilizer_sAdeleRing Kb S K
    ((Additive.toMul x : (SAdeleRing Kb S)ˣ) : SAdeleRing Kb S))
  exact Additive.toMul.injective (Units.ext hσ)

/-- The `S`-units of `K̄`: the `u ∈ K̄ˣ` with `N^k u` and `N^k u⁻¹` integral for some `k`, where
`N` is the product of the primes of `S`. These are the units at all finite places not above
`S`. -/
def sUnits : Subgroup Kbˣ where
  carrier := {u | ∃ k : ℕ, IsIntegral ℤ ((∏ p ∈ S.filter Nat.Prime, (p : Kb)) ^ k * (u : Kb)) ∧
    IsIntegral ℤ ((∏ p ∈ S.filter Nat.Prime, (p : Kb)) ^ k * ((u⁻¹ : Kbˣ) : Kb))}
  one_mem' := ⟨0, by simpa using isIntegral_one, by simpa using isIntegral_one⟩
  mul_mem' := by
    rintro u v ⟨k, hu, hu'⟩ ⟨l, hv, hv'⟩
    refine ⟨k + l, ?_, ?_⟩
    · convert hu.mul hv using 1
      simp only [Units.val_mul, pow_add]
      ring
    · convert hu'.mul hv' using 1
      simp only [mul_inv_rev, Units.val_mul, pow_add]
      ring
  inv_mem' := by
    rintro u ⟨k, hu, hu'⟩
    exact ⟨k, hu', by simpa using hu⟩

omit [CharZero Kb] in
theorem smul_mem_sUnits (σ : Gal(Kb/K)) {u : Kbˣ} (hu : u ∈ sUnits Kb S) :
    σ • u ∈ sUnits Kb S := by
  obtain ⟨k, h, h'⟩ := hu
  refine ⟨k, ?_, ?_⟩
  · convert h.map ((σ : Kb →+* Kb).toIntAlgHom) using 1
    simp
  · convert h'.map ((σ : Kb →+* Kb).toIntAlgHom) using 1
    simp

noncomputable instance : MulDistribMulAction Gal(Kb/K) (sUnits Kb S) where
  smul σ u := ⟨σ • (u : Kbˣ), smul_mem_sUnits Kb S K σ u.2⟩
  one_smul _ := Subtype.ext (one_smul _ _)
  mul_smul _ _ _ := Subtype.ext (mul_smul _ _ _)
  smul_mul _ _ _ := Subtype.ext (smul_mul' _ _ _)
  smul_one _ := Subtype.ext (smul_one _)

/-- The `S`-units of `K̄`, written additively, with the discrete topology and the action of
`Gal(K̄/K)`. -/
def SUnitCoeff : Type :=
  Additive (sUnits Kb S)

noncomputable instance : AddCommGroup (SUnitCoeff Kb S) :=
  inferInstanceAs (AddCommGroup (Additive (sUnits Kb S)))

instance : TopologicalSpace (SUnitCoeff Kb S) := ⊥

instance : DiscreteTopology (SUnitCoeff Kb S) := ⟨rfl⟩

noncomputable instance : DistribMulAction Gal(Kb/K) (SUnitCoeff Kb S) :=
  inferInstanceAs (DistribMulAction Gal(Kb/K) (Additive (sUnits Kb S)))

instance [Algebra.IsAlgebraic K Kb] : ContinuousSMul Gal(Kb/K) (SUnitCoeff Kb S) := by
  refine continuousSMul_iff_stabilizer_isOpen.mpr fun x ↦ ?_
  let E := IntermediateField.adjoin K {(((Additive.toMul x : sUnits Kb S) : Kbˣ) : Kb)}
  have : FiniteDimensional K E :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
  refine Subgroup.isOpen_mono (fun σ hσ ↦ ?_) E.fixingSubgroup_isOpen
  have h := (IntermediateField.mem_fixingSubgroup_iff _ _).mp hσ _
    (IntermediateField.mem_adjoin_simple_self K _)
  exact Additive.toMul.injective (Subtype.ext (Units.ext h))

/-- The diagonal embedding of the `S`-units into the `S`-idèles of `K̄`. -/
noncomputable def sUnitsToIdeles : SUnitCoeff Kb S →+[Gal(Kb/K)] IdeleCoeff Kb S :=
  { MonoidHom.toAdditive ((Units.map (sAdeleDiag Kb S).toMonoidHom).comp (sUnits Kb S).subtype)
    with
    map_smul' := fun σ _ ↦ Additive.toMul.injective
      (Units.ext (smul_sAdeleDiag Kb S K σ _).symm) }

theorem sUnitsToIdeles_injective : Function.Injective (sUnitsToIdeles Kb S K) := by
  intro u v h
  have h' := congrArg (fun x : IdeleCoeff Kb S ↦
    ((Additive.toMul x : (SAdeleRing Kb S)ˣ) : SAdeleRing Kb S).2) h
  have hinj : Function.Injective (Algebra.TensorProduct.includeLeftRingHom :
      Kb →+* Kb ⊗[ℚ] ℝ) :=
    (Algebra.TensorProduct.includeLeftRingHom : Kb →+* Kb ⊗[ℚ] ℝ).injective
  exact Additive.toMul.injective (Subtype.ext (Units.ext (hinj h')))

end Ideles

section Modules

variable (K : Type) [Field K] (Kb : Type) [Field Kb] [Algebra K Kb] [IsAlgClosure K Kb]
  [CharZero Kb] (S : Finset ℕ)

local instance : Algebra.IsAlgebraic K Kb := IsAlgClosure.isAlgebraic

/-- The `S`-units `E_S` of `K_S`, a discrete `G_{K,S}`-module. -/
noncomputable def unitsS : DiscreteMod (GalS K Kb S) :=
  have := continuousSMul_quotient_fixedPoints_addSubgroup (ramKernel K Kb S) (SUnitCoeff Kb S)
  DiscreteMod.of (GalS K Kb S) (FixedPoints.addSubgroup (ramKernel K Kb S) (SUnitCoeff Kb S))

/-- The `S`-idèles `J_S = ∏_{p ∈ S} (K_S ⊗_ℚ ℚ_p)^× × (K_S ⊗_ℚ ℝ)^×` of `K_S`, a discrete
`G_{K,S}`-module. -/
noncomputable def idelesS : DiscreteMod (GalS K Kb S) :=
  have := continuousSMul_quotient_fixedPoints_addSubgroup (ramKernel K Kb S) (IdeleCoeff Kb S)
  DiscreteMod.of (GalS K Kb S) (FixedPoints.addSubgroup (ramKernel K Kb S) (IdeleCoeff Kb S))

/-- The diagonal embedding `E_S → J_S`. -/
noncomputable def unitsToIdelesS : unitsS K Kb S ⟶ idelesS K Kb S :=
  have := continuousSMul_quotient_fixedPoints_addSubgroup (ramKernel K Kb S) (SUnitCoeff Kb S)
  have := continuousSMul_quotient_fixedPoints_addSubgroup (ramKernel K Kb S) (IdeleCoeff Kb S)
  DiscreteMod.ofHom (fixedPointsMap (sUnitsToIdeles Kb S K))

/-- The `S`-idèle classes `C_S = J_S / E_S` of `K_S`, a discrete `G_{K,S}`-module. -/
noncomputable def ideleClassesS : DiscreteMod (GalS K Kb S) :=
  cokernel (unitsToIdelesS K Kb S)

instance : Mono (unitsToIdelesS K Kb S) :=
  (DiscreteMod.smooth _).ι.mono_of_mono_map ((Rep.mono_iff_injective _).mpr
    (fixedPointsMap_injective (sUnitsToIdeles_injective Kb S K)))

/-- The sequence `0 → E_S → J_S → C_S → 0`. -/
noncomputable def ideleShortComplexS : ShortComplex (DiscreteMod (GalS K Kb S)) :=
  ShortComplex.mk (unitsToIdelesS K Kb S) (cokernel.π (unitsToIdelesS K Kb S))
    (cokernel.condition _)

/-- The sequence `0 → E_S → J_S → C_S → 0` is short exact. -/
theorem shortExact_ideleClassesS : (ideleShortComplexS K Kb S).ShortExact :=
  { exact := ShortComplex.exact_cokernel _
    mono_f := inferInstanceAs (Mono (unitsToIdelesS K Kb S))
    epi_g := inferInstanceAs (Epi (cokernel.π (unitsToIdelesS K Kb S))) }

end Modules

end SectionConjecture.Standard
