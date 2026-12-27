import SectionConjecture.Standard.ConstantClassLocal
import SectionConjecture.Standard.CrossedProductBaseChange
import SectionConjecture.Standard.ObstructionDeterminant
import TauCeti.Topology.Algebra.Group.LocallyConstant

/-!
# Two-cocycles of a curve and of its constants

Let `F` be the function field of a curve over `k` and `L` that of the curve over an algebraic
closure `K̄` of `k`. The extension `L/F` is Galois, and `Gal(K̄/k) → Gal(L/F)` is an isomorphism
(`galHom_bijective`). So a two-cocycle `w` of a finite Galois extension `E/F` with `E ⊆ L` defines a
locally constant cochain on `Gal(K̄/k)` with values in `Lˣ` (`pullCocycle`).

* If `w` is cohomologous to a cocycle with values `≡ 1` over every closed point of the curve, then
  the cochain is trivial at every point of `X_{K̄}` (`isTrivialAt_pullCocycle`).
* If the cochain is a cochain of constants times a coboundary, then the class of `w` comes from a
  central simple algebra over `k` (`exists_constant_of_pullCocycle_eq`).
-/

noncomputable section

namespace SectionConjecture.Standard

open TauCeti TauCeti.BrauerGroup TauCeti.AlgebraicGeometry AbelKummer ConstantExtension
open scoped TensorProduct Topology

variable {k F Kb L : Type} [Field k] [Field F] [Algebra k F] [Field Kb] [Algebra k Kb]
  [Field L] [Algebra Kb L] [Algebra (Kb ⊗[k] F) L] [IsScalarTower Kb (Kb ⊗[k] F) L]
  [IsFractionRing (Kb ⊗[k] F) L] [Algebra F L]
  (hinc : ∀ x : F, algebraMap F L x = inc (K := k) Kb L x)

/-- The action of `Gal(K̄/k)` on `L` by automorphisms over `F`. -/
def galHom : Gal(Kb/k) →* Gal(L/F) where
  toFun σ := AlgEquiv.ofRingEquiv (f := extendConstants (E := F) (L := L) σ) fun x ↦ by
    rw [hinc, extendConstants_inc]
  map_one' := AlgEquiv.ext fun x ↦ by
    have h := extendConstants_mul (E := F) (L := L) (1 : Gal(Kb/k)) 1 x
    rw [mul_one] at h
    exact ((extendConstants (E := F) (L := L) (1 : Gal(Kb/k))).injective h).symm
  map_mul' σ τ := AlgEquiv.ext fun x ↦ extendConstants_mul σ τ x

omit [Algebra Kb L] [IsScalarTower Kb (Kb ⊗[k] F) L] in
/-- The induced automorphism of the geometric function field is extension of the
automorphism of the constants. -/
theorem galHom_apply (σ : Gal(Kb/k)) (x : L) :
    galHom hinc σ x = extendConstants (E := F) (L := L) σ x := rfl

include hinc in
/-- `L` is generated over `F` by the constants. -/
theorem adjoin_range_algebraMap :
    IntermediateField.adjoin F (Set.range (algebraMap Kb L)) = ⊤ := by
  refine eq_top_iff.mpr fun z _ ↦ ?_
  let E := IntermediateField.adjoin F (Set.range (algebraMap Kb L))
  have h (y : Kb ⊗[k] F) : algebraMap (Kb ⊗[k] F) L y ∈ E := by
    induction y using TensorProduct.inductionOn with
    | add y z hy hz =>
      rw [map_add]
      exact add_mem hy hz
    | tmul a x =>
      have h1 : algebraMap (Kb ⊗[k] F) L (a ⊗ₜ[k] x) = algebraMap Kb L a * algebraMap F L x := by
        rw [hinc]
        change _ = algebraMap Kb L a * algebraMap (Kb ⊗[k] F) L ((1 : Kb) ⊗ₜ[k] x)
        rw [IsScalarTower.algebraMap_apply Kb (Kb ⊗[k] F) L, ← map_mul]
        congr 1
        change _ = (a ⊗ₜ[k] (1 : F)) * _
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rw [h1]
      exact mul_mem (IntermediateField.subset_adjoin F _ ⟨a, rfl⟩) (E.algebraMap_mem x)
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := Kb ⊗[k] F) z
  exact div_mem (h a) (h b)

variable [IsAlgClosure k Kb]

include hinc in
/-- The function field of `X_{K̄}` is a Galois extension of that of `X`. -/
theorem isGalois_of_inc [CharZero k] : IsGalois F L := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  have : IsAlgClosed Kb := IsAlgClosure.isAlgClosed k
  have : Algebra.IsAlgebraic k Kb := IsAlgClosure.isAlgebraic
  have hcomp : (algebraMap F L).comp (algebraMap k F) =
      (algebraMap Kb L).comp (algebraMap k Kb) :=
    RingHom.ext fun c ↦ (hinc _).trans (inc_algebraMap c)
  have key (x : L) (hx : x ∈ Set.range (algebraMap Kb L)) :
      IsIntegral F x ∧ ((minpoly F x).map (algebraMap F L)).Splits := by
    obtain ⟨a, rfl⟩ := hx
    have ha : IsIntegral k a := Algebra.IsIntegral.isIntegral a
    let P := minpoly k a
    have hP : (P.map (algebraMap k F)).Monic := (minpoly.monic ha).map _
    have hroot : Polynomial.aeval (algebraMap Kb L a) (P.map (algebraMap k F)) = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp, ← Polynomial.hom_eval₂]
      change algebraMap Kb L (Polynomial.aeval a P) = 0
      rw [minpoly.aeval, map_zero]
    refine ⟨⟨_, hP, hroot⟩, ?_⟩
    have h1 : ((P.map (algebraMap k F)).map (algebraMap F L)).Splits := by
      rw [Polynomial.map_map, hcomp, ← Polynomial.map_map]
      exact (IsAlgClosed.splits (P.map (algebraMap k Kb))).map _
    exact h1.of_dvd ((hP.map _).ne_zero) (Polynomial.map_dvd _ (minpoly.dvd F _ hroot))
  have hmem (x : L) : x ∈ IntermediateField.adjoin F (Set.range (algebraMap Kb L)) := by
    rw [adjoin_range_algebraMap hinc]
    trivial
  have halg : Algebra.IsAlgebraic F L := by
    have h1 : Algebra.IsAlgebraic F (IntermediateField.adjoin F (Set.range (algebraMap Kb L))) :=
      IntermediateField.isAlgebraic_adjoin fun x hx ↦ (key x hx).1
    exact ⟨fun x ↦ ((h1.isAlgebraic ⟨x, hmem x⟩).isIntegral.map
      (IntermediateField.val _)).isAlgebraic⟩
  have : Normal F L := ⟨fun x ↦ IntermediateField.splits_of_mem_adjoin F L key (hmem x)⟩
  exact {}

/-- `Gal(K̄/k) → Gal(L/F)` is bijective. -/
theorem galHom_bijective [CharZero k] :
    Function.Bijective (galHom (k := k) (Kb := Kb) (L := L) hinc) := by
  have : IsAlgClosed Kb := IsAlgClosure.isAlgClosed k
  have : Normal k Kb := IsAlgClosure.normal k Kb
  refine ⟨fun σ τ h ↦ AlgEquiv.ext fun x ↦ (algebraMap Kb L).injective ?_, fun g ↦ ?_⟩
  · exact (extendConstants_algebraMap_const (E := F) σ x).symm.trans
      ((DFunLike.congr_fun h _).trans (extendConstants_algebraMap_const τ x))
  · let : Algebra k L := ((algebraMap Kb L).comp (algebraMap k Kb)).toAlgebra
    have : IsScalarTower k Kb L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have : IsScalarTower k F L := IsScalarTower.of_algebraMap_eq fun c ↦
      ((hinc _).trans (inc_algebraMap c)).symm
    let σ : Gal(Kb/k) := (g.restrictScalars k).restrictNormal Kb
    have hσ (x : Kb) : algebraMap Kb L (σ x) = g (algebraMap Kb L x) :=
      (g.restrictScalars k).restrictNormal_commutes Kb x
    refine ⟨σ, AlgEquiv.ext fun x ↦ ?_⟩
    have hx : x ∈ IntermediateField.adjoin F (Set.range (algebraMap Kb L)) := by
      rw [adjoin_range_algebraMap hinc]
      trivial
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      rw [galHom_apply, extendConstants_algebraMap_const, hσ]
    | algebraMap x => rw [AlgEquiv.commutes, AlgEquiv.commutes]
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
    | inv x _ hx => rw [map_inv₀, map_inv₀, hx]
    | mul x y _ _ hx hy => rw [map_mul, map_mul, hx, hy]

include hinc in
omit [Algebra Kb L] [IsScalarTower Kb (Kb ⊗[k] F) L] in
/-- The stabilizer in `Gal(K̄/k)` of a finite extension of `F` in `L` is open. -/
theorem isOpen_comap_fixingSubgroup (E : IntermediateField F L) [FiniteDimensional F E] :
    IsOpen {σ : Gal(Kb/k) | ∀ x ∈ E, extendConstants (E := F) (L := L) σ x = x} := by
  let b := Module.finBasis F E
  have h1 : {σ : Gal(Kb/k) | ∀ x ∈ E, extendConstants (E := F) (L := L) σ x = x} =
      ⋂ i, {σ : Gal(Kb/k) | extendConstants (E := F) (L := L) σ (b i : L) = b i} := by
    ext σ
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    refine ⟨fun h i ↦ h _ (b i).2, fun h x hx ↦ ?_⟩
    have h2 : ((extendConstants (E := F) (L := L) σ : L →+* L).comp (algebraMap F L)) =
        algebraMap F L := RingHom.ext fun y ↦ by
      change extendConstants (E := F) (L := L) σ (algebraMap F L y) = _
      rw [hinc, extendConstants_inc]
    have h3 : x = ∑ i, algebraMap F L (b.repr ⟨x, hx⟩ i) * (b i : L) := by
      conv_lhs => rw [← show ((⟨x, hx⟩ : E) : L) = x from rfl, ← b.sum_repr ⟨x, hx⟩]
      rw [IntermediateField.coe_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [IntermediateField.coe_smul, Algebra.smul_def]
    rw [h3, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, h i]
    exact congrArg (· * _) (RingHom.congr_fun h2 _)
  rw [h1]
  exact isOpen_iInter_of_finite fun i ↦
    (isLocallyConstant_extendConstants (F := F) (b i : L)).isOpen_fiber _

variable (E : FiniteGaloisIntermediateField F L)

/-- The action of `Gal(K̄/k)` on a finite Galois extension of `F` in `L`. -/
def resHom : Gal(Kb/k) →* Gal(E/F) := (AlgEquiv.restrictNormalHom E).comp (galHom hinc)

/-- Every automorphism of a finite Galois layer extends to an automorphism of the constants. -/
theorem resHom_surjective [CharZero k] :
    Function.Surjective (resHom (k := k) (Kb := Kb) hinc E) := by
  have := isGalois_of_inc (k := k) (Kb := Kb) hinc
  exact (AlgEquiv.restrictNormalHom_surjective L).comp (galHom_bijective hinc).2

omit [Algebra Kb L] [IsScalarTower Kb (Kb ⊗[k] F) L] in
/-- Restriction of constant-field automorphisms to a finite Galois layer is locally constant. -/
theorem isLocallyConstant_resHom : IsLocallyConstant (resHom (k := k) (Kb := Kb) hinc E) := by
  refine (IsLocallyConstant.iff_exists_open _).mpr fun σ ↦ ?_
  have h1 := isOpen_comap_fixingSubgroup (k := k) (Kb := Kb) hinc E.toIntermediateField
  refine ⟨_, h1.preimage (continuous_const_mul σ⁻¹), ?_, fun τ hτ ↦ ?_⟩
  · exact (AlgEquiv.restrictNormal_eq_one_iff E.toIntermediateField
      (galHom hinc (σ⁻¹ * σ))).mp (by change resHom hinc E (σ⁻¹ * σ) = 1; simp)
  · have h2 := (AlgEquiv.restrictNormal_eq_one_iff E.toIntermediateField
      (galHom hinc (σ⁻¹ * τ))).mpr hτ
    change resHom hinc E (σ⁻¹ * τ) = 1 at h2
    rwa [map_mul, map_inv, inv_mul_eq_one, eq_comm] at h2

variable {E}

/-- A two-cocycle of `E/F` as a cochain on `Gal(K̄/k)` with values in `Lˣ`. -/
def pullCocycle (w : TwoCocycle F E) (p : Gal(Kb/k) × Gal(Kb/k)) : Lˣ :=
  Units.map (algebraMap E L : E →* L) (w.toFun (resHom hinc E p.1) (resHom hinc E p.2))

omit [Algebra Kb L] [IsScalarTower Kb (Kb ⊗[k] F) L] in
/-- Pulling a cocycle back from a finite Galois layer gives a locally constant cochain. -/
theorem isLocallyConstant_pullCocycle (w : TwoCocycle F E) :
    IsLocallyConstant (pullCocycle (k := k) (Kb := Kb) hinc w) := by
  have h := isLocallyConstant_resHom (k := k) (Kb := Kb) hinc E
  exact ((h.comp_continuous continuous_fst).prodMk (h.comp_continuous continuous_snd)).comp
    fun q ↦ Units.map (algebraMap E L : E →* L) (w.toFun q.1 q.2)

/-- A cocycle represented by values congruent to `1` over the closed point under `Q` pulls
back to a cochain trivial at `Q`. This transfers local vanishing to the geometric function field
in Lichtenbaum's *Duality theorems for curves over p-adic fields*. -/
theorem isTrivialAt_pullCocycle (hL : TauCeti.IsFunctionField Kb L) (Q : TauCeti.Place Kb L)
    (w : TwoCocycle F E)
    (h : HasTrivialCocycleAt (placeUnder (k := k) (F := F) Q).1 E (crossedProductClass w)) :
    IsTrivialAt F (pullCocycle (k := k) (Kb := Kb) hinc w) Q := by
  have : IsAlgClosed Kb := IsAlgClosure.isAlgClosed k
  obtain ⟨w', hw', h1⟩ := h
  obtain ⟨b, hb⟩ := TwoCocycle.cohomologous_iff.mp (cohomologous_of_crossedProductClass_eq hw'.symm)
  let i : Eˣ →* Lˣ := Units.map (algebraMap E L : E →* L)
  let y (σ : Gal(Kb/k)) : Lˣ := i (b (resHom hinc E σ))
  have hy : IsLocallyConstant y := (isLocallyConstant_resHom hinc E).comp fun g ↦ i (b g)
  refine ⟨y, hy, fun σ τ ρ ↦ ?_⟩
  have h2 : pullCocycle hinc w (σ, τ) * funCob F y (σ, τ) = pullCocycle hinc w' (σ, τ) := by
    refine Units.ext ?_
    have h3 := congrArg (algebraMap E L) (hb (resHom hinc E σ) (resHom hinc E τ))
    have h4 : (y (σ * τ) : L) = algebraMap E L (b (resHom hinc E σ * resHom hinc E τ)) := by
      change algebraMap E L (b (resHom hinc E (σ * τ))) = _
      rw [map_mul]
    have h5 : algebraMap E L (resHom hinc E σ (b (resHom hinc E τ) : E)) =
        (funAct F σ (y τ) : L) :=
      AlgEquiv.restrictNormalHom_apply E.toIntermediateField (galHom hinc σ) _
    change _ = algebraMap E L (w'.toFun (resHom hinc E σ) (resHom hinc E τ))
    rw [h3, map_mul, map_mul, map_mul, h5]
    change _ * (((funAct F σ (y τ) : Lˣ) / y (σ * τ) * y σ : Lˣ) : L) = _
    rw [Units.val_mul, Units.val_div_eq_div_val, h4, Units.val_inv_eq_inv_val, map_inv₀]
    change algebraMap E L _ * (_ / _ * algebraMap E L _) = _
    ring
  rw [h2]
  let R := placeAct F ρ Q
  let W : ValuationSubring E := R.integers.comap (algebraMap E L)
  have hW : W.comap (algebraMap F E) = (placeUnder (k := k) (F := F) Q).1 := by
    ext x
    have h3 : (extendConstants (E := F) (L := L) ρ).symm (algebraMap F L x) = algebraMap F L x := by
      rw [RingEquiv.symm_apply_eq, hinc, extendConstants_inc]
    rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap, mem_placeUnder,
      ← IsScalarTower.algebraMap_apply F E L, ← hinc, TauCeti.Place.mem_integers_iff,
      TauCeti.Place.mem_integers_iff]
    change (TauCeti.Place.equivOfRingEquiv _ _ _ Q).valuation _ ≤ 1 ↔ _
    rw [TauCeti.Place.valuation_equivOfRingEquiv, h3]
  have h3 := h1 (resHom hinc E σ) (resHom hinc E τ) W hW
  set z : E := (w'.toFun (resHom hinc E σ) (resHom hinc E τ) : E) - 1 with hz
  have h4 : R.valuation (algebraMap E L z) < 1 := by
    by_contra h5
    have hz0 : z ≠ 0 := fun h0 ↦ h5 (by rw [h0, map_zero, map_zero]; exact zero_lt_one)
    have h6 : z⁻¹ ∈ W := by
      rw [ValuationSubring.mem_comap, TauCeti.Place.mem_integers_iff, map_inv₀, map_inv₀]
      exact inv_le_one_of_one_le₀ (not_lt.mp h5)
    rw [← ValuationSubring.valuation_le_one_iff, map_inv₀,
      inv_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hz0))] at h6
    exact h3.not_ge h6
  refine WeilReciprocity.normResidueOrOne_eq_of_valuation_sub_lt_one
    (WeilPairing.degree_place hL R) (c := (1 : Kbˣ)) ?_
  rw [Units.val_one, map_one]
  rwa [hz, map_sub, map_one] at h4

/-- If the pullback of `w` is a cochain of constants times a locally constant coboundary,
its Brauer class comes from a central simple algebra over `k`. This finite Galois descent
completes the constant-class step in Lichtenbaum's *Duality theorems for curves over p-adic
fields*. -/
theorem exists_constant_of_pullCocycle_eq [CharZero k] {A : Type} [Ring A] [Algebra F A]
    [FiniteDimensional F A] [Algebra.IsCentral F A] [IsSimpleRing A]
    {w : TwoCocycle F E} (hw : crossedProductClass w = mk (CSA.of F A))
    {c : Gal(Kb/k) × Gal(Kb/k) → Kbˣ}
    {ψ : Gal(Kb/k) → Lˣ} (hψ : IsLocallyConstant ψ)
    (h : ∀ p, pullCocycle hinc w p = constL (c p) * funCob F ψ p) :
    ∃ (C : Type) (_ : Ring C) (_ : Algebra k C) (_ : FiniteDimensional k C)
      (_ : Algebra.IsCentral k C) (_ : IsSimpleRing C),
      mk (CSA.of F (F ⊗[k] C)) = mk (CSA.of F A) := by
  classical
  have := isGalois_of_inc (k := k) (Kb := Kb) hinc
  have : IsAlgClosed Kb := IsAlgClosure.isAlgClosed k
  have : IsGalois k Kb := IsAlgClosure.isGalois k Kb
  -- constants whose stabilizer fixes `ψ` under right translation
  obtain ⟨κ, _, hκ⟩ := (krullTopology_mem_nhds_one_iff k Kb _).mp
    ((isOpen_rightTranslationStabilizer hψ).mem_nhds
      (one_mem (rightTranslationStabilizer ψ)))
  -- a large finite Galois extension `M/F` in `L`
  let S : Set L := (Set.range fun i ↦ ((Module.finBasis F E i : E) : L)) ∪
    (Units.val '' Set.range ψ) ∪ Set.range fun i ↦ algebraMap Kb L (Module.finBasis k κ i : κ)
  have hS : Finite S := (((Set.finite_range _).union (hψ.range_finite.image _)).union
    (Set.finite_range _)).to_subtype
  let M := FiniteGaloisIntermediateField.adjoin F S
  have hSM : S ⊆ M.toIntermediateField := FiniteGaloisIntermediateField.subset_adjoin F S
  have hEM (x : L) (hx : x ∈ E.toIntermediateField) : x ∈ M.toIntermediateField := by
    let b := Module.finBasis F E
    rw [← show ((⟨x, hx⟩ : E) : L) = x from rfl, ← b.sum_repr ⟨x, hx⟩, IntermediateField.coe_sum]
    exact sum_mem fun i _ ↦ by
      rw [IntermediateField.coe_smul]
      exact IntermediateField.smul_mem _ (hSM (Or.inl (Or.inl ⟨i, rfl⟩)))
  have hψM (σ : Gal(Kb/k)) : (ψ σ : L) ∈ M.toIntermediateField :=
    hSM (Or.inl (Or.inr ⟨_, ⟨σ, rfl⟩, rfl⟩))
  let r : Gal(Kb/k) →* Gal(M/F) := resHom hinc M
  have hr : Function.Surjective r := resHom_surjective hinc M
  have hrL (σ : Gal(Kb/k)) (x : M) :
      (r σ x : L) = extendConstants (E := F) (L := L) σ (x : L) :=
    AlgEquiv.restrictNormalHom_apply M.toIntermediateField (galHom hinc σ) x
  let U : Subgroup Gal(Kb/k) := r.ker
  have hU (u) (hu : u ∈ U) (x : L) (hx : x ∈ M.toIntermediateField) :
      extendConstants (E := F) (L := L) u x = x :=
    (AlgEquiv.restrictNormal_eq_one_iff M.toIntermediateField (galHom hinc u)).mp hu x hx
  have hUKb (u) (hu : u ∈ U) (x : Kb) (hx : algebraMap Kb L x ∈ M.toIntermediateField) :
      u x = x := (algebraMap Kb L).injective (by
    rw [← extendConstants_algebraMap_const (E := F) (L := L) u x, hU u hu _ hx])
  have hψU (σ u : Gal(Kb/k)) (hu : u ∈ U) : ψ (σ * u) = ψ σ := by
    refine mem_rightTranslationStabilizer.mp (hκ ?_) σ
    change u ∈ κ.fixingSubgroup
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    let b := Module.finBasis k κ
    rw [← show ((⟨x, hx⟩ : κ) : Kb) = x from rfl, ← b.sum_repr ⟨x, hx⟩, IntermediateField.coe_sum,
      map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [IntermediateField.coe_smul, map_smul, hUKb u hu _ (hSM (Or.inr ⟨i, rfl⟩))]
  -- the corresponding extension of `k`
  have hUopen : IsOpen (U : Set Gal(Kb/k)) := by
    have h1 := isOpen_comap_fixingSubgroup (k := k) (Kb := Kb) hinc M.toIntermediateField
    convert h1 using 1
    ext u
    exact AlgEquiv.restrictNormal_eq_one_iff M.toIntermediateField (galHom hinc u)
  let κ' : IntermediateField k Kb := IntermediateField.fixedField U
  have hκU : κ'.fixingSubgroup = U :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨U, U.isClosed_of_isOpen hUopen⟩
  have hκ' : FiniteDimensional k κ' ∧ IsGalois k κ' :=
    (InfiniteGalois.isOpen_and_normal_iff_finite_and_isGalois κ').mp (by
      rw [hκU]
      exact ⟨hUopen, inferInstance⟩)
  have := hκ'.1
  have := hκ'.2
  let r' : Gal(Kb/k) →* Gal(κ'/k) := AlgEquiv.restrictNormalHom κ'
  have hr' : Function.Surjective r' := AlgEquiv.restrictNormalHom_surjective Kb
  have hker : r.ker = r'.ker := by
    change U = _
    rw [← hκU]
    ext u
    rw [IntermediateField.mem_fixingSubgroup_iff, MonoidHom.mem_ker]
    exact (AlgEquiv.restrictNormal_eq_one_iff κ' u).symm
  let θ : Gal(M/F) ≃* Gal(κ'/k) := (QuotientGroup.quotientKerEquivOfSurjective r hr).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq hker).trans
      (QuotientGroup.quotientKerEquivOfSurjective r' hr'))
  have hθr (σ : Gal(Kb/k)) : θ (r σ) = r' σ := by
    have h1 : (QuotientGroup.quotientKerEquivOfSurjective r hr).symm (r σ) = σ := by
      rw [MulEquiv.symm_apply_eq]
      rfl
    change (QuotientGroup.quotientKerEquivOfSurjective r' hr')
      (QuotientGroup.quotientMulEquivOfEq hker
        ((QuotientGroup.quotientKerEquivOfSurjective r hr).symm (r σ))) = _
    rw [h1]
    rfl
  have hιmem (x : κ') : algebraMap Kb L x ∈ M.toIntermediateField := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup M.toIntermediateField,
      IntermediateField.mem_fixedField_iff]
    intro g hg
    obtain ⟨σ, rfl⟩ := (galHom_bijective (k := k) (Kb := Kb) hinc).2 g
    rw [galHom_apply, extendConstants_algebraMap_const]
    refine congrArg _ ((IntermediateField.mem_fixedField_iff _ _).mp x.2 σ ?_)
    exact (AlgEquiv.restrictNormal_eq_one_iff M.toIntermediateField (galHom hinc σ)).mpr fun y hy ↦
      (IntermediateField.mem_fixingSubgroup_iff _ _).mp hg y hy
  let ι : κ' →+* M := ((algebraMap Kb L).comp (algebraMap κ' Kb)).codRestrict
    M.toIntermediateField hιmem
  have hιL (x : κ') : (ι x : L) = algebraMap Kb L x := rfl
  have hθ (g : Gal(M/F)) (x : κ') : ι (θ g x) = g (ι x) := by
    obtain ⟨σ, rfl⟩ := hr g
    refine Subtype.ext ?_
    rw [hθr, hrL, hιL, hιL, extendConstants_algebraMap_const]
    exact congrArg _ (AlgEquiv.restrictNormalHom_apply κ' σ x)
  -- the inflation of `w` to `M`, changed by `ψ`
  let : Algebra E M :=
    (IntermediateField.inclusion (E := E.toIntermediateField) hEM).toRingHom.toAlgebra
  have : IsScalarTower F E M := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hcomm (g : Gal(M/F)) (x : E) :
      IsScalarTower.toAlgHom F E M (AlgEquiv.restrictNormalHom E g x) =
        g (IsScalarTower.toAlgHom F E M x) := AlgEquiv.restrictNormal_commutes g E x
  have hw' := (crossedProductClass_comap (AlgEquiv.restrictNormalHom E)
    (IsScalarTower.toAlgHom F E M) hcomm w).trans hw
  let s := Function.surjInv hr
  have hψs (σ : Gal(Kb/k)) : ψ (s (r σ)) = ψ σ := by
    have h1 : σ⁻¹ * s (r σ) ∈ U := by
      change r _ = 1
      rw [map_mul, map_inv, Function.surjInv_eq hr, inv_mul_cancel]
    rw [← hψU σ _ h1, mul_inv_cancel_left]
  let y (g : Gal(M/F)) : Mˣ := (Units.mk0 ⟨(ψ (s g) : L), hψM _⟩ fun h0 ↦
    (ψ (s g)).ne_zero (congrArg Subtype.val h0))⁻¹
  have hy (σ : Gal(Kb/k)) : ((y (r σ) : M) : L) = (ψ σ : L)⁻¹ := by
    rw [← hψs]
    rfl
  have hy' (σ : Gal(Kb/k)) : (((y (r σ))⁻¹ : Mˣ) : L) = (ψ σ : L) := by
    rw [← hψs]
    exact congrArg (fun u : Mˣ ↦ ((u : M) : L)) (inv_inv _)
  obtain ⟨w₂, hw₂, hw₂y⟩ := BrauerLocalCocycle.exists_twist
    (w.comap (AlgEquiv.restrictNormalHom E) (IsScalarTower.toAlgHom F E M) hcomm) y
  have hrE (σ : Gal(Kb/k)) : AlgEquiv.restrictNormalHom E (r σ) = resHom hinc E σ := by
    refine AlgEquiv.ext fun x ↦ Subtype.ext ?_
    have h1 := congrArg (Subtype.val : M → L)
      (AlgEquiv.restrictNormal_commutes (r σ) E x)
    exact (h1.trans (hrL σ _)).trans
      (AlgEquiv.restrictNormalHom_apply E.toIntermediateField (galHom hinc σ) x).symm
  have hconst (σ τ : Gal(Kb/k)) :
      ((w₂.toFun (r σ) (r τ) : M) : L) = algebraMap Kb L (c (σ, τ)) := by
    have h1 : (((w.toFun (resHom hinc E σ) (resHom hinc E τ) : E) : L)) =
        algebraMap Kb L (c (σ, τ)) * ((funAct F σ (ψ τ) : L) / ψ (σ * τ) * ψ σ) := by
      have h2 := congrArg (Units.val : Lˣ → L) (h (σ, τ))
      refine h2.trans ?_
      rw [Units.val_mul, funCob, Units.val_mul, Units.val_div_eq_div_val]
      rfl
    have h2 : ((r σ (y (r τ) : M) : M) : L) = (funAct F σ (ψ τ) : L)⁻¹ := by
      rw [hrL, hy, map_inv₀]
      rfl
    have h3 := congrArg (Subtype.val : M → L) (hw₂y (r σ) (r τ))
    rw [h3, TwoCocycle.comap_toFun, hrE, hrE, ← map_mul r]
    change ((w.toFun (resHom hinc E σ) (resHom hinc E τ) : E) : L) * ((r σ (y (r τ) : M) : M) : L) *
      (((y (r (σ * τ)))⁻¹ : Mˣ) : L) * ((y (r σ) : M) : L) = _
    rw [h1, h2, hy, hy']
    have h4 := (funAct F σ (ψ τ)).ne_zero
    have h5 := (ψ σ).ne_zero
    have h6 := (ψ (σ * τ)).ne_zero
    field_simp
  -- the constants as a cocycle of `κ'/k`
  have hmem (a b : Gal(κ'/k)) :
      ∃ t : κ'ˣ, ι (t : κ') = w₂.toFun (θ.symm a) (θ.symm b) := by
    obtain ⟨σ, hσ⟩ := hr (θ.symm a)
    obtain ⟨τ, hτ⟩ := hr (θ.symm b)
    have h1 : (c (σ, τ) : Kb) ∈ κ' := by
      rw [IntermediateField.mem_fixedField_iff]
      intro u hu
      refine hUKb u hu _ ?_
      rw [← hconst]
      exact Subtype.prop _
    refine ⟨Units.mk0 ⟨c (σ, τ), h1⟩ fun h0 ↦ (c (σ, τ)).ne_zero (congrArg Subtype.val h0),
      Subtype.ext ?_⟩
    rw [← hσ, ← hτ, hconst]
    rfl
  choose t ht using hmem
  let c₀ : TwoCocycle k κ' :=
    { toFun := t
      isMulCocycle₂ := fun a b d ↦ Units.ext (ι.injective (by
        have h1 := congrArg (Units.val : Mˣ → M)
          (w₂.isMulCocycle₂ (θ.symm a) (θ.symm b) (θ.symm d))
        have h2 : ι (a (t b d : κ')) = θ.symm a (ι (t b d)) := by
          rw [← hθ, MulEquiv.apply_symm_apply]
        change ι ((t (a * b) d : κ') * t a b) = ι (a (t b d : κ') * t a (b * d))
        rw [map_mul, map_mul, h2, ht, ht, ht, ht, map_mul θ.symm, map_mul θ.symm]
        exact h1)) }
  refine ⟨CrossedProduct c₀, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, ?_⟩
  rw [mk_tensor_crossedProduct θ ι (fun x ↦ Subtype.ext ?_) hθ c₀ w₂ fun g g' ↦ ?_,
    ← crossedProductClass_eq_of_cohomologous hw₂, hw']
  · change algebraMap Kb L (algebraMap k Kb x) = algebraMap F L (algebraMap k F x)
    rw [hinc, inc_algebraMap]
  · change _ = ι (t (θ g) (θ g'))
    rw [ht, MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply]

end SectionConjecture.Standard
