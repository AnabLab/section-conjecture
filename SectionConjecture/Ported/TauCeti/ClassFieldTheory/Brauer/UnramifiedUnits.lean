/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
import SectionConjecture.Ported.TauCeti.ClassFieldTheory.Brauer.BrBaseChange
import SectionConjecture.Ported.TauCeti.LocalField.UnitFiltration.Unramified

/-!
# Unit-valued cocycles over unramified layers

Ported from the TauCetiProject/TauCeti repository at
`e4721ea70b3301070d39323ed3a4791b423c9e3b`, file
`TauCeti/NumberTheory/ClassFieldTheory/Brauer/Unramified.lean`.
Only the lemmas for vanishing of unit-valued cocycles are included, together with
`exists_relBrCocycle_eq` from `TauCeti/NumberTheory/ClassFieldTheory/Brauer/Basic.lean`
at the same revision.
The last step uses definitional equality for the base change of a cocycle.
Imports use the earlier base change port and omit the module system.
-/

open ValuativeRel groupCohomology

namespace TauCeti.ClassFieldTheory

open ContCohomology

section Relative

variable (K : Type) [Field K] (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L]
  [Normal K L] (σ : L →ₐ[K] SeparableClosure K)

/-- **A cocycle on `G_K` read off `Gal(L/K)` is a relative Brauer cocycle.** If a continuous
`2`-cocycle `z` on `G_K` with values in `(Kˢ)ˣ` takes at `(g, h)` the value `σ (u (g|_L, h|_L))`
for some function `u` on `Gal(L/K) × Gal(L/K)` with values in `Lˣ`, then `u` is a `2`-cocycle `c`
and `z = relBrCocycle K L σ c`, so that the class of `z` is `relBrInfl K L σ [c]`
(`relBrInfl_H2π`). -/
theorem exists_relBrCocycle_eq (z : Z2 (AbsoluteGaloisGroup K) (UnitsCoeff K))
    (u : Gal(L/K) × Gal(L/K) → Lˣ)
    (hz : ∀ g h : AbsoluteGaloisGroup K, (z.1 (g, h) : UnitsCoeff K) =
      embeddedUnitsEquivInvariants K L σ
        (.ofMul (u (σ.restrictNormalHom g, σ.restrictNormalHom h)))) :
    ∃ c : groupCohomology.cocycles₂ (Rep.ofMulDistribMulAction Gal(L/K) Lˣ),
      (∀ p, (Rep.toAdditive (c p)).toMul = u p) ∧ relBrCocycle K L σ c = z := by
  -- The embedding `Lˣ → (Kˢ)ˣ` by `σ` is injective and equivariant along `σ.restrictNormalHom`,
  -- which is surjective, so the cocycle identity of `z` gives that of `u`.
  let Φ : Rep.ofMulDistribMulAction Gal(L/K) Lˣ →+ UnitsCoeff K :=
    ((AddSubgroup.subtype _).comp (embeddedUnitsEquivInvariants K L σ).toAddMonoidHom).comp
      Rep.toAdditive.toAddMonoidHom
  have hΦ : Function.Injective Φ :=
    Subtype.val_injective.comp ((embeddedUnitsEquivInvariants K L σ).injective.comp
      Rep.toAdditive.injective)
  let f : Gal(L/K) × Gal(L/K) → Rep.ofMulDistribMulAction Gal(L/K) Lˣ :=
    fun p ↦ Rep.toAdditive.symm (.ofMul (u p))
  have hf : f ∈ groupCohomology.cocycles₂ (Rep.ofMulDistribMulAction Gal(L/K) Lˣ) := by
    rw [groupCohomology.mem_cocycles₂_iff]
    intro s t r
    obtain ⟨g, rfl⟩ := σ.restrictNormalHom_surjective s
    obtain ⟨h, rfl⟩ := σ.restrictNormalHom_surjective t
    obtain ⟨j, rfl⟩ := σ.restrictNormalHom_surjective r
    have hΦf (a b : AbsoluteGaloisGroup K) :
        Φ (f (σ.restrictNormalHom a, σ.restrictNormalHom b)) = z.1 (a, b) :=
      (hz a b).symm
    have hΦρ (a : AbsoluteGaloisGroup K) (m : Rep.ofMulDistribMulAction Gal(L/K) Lˣ) :
        Φ ((Rep.ofMulDistribMulAction Gal(L/K) Lˣ).ρ (σ.restrictNormalHom a) m) = a • Φ m :=
      embeddedUnitsEquivInvariants_restrictNormalHom_smul K L σ a (Rep.toAdditive m)
    apply hΦ
    rw [← map_mul, ← map_mul, map_add, map_add, hΦρ, hΦf, hΦf, hΦf, hΦf]
    exact (mem_Z2_iff.1 z.2).2 g h j
  refine ⟨⟨f, hf⟩, fun _ ↦ rfl, Subtype.ext (funext fun ⟨g, h⟩ ↦ ?_)⟩
  exact (relBrCocycle_apply K L σ _ g h).trans (hz g h).symm

end Relative

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

variable (L : Type) [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
  [FiniteDimensional K L] [IsGalois K L] [IsUnramified K L]

/-- **A unit-valued cocycle of an unramified layer is a coboundary.** If a `2`-cocycle of
`Gal(L/K)` with values in `Lˣ` takes all its values in the units `U(L,0)` of valuation one, its
class in `H²(Gal(L/K), Lˣ)` vanishes. -/
theorem H2π_eq_zero_of_forall_mem_unitFiltration_zero
    (c : cocycles₂ (Rep.ofMulDistribMulAction (L ≃ₐ[K] L) Lˣ))
    (hc : ∀ g h, (Rep.toAdditive (c (g, h))).toMul ∈ unitFiltration L 0) :
    H2π _ c = 0 := by
  set A := Rep.ofMulDistribMulAction (L ≃ₐ[K] L) (unitFiltration L 0)
  -- The cocycle `c`, read in `U(L,0)`.
  let c' : (L ≃ₐ[K] L) × (L ≃ₐ[K] L) → A := fun p ↦ Additive.ofMul ⟨_, hc p.1 p.2⟩
  -- Up to the identifications `Additive.ofMul`, `Rep.toAdditive` and the coercion from `U(L,0)`,
  -- which are all identities, the inclusion sends `c' p` to `c p`.
  have hc' (p) : (unitFiltrationZeroIncl K L).hom (c' p) = c p :=
    (unitFiltrationZeroIncl_apply K L (c' p)).trans (ofMul_toMul (Rep.toAdditive (c p)))
  have hmem : c' ∈ cocycles₂ A := by
    rw [mem_cocycles₂_iff]
    intro g h j
    apply unitFiltrationZeroIncl_injective K L
    simp only [map_add, hc']
    rw [Rep.hom_comm_apply, hc']
    exact (mem_cocycles₂_iff (c : _ → _)).1 c.2 g h j
  have hmap : mapCocycles₂ (MonoidHom.id _) (unitFiltrationZeroIncl K L) ⟨c', hmem⟩ = c :=
    cocycles₂_ext fun g h ↦ hc' (g, h)
  -- `H²(Gal(L/K), U(L,0))` vanishes, since `U(L,0)` has no Tate cohomology.
  have : Subsingleton (H2 A) := ModuleCat.isZero_iff_subsingleton.1 <|
    (TauCeti.TateCohomology.isZero_tateCohomology_unitFiltration_zero_of_isUnramified
      (K := K) (L := L) 2).of_iso ((_root_.TateCohomology.isoGroupCohomology 2).app _).symm
  rw [← hmap, ← H2π_comp_map_apply, Subsingleton.elim (H2π A ⟨c', hmem⟩) 0, map_zero]

/-- **A continuous cocycle read off an unramified layer with unit values is a coboundary.** If a
continuous `2`-cocycle `z` on `G_K` with values in `(Kˢ)ˣ` takes at `(g, h)` the value
`σ (u (g|_L, h|_L))`, for a function `u` on `Gal(L/K) × Gal(L/K)` with values in the units `U(L,0)`
of valuation one, then the class of `z` in `H²(G_K, (Kˢ)ˣ)` vanishes. -/
theorem mk_eq_zero_of_forall_mem_unitFiltration_zero (σ : L →ₐ[K] SeparableClosure K)
    (z : ContCohomology.Z2 (AbsoluteGaloisGroup K) (UnitsCoeff K)) (u : Gal(L/K) × Gal(L/K) → Lˣ)
    (hu : ∀ p, u p ∈ unitFiltration L 0)
    (hz : ∀ g h : AbsoluteGaloisGroup K, (z.1 (g, h) : UnitsCoeff K) =
      embeddedUnitsEquivInvariants K L σ
        (.ofMul (u (σ.restrictNormalHom g, σ.restrictNormalHom h)))) :
    (z : ContCohomology.H2 (AbsoluteGaloisGroup K) (UnitsCoeff K)) = 0 := by
  obtain ⟨c, hcu, rfl⟩ := exists_relBrCocycle_eq K L σ z u hz
  apply (unitsRepH2Equiv K).injective
  rw [map_zero, ← relBrInfl_H2π,
    H2π_eq_zero_of_forall_mem_unitFiltration_zero K L c fun g h ↦ (hcu _).symm ▸ hu _, map_zero]

/-- **A class inflated along an unramified layer with unit values vanishes locally.** Let `E/F`
be a finite normal extension, embedded in `Fˢ` by `σ`, and let `K` be an `F`-algebra with a finite
unramified Galois extension `L/K` receiving `E`. If a `2`-cocycle `c` of `Gal(E/F)` with values in
`Eˣ` takes all its values in the units `U(L,0)` of valuation one after the inclusion `Eˣ → Lˣ`, then
the base change to `K` of the class inflated from `c` vanishes. -/
theorem brBaseChange_relBrInfl_eq_zero (F : Type) [Field F] [Algebra F K] [Algebra F L]
    [IsScalarTower F K L] (E : Type) [Field E] [Algebra F E] [FiniteDimensional F E] [Normal F E]
    [Algebra E L] [IsScalarTower F E L] (σ : E →ₐ[F] SeparableClosure F)
    (c : cocycles₂ (Rep.ofMulDistribMulAction Gal(E/F) Eˣ))
    (hc : ∀ g h, Units.map (algebraMap E L : E →* L) (Rep.toAdditive (c (g, h))).toMul ∈
      unitFiltration L 0) :
    brBaseChange F K (relBrInfl F E σ (H2π _ c)) = 0 := by
  rw [brBaseChange_relBrInfl F K E L σ IsSepClosed.lift, H2π_comp_map_apply,
    H2π_eq_zero_of_forall_mem_unitFiltration_zero K L _ fun g h ↦ ?_, map_zero]
  exact hc _ _

end TauCeti.ClassFieldTheory
