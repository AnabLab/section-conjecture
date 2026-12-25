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
      (continuousCohomology 0 M' →+ AddCircle (1 : ℚ))) := by
  sorry

end FiniteDuality

namespace TateLevels

variable {k : Type} [Field k] (A : AbVar k) (L : Type) [Field L] [Algebra k L]
  (p : ℕ) [Fact p.Prime] (n : ℕ)

omit [Fact p.Prime] in
/-- `A[p^n](L̄)` is a smooth discrete `G_L`-module. -/
theorem isSmoothDiscrete_levelZ : IsSmoothDiscrete ℤ (levelZ A L p n) where
  discreteTopology := inferInstanceAs (DiscreteTopology (Level A L p n))
  stabilizer_isOpen x := by
    have hc : IsLocallyConstant fun σ : Field.absoluteGaloisGroup L ↦ (levelZ A L p n).ρ σ x :=
      IsLocallyConstant.desc (fun σ : Field.absoluteGaloisGroup L ↦ ((levelZ A L p n).ρ σ x :
        TateModuleLevel p (A.Point (AlgebraicClosure L)) n)) Subtype.val
        (A.continuous_action (K := L) (x : TateModuleLevel p (A.Point (AlgebraicClosure L)) n).val)
        Subtype.val_injective
    exact hc.isOpen_fiber x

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
D. Mumford, *Abelian Varieties*, §20, p. 184. Equivalently, `Aᵛ[m]` is the Cartier dual of `A[m]` (Milne, I, Theorem 9.1, for the
isogeny `m_A`). Searched Mathlib, TauCeti and openai/math: openai/math constructs a
scheme-theoretic Weil pairing for abelian schemes with `DualData` and an isogeny to the dual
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
