import SectionConjecture.AbelianVarieties.GoodReduction
import SectionConjecture.AbelianVarieties.GoodReductionSpecialHom
import SectionConjecture.Foundations.AbVarBridge
import TauCeti.AlgebraicGeometry.AbelianVariety.End.Basic
import TauCeti.AlgebraicGeometry.AbelianVariety.MorphismGroup

/-!
# The `p`-rank of an isogeny factor of kernels

Used in the conclusion of Proposition 3.1 (`prop:metrored`, metrodisks.tex l.218–237): "the
complement to the pullback of `J_Y` has potentially good reduction of `p`-rank zero […] The
isogeny decomposition specializes to an isogeny, since the maps and an inverse up to an integer
extend to the good models."

Over a discrete valuation ring, let `B` be an isogeny factor of `∏_i A_i` (`Σ_i s_i t_i = [N]`)
whose maps `t_i` land in the kernels of maps `r_i : A_i → C_i` that are surjective up to an
integer (`r_i u_i = [M_i]`). If each `A_i` and `C_i` have good models of the same `p`-rank,
the good model of `B` has `p`-rank zero (`pRank_eq_zero_of_sum_comp_eq`).

Searched Mathlib, TauCeti and openai/math for the `p`-rank of abelian varieties over fields of
characteristic `p` and its behaviour under isogeny: none has it. openai/math has the Néron
extension property of abelian schemes (`neron_extension_of_abelian_hom`), which is the first step
of the proof; the project uses it in `GoodModel.pRank_eq` (`GoodReductionUnique.lean`).
-/

namespace SectionConjecture.Standard

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open scoped TauCeti.AlgebraicGeometry.AbelianVariety.Hom

variable {k : Type} [Field k]

/-- **Standard result.** Let `O ⊆ k` be a discrete valuation ring with fraction field `k`, and `p`
a prime. Let `B`, `A_i`, `C_i` (`i` in a finite set) be abelian varieties over `k`, with
homomorphisms `t_i : B → A_i`, `s_i : A_i → B`, `r_i : A_i → C_i` and `u_i : C_i → A_i` such that
`Σ_i s_i ∘ t_i = [N]` on `B` with `N > 0`, `r_i ∘ t_i = 0`, and `r_i ∘ u_i = [M_i]` with
`M_i > 0`. Suppose `A_i` and `C_i` have good models `𝒜_i`, `𝒞_i` over `O` whose special fibres
have the same `p`-rank. Then every good model of `B` over `O` has special fibre of `p`-rank zero.

Proof in the literature. By the Néron property of abelian schemes over a discrete valuation ring,
the homomorphisms extend uniquely to the good models, so the three relations hold on the special
fibres `B₀`, `A_{i,0}`, `C_{i,0}` (S. Bosch, W. Lütkebohmert, M. Raynaud, *Néron Models*,
Springer, 1990, §1.2, Definition 1 and Proposition 8). Over an algebraic closure `κ̄` of the
residue field, the Tate module `T_p` of the `κ̄`-points of an abelian variety is free of finite
rank, its rank being the `p`-rank (D. Mumford, *Abelian Varieties*, §4: `A[p^m](κ̄) ≅ (ℤ/p^m)^f`
with `f ≤ dim A` in characteristic `p`, and `(ℤ/p^m)^{2 dim A}` otherwise).
Since `T_p(r_{i,0}) ∘ T_p(u_{i,0}) = M_i`, the image of `T_p(r_{i,0})` has full rank, so its kernel
has rank `rank T_p A_{i,0} − rank T_p C_{i,0} = 0` and vanishes. The map
`(T_p(t_{i,0}))_i : T_p B₀ → ⊕_i T_p A_{i,0}` is injective, since `Σ_i T_p(s_{i,0})` composed with
it is multiplication by `N` on a torsion-free module, and it lands in `⊕_i ker T_p(r_{i,0}) = 0`.
So `T_p B₀ = 0`. -/
theorem pRank_eq_zero_of_sum_comp_eq (O : ValuationSubring k) [IsDiscreteValuationRing O]
    (p : ℕ) [Fact p.Prime] {B : AbelianVariety k} {ι : Type} [Fintype ι]
    {A C : ι → AbelianVariety k} (t : ∀ i, B ⟶ A i) (s : ∀ i, A i ⟶ B)
    (r : ∀ i, A i ⟶ C i) (u : ∀ i, C i ⟶ A i) {N : ℕ} (hN : 0 < N)
    (h : ∑ i, AbelianVariety.End.ofHom (t i ≫ s i) = (N : AbelianVariety.End B))
    (htr : ∀ i, t i ≫ r i = 1) {M : ι → ℕ} (hM : ∀ i, 0 < M i)
    (hur : ∀ i, AbelianVariety.End.ofHom (u i ≫ r i) = (M i : AbelianVariety.End (C i)))
    (𝒜 : ∀ i, (ofTC (A i)).GoodModel O) (𝒞 : ∀ i, (ofTC (C i)).GoodModel O)
    (hAC : ∀ i, (𝒜 i).pRank p = (𝒞 i).pRank p) (ℬ : (ofTC B).GoodModel O) :
    ℬ.pRank p = 0 := by
  open TauCeti in
  open scoped CategoryTheory.MonObj in
  classical
  choose T hT using fun i => (ℬ.existsUnique_isExtension (𝒜 i) (t i)).exists
  choose S hS using fun i => ((𝒜 i).existsUnique_isExtension ℬ (s i)).exists
  choose R hR using fun i => ((𝒜 i).existsUnique_isExtension (𝒞 i) (r i)).exists
  choose U hU using fun i => ((𝒞 i).existsUnique_isExtension (𝒜 i) (u i)).exists
  have : ∀ i, IsMonHom (T i) := fun i => (hT i).1
  have : ∀ i, IsMonHom (S i) := fun i => (hS i).1
  have : ∀ i, IsMonHom (R i) := fun i => (hR i).1
  have : ∀ i, IsMonHom (U i) := fun i => (hU i).1
  -- The three relations hold on the good models, by uniqueness of extensions.
  have hts : ∏ i, (T i ≫ S i) = 𝟙 ℬ.sch ^ N := by
    have hf : ∏ i, (t i ≫ s i) = 𝟙 B ^ N := by
      rw [← AbelianVariety.End.toHom_natCast, ← h]
      exact (toMul_sum _ _).symm
    have e := SAV.AbVar.GoodModel.IsExtension.prod Finset.univ fun i => (hT i).comp (hS i)
    rw [hf] at e
    exact e.unique (ℬ.isExtension_id.pow N)
  have htr' i : T i ≫ R i = 1 := by
    have e := (hT i).comp (hR i)
    rw [htr i] at e
    exact e.unique (ℬ.isExtension_one (𝒞 i))
  have hur' i : U i ≫ R i = 𝟙 (𝒞 i).sch ^ M i := by
    have hf : u i ≫ r i = 𝟙 (C i) ^ M i := by
      rw [← AbelianVariety.End.toHom_natCast, ← hur i]
      rfl
    have e := (hU i).comp (hR i)
    rw [hf] at e
    exact e.unique ((𝒞 i).isExtension_id.pow (M i))
  -- On points of the geometric special fibres.
  let g := specialGeometric O
  let pT i := ℬ.pointHom (𝒜 i) g (T i)
  let pS i := (𝒜 i).pointHom ℬ g (S i)
  let pR i := (𝒜 i).pointHom (𝒞 i) g (R i)
  let pU i := (𝒞 i).pointHom (𝒜 i) g (U i)
  have pts : ∑ i, (pS i).comp (pT i) = N • AddMonoidHom.id _ := by
    ext x
    apply Additive.toMul.injective
    let φ : (ℬ.sch ⟶ ℬ.sch) →* (specOver g ⟶ ℬ.sch) :=
      { toFun := fun F => Additive.toMul x ≫ F
        map_one' := MonObj.comp_one _
        map_mul' := MonObj.comp_mul _ }
    have e := congrArg φ hts
    rw [map_prod] at e
    simp only [φ, MonoidHom.coe_mk, OneHom.coe_mk, MonObj.comp_pow, Category.comp_id] at e
    rw [AddMonoidHom.finsetSum_apply, AddMonoidHom.smul_apply, AddMonoidHom.id_apply]
    refine (toMul_sum (M := specOver g ⟶ ℬ.sch) Finset.univ fun i => pS i (pT i x)).trans ?_
    refine Eq.trans ?_ (toMul_nsmul (α := specOver g ⟶ ℬ.sch) N x).symm
    rw [← e]
    refine Finset.prod_congr rfl fun i _ => ?_
    change (Additive.toMul x ≫ T i) ≫ S i = _
    exact Category.assoc _ _ _
  have ptr i : (pR i).comp (pT i) = 0 := by
    ext x
    apply Additive.toMul.injective
    change (Additive.toMul x ≫ T i) ≫ R i = 1
    rw [Category.assoc, htr' i, MonObj.comp_one]
  have pur i : (pR i).comp (pU i) = M i • AddMonoidHom.id _ := by
    ext y
    apply Additive.toMul.injective
    rw [AddMonoidHom.smul_apply, AddMonoidHom.id_apply]
    refine Eq.trans ?_ (toMul_nsmul (α := specOver g ⟶ (𝒞 i).sch) (M i) y).symm
    change (Additive.toMul y ≫ U i) ≫ R i = _
    rw [Category.assoc, hur' i, MonObj.comp_pow, Category.comp_id]
  -- On Tate modules.
  have := ℬ.free_specialGeometricTate p
  have : ∀ i, Module.Free ℤ_[p] (TateModule p ((𝒜 i).PointOf g)) :=
    fun i => (𝒜 i).free_specialGeometricTate p
  have : ∀ i, Module.Finite ℤ_[p] (TateModule p ((𝒜 i).PointOf g)) :=
    fun i => (𝒜 i).finite_specialGeometricTate p
  have : ∀ i, Module.Free ℤ_[p] (TateModule p ((𝒞 i).PointOf g)) :=
    fun i => (𝒞 i).free_specialGeometricTate p
  have : ∀ i, Module.Finite ℤ_[p] (TateModule p ((𝒞 i).PointOf g)) :=
    fun i => (𝒞 i).finite_specialGeometricTate p
  have key := subsingleton_of_sum_comp_eq (R := ℤ_[p])
    (fun i => TateModule.mapLinearMap (pT i)) (fun i => TateModule.mapLinearMap (pS i))
    (fun i => TateModule.mapLinearMap (pR i)) (fun i => TateModule.mapLinearMap (pU i))
    hN
    (fun v => by
      have e := congrArg (fun φ => tateMapHom p φ v) pts
      simpa only [map_sum, map_nsmul, AddMonoidHom.finsetSum_apply, AddMonoidHom.smul_apply,
        tateMapHom_apply, TateModule.map_comp, TateModule.map_id, AddMonoidHom.comp_apply,
        AddMonoidHom.id_apply, TateModule.mapLinearMap_apply] using e)
    (fun i v => by
      have e := congrArg (fun φ => tateMapHom p φ v) (ptr i)
      simpa only [map_zero, AddMonoidHom.zero_apply, tateMapHom_apply, TateModule.map_comp,
        AddMonoidHom.comp_apply, TateModule.mapLinearMap_apply] using e)
    hM
    (fun i y => by
      have e := congrArg (fun φ => tateMapHom p φ y) (pur i)
      simpa only [map_nsmul, AddMonoidHom.smul_apply, tateMapHom_apply, TateModule.map_comp,
        TateModule.map_id, AddMonoidHom.comp_apply, AddMonoidHom.id_apply,
        TateModule.mapLinearMap_apply] using e)
    hAC
  exact Module.finrank_zero_of_subsingleton

end SectionConjecture.Standard
