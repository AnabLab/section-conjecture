import SectionConjecture.Standard.BoundedCosetCoordinates
import SectionConjecture.Standard.ConnectedEtale
import SectionConjecture.Standard.InertiaNorm
import SectionConjecture.Standard.IntegralTorsionCoordinates
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.RingTheory.Valuation.RamificationGroup

/-!
# Inertia on the connected part of the Tate module

For an abelian variety `A` with a good model `𝒜`, `L = 𝒜.connectedTate` is the kernel of the
reduction map `T = T_p A(Ω) → U = T_p 𝒜(κ(W))`, the Tate module of the connected part `G^0` of
`G = 𝒜[p^∞]`.

* `finrank_orthogonal_connectedTate_le_pRank`: for a right-nondegenerate bilinear form `e` on `T`,
  the right orthogonal of `L` has rank at most `f = rank U`, the `p`-rank. It embeds into the dual
  of `T ⧸ L ≅ U`.
* `eq_zero_of_mem_connectedTate_of_inertia`: for `k/ℚ_p` finite and `Ω = ℂ_p`, a `ℤ_p`-linear form
  on `T` that is invariant under inertia on `L` vanishes on `L`: `T_p(G^0)` has no nonzero
  unramified quotient (Tate's theorem).
-/

noncomputable section

open TauCeti

namespace SectionConjecture.Standard

section Orthogonal

variable {k : Type} [Field k] {A : SAV.AbVar k} {O : ValuationSubring k} (𝒜 : A.GoodModel O)
  {Ω : Type} [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] {W : ValuationSubring Ω}
  (hW : W.comap (algebraMap k Ω) = O) (p : ℕ) [Fact p.Prime]

/-- The right orthogonal of the connected part `L` for a right-nondegenerate bilinear form on
`T` has rank at most the `p`-rank: `y ↦ e(·, y)` embeds it into the dual of `T ⧸ L ≅ U`, which
is free of rank `f`. -/
theorem finrank_orthogonal_connectedTate_le_pRank
    (e : LinearMap.BilinForm ℤ_[p] (TateModule p (A.Point Ω)))
    (hnd : ∀ y, (∀ x, e x y = 0) → y = 0) :
    Module.finrank ℤ_[p] (e.orthogonal (𝒜.connectedTate hW p)) ≤ 𝒜.pRank p := by
  have := free_specialTate 𝒜 hW p
  have := finite_specialTate 𝒜 hW p
  let L := 𝒜.connectedTate hW p
  let f : e.orthogonal L →ₗ[ℤ_[p]] L.dualAnnihilator :=
    (e.flip.domRestrict (e.orthogonal L)).codRestrict L.dualAnnihilator fun y ↦
      (Submodule.mem_dualAnnihilator _).mpr fun x hx ↦
        (LinearMap.BilinForm.mem_orthogonal_iff.mp y.2) x hx
  let q : (TateModule p (A.Point Ω) ⧸ L) ≃ₗ[ℤ_[p]] 𝒜.SpecialTate hW p :=
    (𝒜.tateReduction hW p).quotKerEquivOfSurjective (tateReduction_surjective 𝒜 hW p)
  let i : L.dualAnnihilator ≃ₗ[ℤ_[p]] Module.Dual ℤ_[p] (𝒜.SpecialTate hW p) :=
    L.dualQuotEquivDualAnnihilator.symm.trans q.symm.dualMap
  have hg : Function.Injective (i.toLinearMap.comp f) := by
    refine i.injective.comp fun y y' hyy ↦ Subtype.ext ?_
    have h := Subtype.ext_iff.mp hyy
    rw [← sub_eq_zero]
    refine hnd _ fun x ↦ ?_
    have hx := LinearMap.congr_fun h x
    simp only [f, LinearMap.codRestrict_apply, LinearMap.domRestrict_apply] at hx
    rw [map_sub]
    exact sub_eq_zero.mpr hx
  calc Module.finrank ℤ_[p] (e.orthogonal L)
      ≤ Module.finrank ℤ_[p] (Module.Dual ℤ_[p] (𝒜.SpecialTate hW p)) :=
        LinearMap.finrank_le_finrank_of_injective hg
    _ = 𝒜.pRank p := by
        exact (Module.finrank_linearMap_self ℤ_[p] ℤ_[p] _).trans (finrank_specialTate 𝒜 hW p)

end Orthogonal

section Padic

-- Keeps the instance path of `ℂ_[p]`'s field structure used by `Standard/MultiplicativeTate`.
attribute [local instance 2000] Valued.completable

/-- The action of a field automorphism on the finite torsion in draft §4
(`splitlocal.tex`, lines 15–23), with inverse induced by the inverse automorphism. -/
private def torsionLevelAut {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    (A : SAV.AbVar k) (p n : ℕ) (τ : Ω ≃ₐ[k] Ω) :
    TateModuleLevel p (A.Point Ω) n ≃+ TateModuleLevel p (A.Point Ω) n where
  toFun := TateModule.levelMap (A.map τ.toAlgHom) n
  invFun := TateModule.levelMap (A.map τ.symm.toAlgHom) n
  left_inv x := by
    apply Subtype.ext
    rw [TateModule.levelMap_apply, TateModule.levelMap_apply, ← A.map_comp, τ.symm_comp, A.map_id]
  right_inv x := by
    apply Subtype.ext
    rw [TateModule.levelMap_apply, TateModule.levelMap_apply, ← A.map_comp, τ.comp_symm, A.map_id]
  map_add' := map_add _

variable (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [Algebra ℚ_[p] k]
  [FiniteDimensional ℚ_[p] k] [Algebra k ℂ_[p]] [IsScalarTower ℚ_[p] k ℂ_[p]]

/-- **Standard result.** The Tate module of the connected part of `G = 𝒜[p^∞]` has no nonzero
unramified quotient: for an abelian variety `A` over `k/ℚ_p` finite with good model `𝒜` over
`O_k`, a `ℤ_p`-linear form `φ` on `T = T_p A(ℂ_p)` such that `φ(τ x) = φ(x)` for every `x` in the
connected part `L` and every `τ` in the inertia group of `𝒪_{ℂ_p}` in `Aut(ℂ_p/k)` vanishes on `L`.
* The torsion of `A(ℂ_p)` lies in `A(k̄)`, and the restriction of that inertia group to `k̄` is the
  inertia group `I_k` of `k̄/k`: each `σ ∈ I_k` is isometric (J. Neukirch, *Algebraic Number
  Theory*, Ch. II, Theorem 4.8), so it extends to `ℂ_p`. So `φ` restricts to an
  `I_k`-equivariant map `T_p(G^0) → ℤ_p = T_p(ℚ_p/ℤ_p)`. Here `L = T_p(G^0)`, as a point of
  `G(O_{k̄})` reduces to `0` exactly when it lies in `G^0`: the étale quotient `G^et` has
  `G^et(O_{k̄}) = G^et(κ̄)`.
* Let `R` be the completion of the ring of integers of the maximal unramified extension of `k`,
  a complete discrete valuation ring whose fraction field `K` has characteristic `0` and absolute
  Galois group `I_k`. By Tate's theorem, `Hom_R(G^0_R, ℚ_p/ℤ_p) → Hom_{Gal(K̄/K)}(T(G^0), ℤ_p)` is
  bijective (J. Tate, *p-divisible groups*, Proc. Conf. Local Fields, Driebergen 1966, Springer
  1967, §4, Theorem 4 and Corollary 1).
* A homomorphism from the connected `p`-divisible group `G^0_R` to the étale group `ℚ_p/ℤ_p` is
  `0`, since `G ↦ G^et` is the maximal étale quotient (Tate, §1.4 and §2.2).

Searched in Mathlib, TauCeti and openai/math: openai/math has `p`-divisible groups over fields only
(`OAI/AlgebraicGeometry/GroupSchemes/`), and none of them has Tate's theorem.

The proof below works at finite level. Modulo the image of `N = L ∩ ker φ`, inertia fixes
the coset of each projected `x ∈ L`. Its augmented integral coordinates reduce to zero, so
the inertia norm bound puts them in a ball of radius `r < 1` independent of the level.
The integral addition formula then gives a single power of `p` killing all these cosets.
Thus the same power kills `φ x` modulo every `p^n`, giving `φ x = 0`. -/
theorem eq_zero_of_mem_connectedTate_of_inertia (A : SAV.AbVar k) {O : ValuationSubring k}
    (𝒜 : A.GoodModel O) (hO : (PadicComplexInt p).comap (algebraMap k ℂ_[p]) = O)
    (φ : TateModule p (A.Point ℂ_[p]) →ₗ[ℤ_[p]] ℤ_[p])
    (hφ : ∀ τ ∈ (PadicComplexInt p).inertiaSubgroup k, ∀ x ∈ 𝒜.connectedTate hO p,
      φ (TateModule.mapLinearMap (A.map ((τ : ℂ_[p] ≃ₐ[k] ℂ_[p]) : ℂ_[p] →ₐ[k] ℂ_[p])) x) =
        φ x)
    {x : TateModule p (A.Point ℂ_[p])} (hx : x ∈ 𝒜.connectedTate hO p) : φ x = 0 := by
  let N := (𝒜.connectedTate hO p).toAddSubgroup ⊓ φ.toAddMonoidHom.ker
  let J := ↥((PadicComplexInt p).inertiaSubgroup k)
  let σ (τ : J) : ℂ_[p] ≃ₐ[k] ℂ_[p] := τ.val
  let act (τ : J) := TateModule.mapLinearMap (p := p) (A.map (σ τ).toAlgHom)
  have hdiff (τ : J) (z) (hz : z ∈ 𝒜.connectedTate hO p) : act τ z - z ∈ N := by
    have hW := (mem_inertiaSubgroup_map_iff (V := PadicComplexInt p) (τ := σ τ)).mp
      ⟨τ.val, τ.prop, rfl⟩
    exact ⟨(𝒜.connectedTate hO p).sub_mem (𝒜.map_mem_connectedTate hO p (σ τ) hW.1 hz) hz,
      (AddMonoidHom.sub_mem_ker_iff φ.toAddMonoidHom).mpr (hφ τ.val τ.prop z hz)⟩
  have hN (τ : J) (z) (hz : z ∈ N) : act τ z ∈ N := by
    simpa only [sub_add_cancel] using N.add_mem (hdiff τ z hz.1) hz
  obtain ⟨r, hr, hr', hgap⟩ := exists_norm_bound_of_inertia p k
  apply eq_zero_of_bounded_torsion_coordinates N φ (fun _ hz ↦ hz.2) x hr hr'
  intro n
  let ρ (τ : J) := torsionLevelAut A p n (σ τ)
  have : Finite (TateModuleLevel p (A.Point ℂ_[p]) n) :=
    (AV.finite_and_surjective_torsionReduction 𝒜 hO p n).1
  obtain ⟨B, halg, heq, hone, hmul, hsep, hcop, hred⟩ :=
    exists_integral_torsion_coordinates 𝒜 hO p n
  refine exists_bounded_coset_coordinates σ ρ (N.map (TateModule.proj n)) B ?_ halg
    (fun f hf τ ↦ heq f hf (σ τ)) hone hmul hsep hcop (TateModule.proj n x) ?_ ?_ r ?_
  · rintro τ _ ⟨z, hz, rfl⟩
    exact ⟨act τ⁻¹ z, hN τ⁻¹ z hz, rfl⟩
  · intro f hf
    apply (valuation_padicComplexInt_lt_one_iff p _).mp
    apply hred f hf
    have h := congrArg (TateModule.proj n) (show 𝒜.tateReduction hO p x = 0 from hx)
    rw [map_zero] at h
    exact congrArg Subtype.val h
  · intro τ
    exact ⟨act τ x - x, hdiff τ x hx, map_sub (TateModule.proj n) _ _⟩
  · intro z hz hlt hfix
    have : Algebra.IsAlgebraic ℚ_[p] k := Algebra.IsAlgebraic.of_finite _ _
    exact hgap z (hz.restrictScalars ℚ_[p]) hlt (fun τ hτ ↦ hfix ⟨τ, hτ⟩)

end Padic

end SectionConjecture.Standard
