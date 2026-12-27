import SectionConjecture.PartI.ArithmeticGroups
import SectionConjecture.PartI.LocalCoverBaseChange
import SectionConjecture.Standard.GaloisLocalization

/-!
# Open subgroups of the local group are fundamental groups of covers

Draft §5 (splitglobal.tex l.115–116, l.142–144 and l.340). Let `k` be a field over `K` with an
embedding `ι : K̄ → k̄` over `K`, and let `Π_v` be the pullback of the outer action of `G_K` on `Δ`
along the decomposition map `G_k → G_K` of `ι` (for `k = K_v` this is the group `Π_v` of
l.115–116). For a curve of genus at least two, `Π_v` is the geometrically pro-`p` fundamental
group of the base change `X_k`. So an open subgroup `U` of `Π_v` is the geometrically pro-`p`
fundamental group of the cover `C → X_k` that it defines, a curve over its field of constants `L`,
the fixed field of the image of `U` in `G_k`.

* `exists_curve_pi1_surjective_open`: the cover, given by its function field `E` over
  `L`, with a surjection `π₁(C) → U` compatible with the maps to the Galois groups, whose kernel
  on the geometric fundamental group `Δ_C` is the kernel of `Δ_C → Δ_C(p)`.
-/

namespace SectionConjecture

open TauCeti

variable {K F : Type} [Field K] [NumberField K] [Field F] [Algebra K F] [CharZero F]
  (p : ℕ) [Fact p.Prime]
  {G : Type} [Group G] {ρ : G →* ContinuousOut (GeomProP K F p)} (π : GK K F →* G)
  (k : Type) [Field k] [Algebra K k] (ι : Kbar K F →ₐ[K] AlgebraicClosure k)

/-- **An open subgroup of `Π_v` is the fundamental group of a cover** (draft §5, splitglobal.tex
l.115–116, "Put `Π_v` for the pullback of `Π` to `G_{K_v}`", l.142–144, "The geometric subgroup
fixing the distinguished origin is the pro-`p` group of `C_n`, by the same cofinality of normal
covers", and l.340, "The middle piece is `H¹(L_{j,w}, V_p J_n)`"). Let the curve `X` with function
field `F/K` have genus `g ≥ 2`, let `k` be a field over `K` with an embedding `ι : K̄ → k̄` over
`K`, and let `U` be an open subgroup of the local group `Π_v`, the pullback of the outer action
`ρ ∘ π` of `G_K` on `Δ = GeomProP K F p` along the decomposition map `G_k → G_K` of `ι`. Then
there are an intermediate field `L` of `k̄/k`, the function field `E` of a curve `C` over `L`, an
isomorphism `τ : L̄ ≅ k̄` over `L` from the algebraic closure `L̄ = Kbar L E` of `L` in `Ω_E`, and
a continuous surjection `Ψ : π₁(C) → U` such that
* `proj (Ψ γ) = τ ∘ γ|_{L̄} ∘ τ⁻¹` in `G_k` for `γ ∈ π₁(C)`;
* on the geometric fundamental group `Δ_C = ker (π₁(C) → G_L)`, the kernel of `Ψ` is the kernel
  of the map `Δ_C → Δ_C(p) = GeomProP L E p` to the maximal pro-`p` quotient.
So `L` is the fixed field of the image of `U` in `G_k`, and `Ψ` identifies the geometrically
pro-`p` fundamental group of `C` with `U` and `GeomProP L E p` with `Δ_U = Δ ∩ U`.

The centre of `Δ` is trivial (`center_geomProP_eq_bot`), so the extension `Π_v` of `G_k` by `Δ`
is the pullback of `Aut Δ → Out Δ` along its outer action. The outer action of `G_k` on
`π₁(X_{k̄})(p)`, transported along `ι_* : π₁(X_{k̄}) ≅ π₁(X_{K̄})`, is `ρ ∘ π` composed with the
decomposition map. Hence `Π_v` is the quotient of `π₁(X_k)` by the kernel of
`π₁(X_{k̄}) → Δ`. The open subgroup `U` pulls back to an open subgroup of `π₁(X_k)`, the
fundamental group of a connected finite étale cover `C → X_k`, geometrically connected over its
field of constants `L`. Its geometric fundamental group is the preimage of `Δ_U` in `π₁(X_{k̄})`,
whose maximal pro-`p` quotient is `Δ_U`, as over `K̄` in
`Standard.nonempty_maximalProPQuotient_equiv_of_range_eq_comap`. A. Grothendieck, *Revêtements
étales et groupe fondamental* (SGA 1), LNM 224, 1971, Exp. V, Prop. 8.2 (`π₁` of a normal curve
through its function field) and Exp. V, §5 (the Galois correspondence for finite étale covers),
Exp. IX, Thm. 6.1 (the homotopy exact sequence `1 → π₁(X_{k̄}) → π₁(X_k) → G_k → 1`), and Exp. X,
Cor. 1.8 (invariance of `π₁` of a proper curve under extension of algebraically closed base
fields).

Searched Mathlib, TauCeti, openai/math, pi1 and the other pinned dependencies for étale
fundamental groups of base changes of curves to fields that are not algebraic over `K`: none has
them. The project's comparisons of fundamental groups under extension of the constants
(`MarkedConstantExtension`, `PartI.exists_curve_geomProP_equiv`) need the new constants to be
algebraic over `K`. The proof reduces to them through the base change to the fixed field of
the image of `U` (`PartI/LocalCoverBaseChange.lean`). -/
theorem exists_curve_pi1_surjective_open (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F)
    (hπ : ρ.comp (π.comp (pi1Res K F)) = outerPi1 K F p)
    (U : Subgroup (OuterPullback (ρ.comp (π.comp (Standard.decompHom ι).toMonoidHom))))
    (hU : IsOpen (U : Set (OuterPullback (ρ.comp (π.comp (Standard.decompHom ι).toMonoidHom))))) :
    ∃ (L : IntermediateField k (AlgebraicClosure k)) (E : Type) (_ : Field E) (_ : Algebra L E),
      IsCurveFunctionField L E ∧
      ∃ (τ : Kbar L E ≃ₐ[L] AlgebraicClosure k) (Ψ : Pi1 L E →ₜ* U), Function.Surjective Ψ ∧
        (∀ γ x, τ (pi1Res L E γ x) = (OuterPullback.proj _ (Ψ γ :
          OuterPullback (ρ.comp (π.comp (Standard.decompHom ι).toMonoidHom))) :
            AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) (τ x)) ∧
        ∀ δ : (pi1Res L E).ker, Ψ δ = 1 ↔ geomProPMk L E p δ = 1 := by
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap K k).injective
  let S := U.map (OuterPullback.proj (ρ.comp (π.comp (Standard.decompHom ι).toMonoidHom)))
  have hS : IsClosed (S : Set (Field.absoluteGaloisGroup k)) :=
    isClosed_map_proj_of_isOpen p π k ι hF hg hπ U hU
  -- `L` is the fixed field of `S`.
  let L := IntermediateField.fixedField S
  have hfix (σ : Field.absoluteGaloisGroup k) :
      σ ∈ S ↔ ∀ a : L,
        DFunLike.coe (F := AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) σ (a : AlgebraicClosure k) =
          a := by
    have hfs : (IntermediateField.fixedField S).fixingSubgroup = S :=
      InfiniteGalois.fixingSubgroup_fixedField ⟨S, hS⟩
    refine ⟨fun hσ a ↦ (IntermediateField.mem_fixedField_iff S _).mp a.2 σ hσ, fun h ↦ ?_⟩
    have h' : (σ : Gal(AlgebraicClosure k / k)) ∈ (IntermediateField.fixedField S).fixingSubgroup :=
      (IntermediateField.mem_fixingSubgroup_iff _ σ).mpr fun a ha ↦ h ⟨a, ha⟩
    exact Eq.mp (congrArg (fun T ↦ σ ∈ T) hfs) h'
  obtain ⟨E₁, _, _, hE₁, w, Φ, hΦa, hΦs, hΦr, hΦk⟩ :=
    exists_pi1_baseChange_outerPullback p π k ι hF hg hπ L
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  have : CharZero E₁ := charZero_of_injective_algebraMap (algebraMap L E₁).injective
  -- The cover `C` of `X_L` defined by the preimage `H` of `U`.
  let H : OpenSubgroup (Pi1 L E₁) := ⟨U.comap Φ.toMonoidHom, hU.preimage Φ.continuous_toFun⟩
  have hH : H.toSubgroup.map (pi1Res L E₁) = ⊤ := by
    refine eq_top_iff.mpr fun g _ ↦ ?_
    obtain ⟨x, rfl⟩ := surjective_pi1Res hE₁ g
    obtain ⟨u, hu, hux⟩ := (hfix (OuterPullback.proj _ (Φ x))).mpr fun a ↦ by
      refine (hΦa x a).trans ?_
      rw [← IntermediateField.algebraMap_apply, w.commutes, AlgEquiv.commutes, w.symm.commutes]
    obtain ⟨δ, hδ, hδu⟩ := hΦs x u hux
    refine ⟨δ * x, show Φ (δ * x) ∈ U from hδu ▸ hu, ?_⟩
    rw [map_mul, MonoidHom.mem_ker.mp hδ, one_mul]
  obtain ⟨E, _, _, hE, w', ιE, hιi, hιmap, hιr, hιc⟩ := exists_geometric_cover_compat hE₁ H hH
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap L E).injective
  have hΦU (x : Pi1 L E) : Φ (ιE x) ∈ U := by
    have hx : ιE x ∈ ιE.toMonoidHom.range := ⟨x, rfl⟩
    rw [hιr] at hx
    exact hx
  let Ψ : Pi1 L E →ₜ* U :=
    { toMonoidHom := (Φ.toMonoidHom.comp ιE.toMonoidHom).codRestrict U hΦU
      continuous_toFun := (Φ.continuous_toFun.comp ιE.continuous_toFun).subtype_mk _ }
  refine ⟨L, E, inferInstance, inferInstance, hE, (w.trans w').symm, Ψ, ?_, fun γ x ↦ ?_,
    fun δ ↦ ?_⟩
  · rintro ⟨u, hu⟩
    obtain ⟨x, hx⟩ := hΦr u fun a ↦ (hfix _).mp ⟨u, hu, rfl⟩ a
    have hxH : x ∈ ιE.toMonoidHom.range := by
      rw [hιr]
      change Φ x ∈ U
      rw [hx]
      exact hu
    obtain ⟨y, rfl⟩ := hxH
    exact ⟨y, Subtype.ext hx⟩
  · change (w.trans w').symm (pi1Res L E γ x) =
      DFunLike.coe (F := AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k)
        (OuterPullback.proj _ (Φ (ιE γ))) ((w.trans w').symm x)
    rw [hΦa, AlgEquiv.symm_trans_apply, AlgEquiv.symm_trans_apply, AlgEquiv.apply_symm_apply]
    congr 1
    apply w'.injective
    rw [hιc, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
  · have hδ₁ : ιE δ ∈ (pi1Res L E₁).ker := by
      have h : ιE δ ∈ (pi1Res L E).ker.map ιE.toMonoidHom := ⟨δ, δ.2, rfl⟩
      rw [hιmap] at h
      exact h.1
    have := compactSpace_ker_pi1Res L E₁
    have := totallyDisconnectedSpace_ker_pi1Res L E₁
    have := t2Space_pi1 L E₁
    have := compactSpace_ker_pi1Res L E
    let f : (pi1Res L E).ker →ₜ* (pi1Res L E₁).ker :=
      { toMonoidHom := (ιE.toMonoidHom.comp (pi1Res L E).ker.subtype).codRestrict _ fun δ ↦ by
          have h : ιE δ ∈ (pi1Res L E).ker.map ιE.toMonoidHom := ⟨δ, δ.2, rfl⟩
          rw [hιmap] at h
          exact h.1
        continuous_toFun := (ιE.continuous_toFun.comp continuous_subtype_val).subtype_mk _ }
    have hfi : Function.Injective f := fun a b h ↦ Subtype.ext (hιi (congrArg Subtype.val h))
    let R : Subgroup (pi1Res L E₁).ker := H.toSubgroup.comap (pi1Res L E₁).ker.subtype
    have hN : proPKernel p (pi1Res L E₁).ker ≤ R := fun n hn ↦ by
      change Φ n ∈ U
      rw [(hΦk n).mpr ((QuotientGroup.eq_one_iff n).mpr hn)]
      exact U.one_mem
    have hfr : f.toMonoidHom.range =
        (R.map (maximalProPQuotient.mk p (pi1Res L E₁).ker)).comap
          (maximalProPQuotient.mk p (pi1Res L E₁).ker) := by
      have hker : (maximalProPQuotient.mk p (pi1Res L E₁).ker).ker ≤ R := fun n hn ↦
        hN ((QuotientGroup.eq_one_iff n).mp hn)
      rw [Subgroup.comap_map_eq_self hker]
      ext y
      constructor
      · rintro ⟨x, rfl⟩
        have h : ιE x ∈ (pi1Res L E).ker.map ιE.toMonoidHom := ⟨x, x.2, rfl⟩
        rw [hιmap] at h
        exact h.2
      · intro hy
        have h : (y : Pi1 L E₁) ∈ (pi1Res L E₁).ker ⊓ H.toSubgroup := ⟨y.2, hy⟩
        rw [← hιmap] at h
        obtain ⟨x, hx, hxy⟩ := h
        exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
    have hΨ : Ψ δ = 1 ↔ Φ (f δ) = 1 := Subtype.ext_iff
    exact hΨ.trans ((hΦk (f δ)).trans
      (((QuotientGroup.eq_one_iff (N := proPKernel p (pi1Res L E₁).ker) (f δ)).trans
        (mem_proPKernel_iff_of_range_eq_comap f hfi _ hfr δ)).trans
          (QuotientGroup.eq_one_iff (N := proPKernel p (pi1Res L E).ker) δ).symm))

end SectionConjecture
