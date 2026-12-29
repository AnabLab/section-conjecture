import SectionConjecture.PartI.GeometricCover
import SectionConjecture.PartI.OuterGalS
import SectionConjecture.Standard.GaloisLocalization

/-!
# The local group `Π_v` as the fundamental group of a base change

Draft §5 (splitglobal.tex l.115–116). Let `X` be the curve with function field `F/K`, let `k` be a
field over `K` with an embedding `ι : K̄ → k̄` over `K`, and let `L` be an intermediate field of
`k̄/k`. Extending the constants of `X` to `L` gives a curve `X_L`, and restriction of automorphisms
gives `π₁(X_L) → π₁(X)`, an isomorphism on geometric fundamental groups: covers of `X_{K̄}` and of
`X_{k̄}` correspond (`finite_unramified_cover_le_geometric_compositum`,
`mem_inertiaKernel_of_geometric_restriction`, `geometric_restriction_surjective`). Composing with
the conjugation action on `Δ = GeomProP K F p` gives a continuous map `π₁(X_L) → Π_v` to the
pullback `Π_v` of the outer action along the decomposition map `G_k → G_K`.

* `exists_pi1_baseChange`: the base change and the comparison `π₁(X_L) → π₁(X)`.
* `exists_geometric_cover_compat`: `exists_geometric_cover`, also recording the image of the
  cover's fundamental group and its compatibility with the identification of the constants.
* `mem_proPKernel_iff_of_range_eq_comap`: the pro-`p` kernels of a subgroup containing the
  pro-`p` kernel correspond.
* `exists_pi1_baseChange_outerPullback`: the map `π₁(X_L) → Π_v`, with its action on `k̄`, its
  surjectivity over the automorphisms it can reach, and its kernel on `Δ_{X_L}`.
* `isClosed_map_proj_of_isOpen`: the image in `G_k` of an open subgroup of `Π_v` is closed.
-/

noncomputable section

namespace SectionConjecture

open TauCeti IntermediateField

section General

variable {p : ℕ}
  {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D] [T2Space D]
  [TotallyDisconnectedSpace D]
  {D' : Type} [Group D'] [TopologicalSpace D'] [CompactSpace D']

/-- If an injective continuous homomorphism of compact groups has as image a subgroup containing
the pro-`p` kernel of the target, it identifies the pro-`p` kernels. -/
theorem mem_proPKernel_iff_of_range_eq_comap (f : D' →ₜ* D) (hf : Function.Injective f)
    (U : Subgroup (maximalProPQuotient p D))
    (hr : f.toMonoidHom.range = U.comap (maximalProPQuotient.mk p D)) (x : D') :
    f x ∈ proPKernel p D ↔ x ∈ proPKernel p D' := by
  let R := f.toMonoidHom.range
  let r := f.toMonoidHom.rangeRestrict
  let e : D' ≃* R := MulEquiv.ofBijective r
    ⟨fun _ _ h ↦ hf (congrArg Subtype.val h), MonoidHom.rangeRestrict_surjective _⟩
  have hec : Continuous e.toEquiv := f.continuous_toFun.subtype_mk _
  have hei : Continuous e.symm := hec.continuous_symm_of_equiv_compact_to_t2
  let N := proPKernel p D
  have hNR : N ≤ R := by
    change N ≤ f.toMonoidHom.range
    rw [hr]
    intro x hx
    change maximalProPQuotient.mk p D x ∈ U
    rw [show maximalProPQuotient.mk p D x = 1 from (QuotientGroup.eq_one_iff x).mpr hx]
    exact U.one_mem
  let j : N →* R := N.subtype.codRestrict R fun x ↦ hNR x.property
  let g : N →* D' := e.symm.toMonoidHom.comp j
  have hgc : Continuous g := hei.comp (continuous_subtype_val.subtype_mk _)
  refine ⟨fun hx ↦ ?_, fun hx ↦ proPKernel_le_comap f.toMonoidHom f.continuous_toFun hx⟩
  let y : N := ⟨f x, hx⟩
  have hy : y ∈ proPKernel p N := by
    change y ∈ proPKernel p (proPKernel p D)
    rw [proPKernel_proPKernel_eq_top]
    exact Subgroup.mem_top y
  have hgy : g y = x := e.symm_apply_apply x
  exact hgy ▸ proPKernel_le_comap g hgc hy

end General

variable {K F : Type} [Field K] [Field F] [Algebra K F]

/-- **Extension of the constants of a curve to any field of characteristic zero**, and the
comparison of fundamental groups (draft §5, splitglobal.tex l.115–116). Let `L` be a field over
`K` with algebraic closure `A`, and let `t : K̄ → A` extend `K → L`. The base change `X_L` is a
curve over `L`, its algebraic constants are identified with `A` by `w`, and restriction of
automorphisms gives `φ : π₁(X_L) → π₁(X)`, compatible with `t` and `w` on the constants. On
geometric fundamental groups `φ` is bijective: finite étale covers of `X_{K̄}` and of `X_{Ā}`
correspond (SGA 1, Exp. X, Cor. 1.8; proved here as `mem_inertiaKernel_of_geometric_restriction`
and `geometric_restriction_surjective`). -/
theorem exists_pi1_baseChange [CharZero K] (hF : IsCurveFunctionField K F)
    {L A : Type} [Field L] [CharZero L] [Field A] [Algebra L A] [IsAlgClosure L A]
    (i : K →+* L) (t : Kbar K F →+* A)
    (hi : (algebraMap L A).comp i = t.comp (algebraMap K (Kbar K F))) :
    ∃ (F' : Type) (_ : Field F') (_ : Algebra L F'), IsCurveFunctionField L F' ∧
      ∃ (w : A ≃ₐ[L] Kbar L F') (φ : Pi1 L F' →ₜ* Pi1 K F),
        (∀ x c, t (pi1Res K F (φ x) c) = w.symm (pi1Res L F' x (w (t c)))) ∧
        (∀ x ∈ (pi1Res L F').ker, φ x = 1 → x = 1) ∧
        ∀ y ∈ (pi1Res K F).ker, ∃ x ∈ (pi1Res L F').ker, φ x = y := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  let H : OpenSubgroup (Pi1 K F) := ⊤
  have hH : H.toSubgroup.map (pi1Res K F) = ⊤ := by
    rw [OpenSubgroup.toSubgroup_top, Subgroup.map_top]
    exact MonoidHom.range_eq_top.mpr (surjective_pi1Res hF)
  let E := IntermediateField.fixedField
    (H.toSubgroup.comap (QuotientGroup.mk' (inertiaKernel K F)))
  have : FiniteDimensional F E := finiteDimensional_fixedField_open_preimage H
  have hE := curve_of_finite_extension hF E (algebraic_mem_range_pointed_fixedField H hH)
  obtain ⟨F', _, _, hF', -, e, w, hw, hbase⟩ :=
    exists_curve_constant_extension_genus_eq E hE i t hi
  have : CharZero F' := charZero_of_injective_algebraMap (algebraMap L F').injective
  have hi' : (algebraMap L (Ω F')).comp i = e.comp (algebraMap K (Ω F)) := by
    refine RingHom.ext fun x ↦ ?_
    have ht' : t (algebraMap K (Kbar K F) x) = algebraMap L A (i x) :=
      DFunLike.congr_fun hi.symm x
    have h := hw (algebraMap K (Kbar K F) x)
    rw [ht', w.commutes] at h
    exact h.symm
  have hsub : E.toSubfield.map e ≤ (algebraMap F' (Ω F')).fieldRange := by
    rw [hbase]
    exact le_sup_right
  have he : (algebraMap F (Ω F)).fieldRange.map e ≤ E.toSubfield.map e := by
    intro y hy
    obtain ⟨x, ⟨a, rfl⟩, rfl⟩ := Subfield.mem_map.mp hy
    exact Subfield.mem_map.mpr ⟨_, E.algebraMap_mem a, rfl⟩
  obtain ⟨j, hc, hj⟩ := exists_continuous_restriction e (le_trans he hsub)
  have hconst (x : Kbar K F) : e x ∈ Kbar L F' := by
    rw [hw]
    exact (w (t x)).property
  obtain ⟨htr, hz⟩ := PartI.trdeg_one_of_pointed_baseChange hF hF' E e hbase
  have hgeom := geometric_restriction_surjective H e j hj hbase hconst htr hz
  have hin := inertiaKernel_le_comap_restriction hF i e hi' j hc hj
  let φ : Pi1 L F' →ₜ* Pi1 K F :=
    { toMonoidHom := QuotientGroup.lift (inertiaKernel L F')
        ((QuotientGroup.mk' (inertiaKernel K F)).comp j)
        fun σ hσ ↦ (QuotientGroup.eq_one_iff (j σ)).mpr (hin hσ)
      continuous_toFun := (QuotientGroup.isQuotientMap_mk (inertiaKernel L F')).continuous_iff.mpr
        (QuotientGroup.continuous_mk.comp hc) }
  have hφ (σ : Gal(Ω F' / F')) : φ (σ : Pi1 L F') = (j σ : Pi1 K F) := rfl
  refine ⟨F', inferInstance, inferInstance, hF', w, φ, fun x c ↦ ?_, fun x hx h1 ↦ ?_,
    fun y hy ↦ ?_⟩
  · obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective x
    apply w.injective
    rw [w.apply_symm_apply]
    apply Subtype.ext
    rw [← hw]
    change e (res K F (j σ) c : Ω F) = (res L F' σ (w (t c)) : Ω F')
    rw [res_apply_coe, res_apply_coe, hj, hw]
  · obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective x
    have hres : res L F' σ = 1 := hx
    have hjσ : j σ ∈ inertiaKernel K F := (QuotientGroup.eq_one_iff (j σ)).mp h1
    exact (QuotientGroup.eq_one_iff σ).mpr (mem_inertiaKernel_of_geometric_restriction hF H hH
      hF' i e hi' hbase σ hres (j σ) hjσ (hj σ))
  · obtain ⟨τ, rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨σ, hσ, hστ⟩ := hgeom τ hy (Subgroup.mem_top _)
    exact ⟨σ, hσ, by rw [hφ, hστ]⟩

/-- **The cover of an open subgroup surjecting onto `G_K`** (draft §5, splitglobal.tex
l.96–98), as in `exists_geometric_cover`: an open subgroup `H` of `π₁(X)` surjecting onto `G_K` is
the image of `π₁(C)` for a curve `C`, with geometric group `Δ_X ∩ H`, compatibly with an
identification `w` of the algebraic constants. -/
theorem exists_geometric_cover_compat [CharZero K] (hF : IsCurveFunctionField K F)
    (H : OpenSubgroup (Pi1 K F)) (hH : H.toSubgroup.map (pi1Res K F) = ⊤) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra K L), IsCurveFunctionField K L ∧
      ∃ (w : Kbar K F ≃ₐ[K] Kbar K L) (ι : Pi1 K L →ₜ* Pi1 K F), Function.Injective ι ∧
        (pi1Res K L).ker.map ι.toMonoidHom = (pi1Res K F).ker ⊓ H.toSubgroup ∧
        ι.toMonoidHom.range = H.toSubgroup ∧
        ∀ x c, w (pi1Res K F (ι x) c) = pi1Res K L x (w c) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  let E := IntermediateField.fixedField
    (H.toSubgroup.comap (QuotientGroup.mk' (inertiaKernel K F)))
  have : FiniteDimensional F E := finiteDimensional_fixedField_open_preimage H
  have hE := curve_of_finite_extension hF E (algebraic_mem_range_pointed_fixedField H hH)
  let t := RingHom.id (Kbar K F)
  obtain ⟨L, _, _, hL, -, e, w, hw, hbase⟩ :=
    exists_curve_constant_extension_genus_eq E hE (RingHom.id K) t (RingHom.ext fun _ ↦ rfl)
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  have hi' : (algebraMap K (Ω L)).comp (RingHom.id K) = e.comp (algebraMap K (Ω F)) := by
    refine RingHom.ext fun x ↦ ?_
    have h := hw (algebraMap K (Kbar K F) x)
    rw [show t (algebraMap K (Kbar K F) x) = algebraMap K (Kbar K F) x from rfl,
      w.commutes] at h
    exact h.symm
  have hsub : E.toSubfield.map e ≤ (algebraMap L (Ω L)).fieldRange := by
    rw [hbase]; exact le_sup_right
  have he : (algebraMap F (Ω F)).fieldRange.map e ≤ E.toSubfield.map e := by
    intro y hy
    obtain ⟨x, ⟨a, rfl⟩, rfl⟩ := Subfield.mem_map.mp hy
    exact Subfield.mem_map.mpr ⟨_, E.algebraMap_mem a, rfl⟩
  obtain ⟨j, hc, hj⟩ := exists_continuous_restriction e (le_trans he hsub)
  obtain ⟨δ, hδi, -, hδr, hδ⟩ := transfer_constants hL ⊤ t (MonoidHom.id (GK K F))
    Function.injective_id (MonoidHom.range_eq_top.mpr Function.surjective_id)
    (fun _ _ ↦ rfl) e w hw j hc hj
  have hker : (inertiaKernel K F).comap j = inertiaKernel K L := by
    refine le_antisymm ?_
      (inertiaKernel_le_comap_restriction hF (RingHom.id K) e hi' j hc hj)
    intro σ hσ
    have hres : res K L σ = 1 := hδi (by
      rw [← hδ, map_one]
      exact inertiaKernel_le_ker_res hσ)
    exact mem_inertiaKernel_of_geometric_restriction hF H hH hL (RingHom.id K) e hi' hbase
      σ hres (j σ) hσ (hj σ)
  have hconst (x : Kbar K F) : e x ∈ Kbar K L := by
    rw [hw]; exact (w (t x)).property
  obtain ⟨htr, hz⟩ := PartI.trdeg_one_of_pointed_baseChange hF hL E e hbase
  obtain ⟨ι, hι, hmap, -, hrange, hcomp⟩ := exists_pi1_restriction H δ j hc hδ
    (surjective_res_of_curve hL) (image_geometric_restriction H e j hj hsub) hker
    (geometric_restriction_surjective H e j hj hbase hconst htr hz)
  refine ⟨L, inferInstance, inferInstance, hL, w, ι, hι, hmap, ?_, fun x c ↦ ?_⟩
  · rw [hrange, hδr, Subgroup.comap_top, inf_top_eq]
  · obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective x
    rw [← hcomp]
    apply Subtype.ext
    change (w (t (res K F (j σ) c)) : Ω L) = (res K L σ (w (t c)) : Ω L)
    rw [res_apply_coe, ← hw, ← hw, res_apply_coe, hj]

section OuterPullback

open OAI.NumberTheory.Transcendence (continuous_krull_iff)

variable [NumberField K] [CharZero F] (p : ℕ) [Fact p.Prime]
  {G : Type} [Group G] {ρ : G →* ContinuousOut (GeomProP K F p)} (π : GK K F →* G)
  (k : Type) [Field k] [Algebra K k] (ι : Kbar K F →ₐ[K] AlgebraicClosure k)

/-- **`π₁` of a base change maps to the local group `Π_v`** (draft §5, splitglobal.tex
l.115–116). Let `L` be an intermediate field of `k̄/k`, and let `X_L` be the base change of `X` to
`L` (`exists_pi1_baseChange`), with algebraic constants identified with `k̄` by `w`. Conjugation
on `Δ` and the action on the constants give a continuous `Φ : π₁(X_L) → Π_v` such that:
* `Φ x` acts on `k̄` as `w⁻¹ ∘ x ∘ w`;
* every element of `Π_v` with the same image in `G_k` as `Φ x` is `Φ (δ x)` for some `δ` in the
  geometric fundamental group `Δ_{X_L}`;
* on `Δ_{X_L}`, the kernel of `Φ` is the kernel of `Δ_{X_L} → Δ_{X_L}(p)`, since `Δ` has trivial
  centre (`center_geomProP_eq_bot`). -/
theorem exists_pi1_baseChange_outerPullback (hF : IsCurveFunctionField K F)
    (hg : 2 ≤ genus K F) (hπ : ρ.comp (π.comp (pi1Res K F)) = outerPi1 K F p)
    (L : IntermediateField k (AlgebraicClosure k)) :
    ∃ (E : Type) (_ : Field E) (_ : Algebra L E), IsCurveFunctionField L E ∧
      ∃ (w : AlgebraicClosure k ≃ₐ[L] Kbar L E)
        (Φ : Pi1 L E →ₜ* OuterPullback (ρ.comp (π.comp (Standard.decompHom ι).toMonoidHom))),
        (∀ x b, (OuterPullback.proj _ (Φ x) : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) b =
          w.symm (pi1Res L E x (w b))) ∧
        (∀ x u, OuterPullback.proj _ u = OuterPullback.proj _ (Φ x) →
          ∃ δ ∈ (pi1Res L E).ker, Φ (δ * x) = u) ∧
        (∀ u, (∀ a : L, (OuterPullback.proj _ u : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k)
          (a : AlgebraicClosure k) = a) → ∃ x, Φ x = u) ∧
        ∀ δ : (pi1Res L E).ker, Φ δ = 1 ↔ geomProPMk L E p δ = 1 := by
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap K k).injective
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  have : IsAlgClosure L (AlgebraicClosure k) := ⟨inferInstance, inferInstance⟩
  let i : K →+* L := (algebraMap k L).comp (algebraMap K k)
  have hi : (algebraMap L (AlgebraicClosure k)).comp i =
      ι.toRingHom.comp (algebraMap K (Kbar K F)) := by
    ext a
    change algebraMap L _ (algebraMap k L (algebraMap K k a)) = ι (algebraMap K _ a)
    rw [ι.commutes, ← IsScalarTower.algebraMap_apply k L, ← IsScalarTower.algebraMap_apply K k]
  obtain ⟨E, _, _, hE, w, φ, hφc, hφi, hφs⟩ := exists_pi1_baseChange hF i ι.toRingHom hi
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap L E).injective
  let s : Pi1 L E →* Field.absoluteGaloisGroup k :=
    (AlgEquiv.restrictScalarsHom k).comp (w.symm.autCongr.toMonoidHom.comp (pi1Res L E))
  have hs_apply (x : Pi1 L E) (b : AlgebraicClosure k) :
      DFunLike.coe (F := AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) (s x) b =
        w.symm (pi1Res L E x (w b)) :=
    rfl
  have hs : Continuous s := by
    refine continuous_krull_iff.mpr fun b _ x ↦ ?_
    have hb : IsAlgebraic L (w b : Ω E) :=
      (isAlgebraic_algebraMap_iff (algebraMap (Kbar L E) (Ω E)).injective).mpr
        (Algebra.IsAlgebraic.isAlgebraic (w b))
    filter_upwards [(continuous_krull_iff.mp continuous_pi1Res) (w b)
      (Algebra.IsAlgebraic.isAlgebraic (w b)) x] with y hy
    rw [hs_apply, hs_apply, hy]
  have hdec (x : Pi1 L E) : Standard.decompHom ι (s x) = pi1Res K F (φ x) :=
    (Standard.decompHom_eq_iff ι (s x) _).mpr fun c ↦ hφc x c
  have hmem (x : Pi1 L E) : ((conjAut K F p (φ x), s x) :
      ContinuousAut (GeomProP K F p) × Field.absoluteGaloisGroup k) ∈
        outerPullback (ρ.comp (π.comp (Standard.decompHom ι).toMonoidHom)) := by
    rw [mem_outerPullback]
    change outerPi1 K F p (φ x) = ρ (π (Standard.decompHom ι (s x)))
    rw [hdec, ← hπ]
    rfl
  let Φ : Pi1 L E →ₜ* OuterPullback (ρ.comp (π.comp (Standard.decompHom ι).toMonoidHom)) :=
    { toMonoidHom := MonoidHom.codRestrict (((conjAut K F p).comp φ.toMonoidHom).prod s) _ hmem
      continuous_toFun :=
        (((continuous_conjAut K F p).comp φ.continuous_toFun).prodMk hs).subtype_mk _ }
  have hs1 (δ : Pi1 L E) (hδ : δ ∈ (pi1Res L E).ker) : s δ = 1 := by
    change AlgEquiv.restrictScalarsHom k (w.symm.autCongr.toMonoidHom (pi1Res L E δ)) = 1
    rw [MonoidHom.mem_ker.mp hδ, map_one, map_one]
  have hφker (δ : (pi1Res L E).ker) : φ δ ∈ (pi1Res K F).ker := by
    rw [MonoidHom.mem_ker, ← hdec, hs1 δ δ.2, map_one]
  have hΦδ (δ : (pi1Res L E).ker) : Φ δ = OuterPullback.incl _
      (geomProPMk K F p ⟨φ δ, hφker δ⟩) := by
    refine OuterPullback.ext _ ?_ ?_
    · exact conjAut_of_mem K F p ⟨φ δ, hφker δ⟩
    · exact hs1 δ δ.2
  have h2 (x u) (hu : OuterPullback.proj _ u = OuterPullback.proj _ (Φ x)) :
      ∃ δ ∈ (pi1Res L E).ker, Φ (δ * x) = u := by
    have hk : u * (Φ x)⁻¹ ∈ (OuterPullback.proj _).ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hu, mul_inv_cancel]
    rw [OuterPullback.ker_proj] at hk
    obtain ⟨d, hd⟩ := hk
    obtain ⟨y, rfl⟩ := geomProPMk_surjective K F p d
    obtain ⟨δ, hδ, hδy⟩ := hφs y y.2
    refine ⟨δ, hδ, ?_⟩
    have h1 : Φ δ = OuterPullback.incl _ (geomProPMk K F p y) := by
      rw [hΦδ ⟨δ, hδ⟩]
      congr 2
      exact Subtype.ext hδy
    rw [map_mul, h1, hd, inv_mul_cancel_right]
  refine ⟨E, inferInstance, inferInstance, hE, w, Φ, fun x b ↦ rfl, h2, fun u hu ↦ ?_,
    fun δ ↦ ?_⟩
  · let σL : AlgebraicClosure k ≃ₐ[L] AlgebraicClosure k := fixingSubgroupEquiv L
      ⟨OuterPullback.proj _ u, (mem_fixingSubgroup_iff _ _).mpr fun a ha ↦ hu ⟨a, ha⟩⟩
    obtain ⟨x, hx⟩ := surjective_pi1Res hE (w.autCongr σL)
    have hux : OuterPullback.proj _ u = OuterPullback.proj _ (Φ x) := AlgEquiv.ext fun b ↦ by
      change _ = w.symm (pi1Res L E x (w b))
      rw [hx, AlgEquiv.autCongr_apply]
      simp only [AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply]
      rfl
    obtain ⟨δ, -, hδ⟩ := h2 x u hux
    exact ⟨δ * x, hδ⟩
  · have := compactSpace_ker_pi1Res K F
    have := totallyDisconnectedSpace_ker_pi1Res K F
    have := t2Space_pi1 K F
    have := compactSpace_ker_pi1Res L E
    let f : (pi1Res L E).ker →ₜ* (pi1Res K F).ker :=
      { toMonoidHom := (φ.toMonoidHom.comp (pi1Res L E).ker.subtype).codRestrict _ hφker
        continuous_toFun := (φ.continuous_toFun.comp continuous_subtype_val).subtype_mk _ }
    have hfi : Function.Injective f := (injective_iff_map_eq_one f).mpr fun δ h ↦
      Subtype.ext (hφi δ δ.2 (congrArg Subtype.val h))
    have hfr : f.toMonoidHom.range =
        (⊤ : Subgroup (maximalProPQuotient p (pi1Res K F).ker)).comap
          (maximalProPQuotient.mk p (pi1Res K F).ker) := by
      rw [Subgroup.comap_top, MonoidHom.range_eq_top]
      intro y
      obtain ⟨δ, hδ, hδy⟩ := hφs y y.2
      exact ⟨⟨δ, hδ⟩, Subtype.ext hδy⟩
    rw [hΦδ, (OuterPullback.incl_injective _ (center_geomProP_eq_bot hF hg p)).eq_iff' (map_one _)]
    exact ((QuotientGroup.eq_one_iff (N := proPKernel p (pi1Res K F).ker) _).trans
      (mem_proPKernel_iff_of_range_eq_comap f hfi ⊤ hfr δ)).trans
        (QuotientGroup.eq_one_iff (N := proPKernel p (pi1Res L E).ker) _).symm

/-- **The image of an open subgroup of `Π_v` in `G_k` is closed** (draft §5, splitglobal.tex
l.115–116). It is the image of the closed subgroup of `π₁(X_k)` over it
(`exists_pi1_baseChange_outerPullback` for `L = k`), a compact group. So it is the absolute Galois
group of its fixed field. -/
theorem isClosed_map_proj_of_isOpen (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F)
    (hπ : ρ.comp (π.comp (pi1Res K F)) = outerPi1 K F p)
    (U : Subgroup (OuterPullback (ρ.comp (π.comp (Standard.decompHom ι).toMonoidHom))))
    (hU : IsOpen (U : Set (OuterPullback (ρ.comp (π.comp (Standard.decompHom ι).toMonoidHom))))) :
    IsClosed ((U.map (OuterPullback.proj _) : Subgroup (Field.absoluteGaloisGroup k)) :
      Set (Field.absoluteGaloisGroup k)) := by
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap K k).injective
  have : T2Space (Field.absoluteGaloisGroup k) := krullTopology_t2
  obtain ⟨E₀, _, _, hE₀, -, Φ₀, -, -, hΦ₀r, -⟩ :=
    exists_pi1_baseChange_outerPullback p π k ι hF hg hπ ⊥
  have : CharZero E₀ := charZero_of_injective_algebraMap
    (algebraMap (⊥ : IntermediateField k (AlgebraicClosure k)) E₀).injective
  have := compactSpace_pi1 (⊥ : IntermediateField k (AlgebraicClosure k)) E₀
  have hSΦ : ((U.map (OuterPullback.proj _) : Subgroup (Field.absoluteGaloisGroup k)) :
      Set (Field.absoluteGaloisGroup k)) =
      (fun x ↦ OuterPullback.proj _ (Φ₀ x)) '' (Φ₀ ⁻¹' U) := by
    ext σ
    constructor
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨x, hx⟩ := hΦ₀r u fun a ↦ by
        obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp a.2
        rw [← hc]
        exact AlgEquiv.commutes _ c
      exact ⟨x, by rw [Set.mem_preimage, hx]; exact hu, congrArg (OuterPullback.proj _) hx⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨Φ₀ x, hx, rfl⟩
  rw [hSΦ]
  exact (((Subgroup.isClosed_of_isOpen U hU).preimage Φ₀.continuous_toFun).isCompact.image
    ((OuterPullback.continuous_proj _).comp Φ₀.continuous_toFun)).isClosed

end OuterPullback

end SectionConjecture
