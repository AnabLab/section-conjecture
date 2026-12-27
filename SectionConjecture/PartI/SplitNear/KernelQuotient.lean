import SectionConjecture.PartI.LiftsTorsor
import SectionConjecture.Standard.FiniteGroupCharZero
import OAI.AlgebraicGeometry.Picard.PoincareBundle.Kernel.Scheme

/-!
# The quotient of a local cover by the kernel of an isogeny (#2163)

Draft §4, `splitlocal.tex` l.22–26, over the field `k`. Let `[N] = ψ ∘ φ` on the Jacobian `A` of
the curve `X`, with `φ : A → B` a finite flat surjective homomorphism. The push-out of
`C_N = X ×_{A,[N]} A` by `φ` is `P = X ×_{A,ψ} B`, with the map `r = (id, φ) : C_N → P`. For `k` of
characteristic `0` it is the quotient `C_N / H` of `LocalCoverQuotient.lean`, for the group `H` of
the points of `J[N]` over an algebraically closed field `Ω` that `φ` kills. This is the input of
`SplitLocal.exists_genericIso_of_ker` in `SplitNear/EtaleTower.lean`, which imports this file.

* `LocalCover.translationSubgroup_kernelInclusion`: the kernel `K` of `φ` is a subgroup of `A[N]`,
  so it acts on `C_N` by translation (`TranslationSubgroup`);
* `LocalCover.isKernelPair_target`: `r` is a torsor under `K`, that is, `C_N ×_P C_N` is
  `K × C_N` with the projection and the action;
* `LocalCover.range_kernelInclusion`: the `Ω`-points of `K` are the points in `H`;
* `LocalCover.CoverQuotient.exists_iso_of_isPullback`: `P ≅ C_N / H` under `C_N`, by descent along
  `r`. It uses that `K` is étale (`Standard.etale_of_isFinite_of_charZero`);
* `adjunction_homEquiv_symm_eq_one_iff`: the unit under an adjunction, to compare the points that
  `φ` kills over `O` and over `k`.

There is no condition on `N`: `K` is finite étale because `φ` is finite, also when `N = 0`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry
open OAI.AlgebraicGeometry.Picard.PoincareBundle.Kernel.Scheme
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace SectionConjecture

attribute [local instance] kernelGroup

/-- Under the bijection `(X ⟶ F G) ≃ (L X ⟶ G)` of an adjunction with monoidal right adjoint `F`,
which respects the group laws (`adjunction_homEquiv_symm_mul`), the unit of `X ⟶ F G` corresponds
to the unit of `L X ⟶ G`. -/
theorem adjunction_homEquiv_symm_eq_one_iff {C D : Type*} [Category C] [Category D]
    [CartesianMonoidalCategory C] [CartesianMonoidalCategory D] {L : D ⥤ C} {F : C ⥤ D}
    (adj : L ⊣ F) [F.Monoidal] {X : D} {G : C} [GrpObj G] (f : X ⟶ F.obj G) :
    (adj.homEquiv X G).symm f = 1 ↔ f = 1 := by
  let e : (X ⟶ F.obj G) ≃* (L.obj X ⟶ G) :=
    { (adj.homEquiv X G).symm with map_mul' := adjunction_homEquiv_symm_mul adj X G }
  exact map_eq_one_iff e e.injective

namespace LocalCover

variable {K : Type} [Field K] {X : SmoothProjCurve K} {𝒥 : X.AbelJacobiSystem}
  {k : Type} [Field k] [Algebra K k] {z : X.Point k} {N : ℕ}
  {B : Over (Spec (.of k))} [GrpObj B] (φ : (jac 𝒥 k).toOver ⟶ B) [IsMonHom φ]
  {ψ : B ⟶ (jac 𝒥 k).toOver}

/-- **The kernel of `φ` is a subgroup of `A[N]`** if `[N] = ψ ∘ φ` for homomorphisms `φ : A → B`
and `ψ : B → A`, so it acts on `C_N` by translation. -/
theorem translationSubgroup_kernelInclusion [IsMonHom ψ] (h : φ ≫ ψ = mulMap 𝒥 k N) :
    TranslationSubgroup 𝒥 N (kernelInclusion φ) where
  mono := inferInstance
  killed := by
    rw [← comp_mulMap, ← h, ← Category.assoc, kernelInclusion_comp, MonObj.one_comp]
  one := ⟨1, MonObj.one_comp _⟩
  inv x := ⟨x⁻¹, GrpObj.inv_comp _ _⟩
  mul x y := ⟨x * y, MonObj.mul_comp _ _ _⟩

/-- **`(id, φ)` is a torsor under the kernel of `φ`** (splitlocal.tex l.22–26). Let
`P = X ×_{A,ψ} B`, with projections `c` and `s`, and let `r : C_N → P` be the map
`(x, u) ↦ (x, φ u)`. The kernel pair of `r` is `K × C_N` for the kernel `K` of `φ`, with the
projection to `C_N` and the action `(t, (x, u)) ↦ (x, u + t)`: two points `(x, u)` and `(x', u')`
of `C_N` have the same image if and only if `x = x'` and `φ (u' - u) = 0`. -/
theorem isKernelPair_target (hi : TranslationSubgroup 𝒥 N (kernelInclusion φ))
    {P : Over (Spec (.of k))} {c : P ⟶ X.baseChange k} {s : P ⟶ B}
    (hP : IsPullback c s (abelEmbedding 𝒥 z) ψ) {r : cover 𝒥 z N ⟶ P}
    (hc : r ≫ c = toCurve 𝒥 z N) (hs : r ≫ s = toJac 𝒥 z N ≫ φ) :
    IsKernelPair r (prod.snd : kernelObject φ ⨯ cover 𝒥 z N ⟶ cover 𝒥 z N) (hi.target z) := by
  have hw : (prod.snd : kernelObject φ ⨯ cover 𝒥 z N ⟶ _) ≫ r = hi.target z ≫ r := by
    apply hP.hom_ext
    · rw [Category.assoc, Category.assoc, hc, hi.target_toCurve]
    · rw [Category.assoc, Category.assoc, hs, TranslationSubgroup.target, translateBy_toJac_assoc,
        MonObj.mul_comp, Category.assoc, Category.assoc, kernelInclusion_comp, MonObj.comp_one,
        mul_one]
  have hj := hi.jointlyMono z
  -- The difference `l u` of two points of `C_N` with the same image, a point of the kernel.
  have key (u : PullbackCone r r) : ((u.fst ≫ toJac 𝒥 z N)⁻¹ * (u.snd ≫ toJac 𝒥 z N)) ≫ φ = 1 := by
    rw [MonObj.mul_comp, GrpObj.inv_comp, Category.assoc, Category.assoc, ← hs, ← Category.assoc,
      ← Category.assoc, u.condition, inv_mul_cancel]
  let l (u : PullbackCone r r) : u.pt ⟶ kernelObject φ := (kernelPointsEquiv φ _).symm ⟨_, key u⟩
  have hl (u : PullbackCone r r) : l u ≫ kernelInclusion φ =
      (u.fst ≫ toJac 𝒥 z N)⁻¹ * (u.snd ≫ toJac 𝒥 z N) :=
    congrArg Subtype.val ((kernelPointsEquiv φ _).apply_symm_apply ⟨_, key u⟩)
  have h₁ (u : PullbackCone r r) : prod.lift (l u) u.fst ≫ prod.snd = u.fst := prod.lift_snd _ _
  have h₂ (u : PullbackCone r r) : prod.lift (l u) u.fst ≫ hi.target z = u.snd := by
    rw [hi.lift_target]
    apply hom_ext 𝒥 z
    · rw [translateBy_toCurve, ← hc, ← Category.assoc, ← Category.assoc, u.condition]
    · rw [translateBy_toJac, hl, mul_inv_cancel_left]
  exact ⟨⟨hw⟩, ⟨PullbackCone.IsLimit.mk hw (fun u ↦ prod.lift (l u) u.fst) h₁ h₂
    fun u m hm₁ hm₂ ↦ hj.right_cancellation _ _ (hm₁.trans (h₁ u).symm) (hm₂.trans (h₂ u).symm)⟩⟩

variable {Ω : Type} [Field Ω] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω]

/-- **The `Ω`-points of the kernel of `φ`** are the points of `J[N](Ω)` that `φ` kills, if `N` kills
the kernel. -/
theorem range_kernelInclusion (hi : TranslationSubgroup 𝒥 N (kernelInclusion φ))
    {H : AddSubgroup (Torsion 𝒥 Ω N)}
    (hH : ∀ t : Torsion 𝒥 Ω N, t ∈ H ↔ pointMorph 𝒥 k (t : (ofTC 𝒥.J).Point Ω) ≫ φ = 1) :
    Set.range (fun x : SAV.spec k Ω ⟶ kernelObject φ ↦ x ≫ kernelInclusion φ) =
      Set.image (fun t : Torsion 𝒥 Ω N ↦ pointMorph 𝒥 k (t : (ofTC 𝒥.J).Point Ω)) H := by
  ext u
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨t, ht⟩ := pointMorph_surjective 𝒥 k (x ≫ kernelInclusion φ)
    have htN : t ∈ Torsion 𝒥 Ω N := by
      rw [AddSubgroup.torsionBy.nsmul_iff]
      apply pointMorph_injective 𝒥 k
      rw [pointMorph_nsmul, ht, ← MonObj.comp_pow, hi.killed, MonObj.comp_one, pointMorph_zero]
    refine ⟨⟨t, htN⟩, (hH _).mpr ?_, ht⟩
    change pointMorph 𝒥 k t ≫ φ = 1
    rw [ht, Category.assoc, kernelInclusion_comp, MonObj.comp_one]
  · rintro ⟨t, ht, rfl⟩
    exact ⟨(kernelPointsEquiv φ _).symm ⟨_, (hH t).mp ht⟩,
      congrArg Subtype.val ((kernelPointsEquiv φ _).apply_symm_apply _)⟩

/-- **The push-out of `C_N` by `φ` is the quotient by the kernel of `φ`** (splitlocal.tex
l.22–26). Let `char k = 0`, `Ω` algebraically closed, and `[N] = ψ ∘ φ` on `A` for homomorphisms
`φ : A → B` and `ψ : B → A`, with `φ` finite, flat and surjective. Let `H ⊆ J[N](Ω)` be the set of
`N`-torsion points that `φ` kills, `P = X ×_{A,ψ} B` with projections `c` and `s`, and
`r : C_N → P` the map `(x, u) ↦ (x, φ u)`. Then `P` is the quotient `C_N / H`, under `C_N`.

Proof: `r` is a base change of `φ`, so it is finite, flat and surjective. Its kernel pair is
`K × C_N` for the kernel `K` of `φ`, with the projection and the action (`isKernelPair_target`).
`K` is finite étale (`Standard.etale_of_isFinite_of_charZero`), so over `Ω` it is the constant group
of its `Ω`-points, which are `H` (`range_kernelInclusion`). Hence a map from `(C_N)_Ω` is invariant
under `H` if and only if it coequalizes the kernel pair (`TranslationSubgroup.invariant_iff`). So
`r` is invariant under `H` and factors through `π : C_N → C_N / H`. Conversely, `π` coequalizes the
kernel pair over `Ω`, hence over `k`, and factors through the regular epimorphism `r`. The two maps
between `P` and `C_N / H` are inverse to each other, as `r` and `π` are epimorphisms. -/
theorem CoverQuotient.exists_iso_of_isPullback [CharZero k] [IsAlgClosed Ω]
    {H : AddSubgroup (Torsion 𝒥 Ω N)} (q : CoverQuotient 𝒥 z Ω N H) [IsMonHom ψ]
    [IsFinite φ.left] [Flat φ.left] [Surjective φ.left] (h : φ ≫ ψ = mulMap 𝒥 k N)
    (hH : ∀ t : Torsion 𝒥 Ω N, t ∈ H ↔ pointMorph 𝒥 k (t : (ofTC 𝒥.J).Point Ω) ≫ φ = 1)
    {P : Over (Spec (.of k))} {c : P ⟶ X.baseChange k} {s : P ⟶ B}
    (hP : IsPullback c s (abelEmbedding 𝒥 z) ψ) {r : cover 𝒥 z N ⟶ P}
    (hc : r ≫ c = LocalCover.toCurve 𝒥 z N) (hs : r ≫ s = toJac 𝒥 z N ≫ φ) :
    ∃ e : P ≅ q.curve.toOver, r ≫ e.hom = q.π := by
  have hi := translationSubgroup_kernelInclusion φ h
  have hS := range_kernelInclusion φ hi hH
  have hk := isKernelPair_target φ hi hP hc hs
  have : IsFinite (kernelObject φ).hom := kernel_isFinite φ
  have : IsCommMonObj (kernelObject φ) := kernelGroup_commutative φ
  have : Etale (kernelObject φ).hom := Standard.etale_of_isFinite_of_charZero _
  -- `r` is a base change of `φ`.
  have hr : IsPullback r (toJac 𝒥 z N) s φ := by
    refine IsPullback.of_right ?_ hs hP
    rw [hc, h]
    exact IsPullback.of_hasPullback _ _
  have hr' := (Over.forget _).map_isPullback hr
  have : IsFinite r.left := MorphismProperty.of_isPullback (P := @IsFinite) hr'.flip ‹_›
  have : Flat r.left := MorphismProperty.of_isPullback (P := @Flat) hr'.flip ‹_›
  have : Surjective r.left := MorphismProperty.of_isPullback (P := @Surjective) hr'.flip ‹_›
  have : Epi r.left := Flat.epi_of_flat_of_surjective _
  have : Epi r := Over.epi_of_epi_left r
  -- `π` coequalizes the kernel pair of `r`: it does over `Ω`, and the projection from the base
  -- change to `Ω` is an epimorphism.
  have hπ : prod.snd ≫ q.π = hi.target z ≫ q.π := by
    have h' := (hi.invariant_iff z H hS ((baseChangeOver k Ω).map q.π)).mpr q.invariant
    rw [← Functor.map_comp, ← Functor.map_comp] at h'
    apply Over.OverMorphism.ext
    rw [← cancel_epi (pullback.fst (kernelObject φ ⨯ cover 𝒥 z N).hom
      (Spec.map (CommRingCat.ofHom (algebraMap k Ω)))),
      ← pullback_map_left_fst, ← pullback_map_left_fst, h']
  -- So `π` descends along `r`.
  obtain ⟨g, hg⟩ := IsRegularEpi.exists_of_isKernelPair r.left (hk.map (Over.forget _)) q.π.left
    (congrArg Over.Hom.left hπ)
  let G : P ⟶ q.curve.toOver := Over.homMk g (by
    rw [← cancel_epi r.left, ← Category.assoc, hg, Over.w q.π, Over.w r])
  have hG : r ≫ G = q.π := Over.OverMorphism.ext hg
  -- `r` is invariant under the translations by `H`, so it factors through `π`.
  have hinv := (hi.invariant_iff z H hS ((baseChangeOver k Ω).map r)).mp (by
    rw [← Functor.map_comp, ← Functor.map_comp, hk.w])
  refine ⟨⟨G, q.lift r hinv, ?_, ?_⟩, hG⟩
  · rw [← cancel_epi r, reassoc_of% hG, q.π_lift, Category.comp_id]
  · exact q.hom_ext (by rw [q.π_lift_assoc, hG, Category.comp_id])

end LocalCover

end SectionConjecture
