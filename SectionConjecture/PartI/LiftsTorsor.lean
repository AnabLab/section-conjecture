import SectionConjecture.PartI.MetroRed
import OAI.NumberTheory.ShaAV.Pow.Points

/-!
# The lifts of a point of `C_b` to `Z_n` (#1210)

Draft §4, `lem:splitcount`, splitlocal.tex l.291–296: over one point of `C_b`, "the lifts are a
torsor for `U/p^{n−b}U` by multiplication by `p^b` into `U/p^nU`. Frobenius acts affinely on this
set". The argument is on points over an algebraically closed `Ω`:

* `translatePoint P t`: the translate `(x, u) ↦ (x, u + t)` of a point `P ∈ C_N(Ω)` by
  `t ∈ J[N](Ω)`, and its compatibility with `π : C_N → C_N / H` (`translatePoint_comp_π`), with
  the maps `C_N → C_{N'}` (`translatePoint_comp_map`) and with `Aut(Ω/k)`
  (`specMap_comp_translatePoint`);
* the lifts of a point of `C_{N'}` to `C_N` exist (`exists_comp_map_eq`, `J(Ω)` is divisible)
  and are a torsor under `J[N/N'](Ω)` (`exists_translatePoint_of_comp_map_eq`);
* `CoverQuotient.exists_comp_π_eq` and `CoverQuotient.exists_translatePoint_eq`: the points of
  `C_N / H` over `Ω` are the `H`-orbits of the points of `C_N`;
* `SplitLocal.exists_lifts_equiv`: the lifts of `q ∈ C_b(Ω)` to `Z_n` are a torsor under
  `T/(L + p^{n−b}T)`, `x ↦ π_n(P₀ + p^b x)` for a lift `P₀` of `q` to `C_n`, and `σ ∈ Aut(Ω/k)`
  fixing `q` acts on it by `x ↦ σ x + a`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory TauCeti.AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj Pointwise

namespace SectionConjecture.LocalCover

variable {K : Type} [Field K] {X : SmoothProjCurve K} {𝒥 : X.AbelJacobiSystem}
  {k : Type} [Field k] [Algebra K k] {z : X.Point k} {Ω : Type} [Field Ω] [Algebra k Ω]
  [Algebra K Ω] [IsScalarTower K k Ω]

local notation "sk" => Spec.map (CommRingCat.ofHom (algebraMap K k))
local notation "sΩ" => Spec.map (CommRingCat.ofHom (algebraMap k Ω))

/-! ### `J(Ω)` as morphisms `Spec Ω → A` -/

variable (𝒥 k) in
/-- `pointMorph : J(Ω) → Hom_k(Spec Ω, A)` is injective. -/
theorem pointMorph_injective :
    Function.Injective
      (pointMorph 𝒥 k : (ofTC 𝒥.J).Point Ω → (SAV.spec k Ω ⟶ (jac 𝒥 k).toOver)) := by
  intro s t h
  have h' := congrArg (fun m ↦ (homEquivMul (SAV.spec k Ω) 𝒥.J.toOver m).left) h
  simp only [pointMorph, MulEquiv.apply_symm_apply] at h'
  apply Additive.toMul.injective
  apply Over.OverMorphism.ext
  simp only [specTower, ptHom, Over.comp_left, Over.homMk_left, Category.id_comp] at h'
  exact h'

variable (𝒥 k) in
/-- `pointMorph : J(Ω) → Hom_k(Spec Ω, A)` is surjective. -/
theorem pointMorph_surjective :
    Function.Surjective
      (pointMorph 𝒥 k : (ofTC 𝒥.J).Point Ω → (SAV.spec k Ω ⟶ (jac 𝒥 k).toOver)) := by
  intro m
  let adj := Over.mapPullbackAdj (Spec.map (CommRingCat.ofHom (algebraMap K k)))
  let m' := (adj.homEquiv (SAV.spec k Ω) 𝒥.J.toOver).symm m
  have hw : m'.left ≫ 𝒥.J.toOver.hom = (SAV.spec K Ω).hom := by
    rw [Over.w m']
    change Spec.map (CommRingCat.ofHom (algebraMap k Ω)) ≫ sk = _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
    rfl
  let t : (ofTC 𝒥.J).Point Ω :=
    Additive.ofMul (Over.homMk m'.left hw : SAV.spec K Ω ⟶ (ofTC 𝒥.J).sch)
  have ht : specTower ≫ ptHom 𝒥 t = m' := by
    apply Over.OverMorphism.ext
    simp only [specTower, ptHom, t, Over.comp_left, Over.homMk_left, Category.id_comp]
    rfl
  refine ⟨t, ?_⟩
  change (adj.homEquiv (SAV.spec k Ω) 𝒥.J.toOver) (specTower ≫ ptHom 𝒥 t) = m
  rw [ht]
  exact Equiv.apply_symm_apply _ m

theorem pointMorph_pow_eq_one {N : ℕ} (t : Torsion 𝒥 Ω N) :
    pointMorph 𝒥 k (t : (ofTC 𝒥.J).Point Ω) ^ N = 1 := by
  rw [← pointMorph_nsmul, Torsion.nsmul, pointMorph_zero]

/-- `σ ∈ Aut(Ω/k)` acts on `pointMorph t` through its action on `t`. -/
theorem specMap_comp_pointMorph (σ : Ω ≃ₐ[k] Ω) (t : (ofTC 𝒥.J).Point Ω) :
    SAV.specMap (σ : Ω →ₐ[k] Ω) ≫ pointMorph 𝒥 k t =
      pointMorph 𝒥 k ((ofTC 𝒥.J).map ((σ : Ω →ₐ[k] Ω).restrictScalars K) t) := by
  let adj := Over.mapPullbackAdj (Spec.map (CommRingCat.ofHom (algebraMap K k)))
  apply (adj.homEquiv (SAV.spec k Ω) 𝒥.J.toOver).symm.injective
  change (adj.homEquiv (SAV.spec k Ω) 𝒥.J.toOver).symm
      (SAV.specMap (σ : Ω →ₐ[k] Ω) ≫ (adj.homEquiv (SAV.spec k Ω) 𝒥.J.toOver)
        (specTower ≫ ptHom 𝒥 t)) =
    (adj.homEquiv (SAV.spec k Ω) 𝒥.J.toOver).symm
      ((adj.homEquiv (SAV.spec k Ω) 𝒥.J.toOver)
        (specTower ≫ ptHom 𝒥 ((ofTC 𝒥.J).map ((σ : Ω →ₐ[k] Ω).restrictScalars K) t)))
  rw [Adjunction.homEquiv_naturality_left_symm, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  have h : (Over.map (Spec.map (CommRingCat.ofHom (algebraMap K k)))).map
      (SAV.specMap (σ : Ω →ₐ[k] Ω)) ≫ specTower =
        specTower ≫ SAV.specMap ((σ : Ω →ₐ[k] Ω).restrictScalars K) := by
    apply Over.OverMorphism.ext
    change _ ≫ 𝟙 _ = 𝟙 _ ≫ _
    simp
    rfl
  rw [← Category.assoc, h, Category.assoc]
  rfl

/-! ### Translating points of `C_N` -/

/-- The translate `(x, u) ↦ (x, u + t)` of a point `P ∈ C_N(Ω)` by `t ∈ J[N](Ω)`. -/
def translatePoint {N : ℕ} (P : SAV.spec k Ω ⟶ cover 𝒥 z N) (t : Torsion 𝒥 Ω N) :
    SAV.spec k Ω ⟶ cover 𝒥 z N :=
  translateBy 𝒥 P (pointMorph 𝒥 k (t : (ofTC 𝒥.J).Point Ω)) (pointMorph_pow_eq_one t)

@[reassoc (attr := simp)]
theorem translatePoint_toCurve {N : ℕ} (P : SAV.spec k Ω ⟶ cover 𝒥 z N) (t : Torsion 𝒥 Ω N) :
    translatePoint P t ≫ toCurve 𝒥 z N = P ≫ toCurve 𝒥 z N :=
  translateBy_toCurve _ _ _ _

@[reassoc (attr := simp)]
theorem translatePoint_toJac {N : ℕ} (P : SAV.spec k Ω ⟶ cover 𝒥 z N) (t : Torsion 𝒥 Ω N) :
    translatePoint P t ≫ toJac 𝒥 z N =
      (P ≫ toJac 𝒥 z N) * pointMorph 𝒥 k (t : (ofTC 𝒥.J).Point Ω) :=
  translateBy_toJac _ _ _ _

theorem translatePoint_zero {N : ℕ} (P : SAV.spec k Ω ⟶ cover 𝒥 z N) :
    translatePoint P 0 = P := by
  refine hom_ext 𝒥 z (translatePoint_toCurve _ _) ?_
  rw [translatePoint_toJac, ZeroMemClass.coe_zero, pointMorph_zero, mul_one]

theorem translatePoint_translatePoint {N : ℕ} (P : SAV.spec k Ω ⟶ cover 𝒥 z N)
    (s t : Torsion 𝒥 Ω N) :
    translatePoint (translatePoint P s) t = translatePoint P (s + t) := by
  refine hom_ext 𝒥 z ?_ ?_
  · simp only [translatePoint_toCurve]
  · simp only [translatePoint_toJac, AddMemClass.coe_add, pointMorph_add, mul_assoc]

theorem translatePoint_comm {N : ℕ} (P : SAV.spec k Ω ⟶ cover 𝒥 z N) (s t : Torsion 𝒥 Ω N) :
    translatePoint (translatePoint P s) t = translatePoint (translatePoint P t) s := by
  rw [translatePoint_translatePoint, translatePoint_translatePoint, add_comm]

/-- The translations act freely on the points of `C_N`. -/
theorem translatePoint_injective {N : ℕ} (P : SAV.spec k Ω ⟶ cover 𝒥 z N) :
    Function.Injective (translatePoint P) := by
  intro s t h
  have h' := congrArg (· ≫ toJac 𝒥 z N) h
  simp only [translatePoint_toJac, mul_right_inj] at h'
  exact Subtype.ext (pointMorph_injective 𝒥 k h')

/-- `σ ∈ Aut(Ω/k)` carries `P + t` to `σ P + σ t`. -/
theorem specMap_comp_translatePoint {N : ℕ} (σ : Ω ≃ₐ[k] Ω) (P : SAV.spec k Ω ⟶ cover 𝒥 z N)
    (t : Torsion 𝒥 Ω N) :
    SAV.specMap (σ : Ω →ₐ[k] Ω) ≫ translatePoint P t =
      translatePoint (SAV.specMap (σ : Ω →ₐ[k] Ω) ≫ P) (torsionGalois 𝒥 σ N t) := by
  refine hom_ext 𝒥 z ?_ ?_
  · simp only [Category.assoc, translatePoint_toCurve]
  · simp only [Category.assoc, translatePoint_toJac, MonObj.comp_mul, specMap_comp_pointMorph]
    rfl

/-- The section `Spec Ω → W_Ω` of a point `P ∈ W(Ω)`, as a morphism over `k`. -/
def pointSection {W : Over (Spec (.of k))} (P : SAV.spec k Ω ⟶ W) :
    SAV.spec k Ω ⟶ (Over.map sΩ).obj ((baseChangeOver k Ω).obj W) :=
  Over.homMk (pullback.lift P.left (𝟙 _) (by rw [Over.w P, Category.id_comp]; rfl)) (by
    change pullback.lift _ _ _ ≫ pullback.snd _ _ ≫ _ = _
    rw [pullback.lift_snd_assoc, Category.id_comp]
    rfl)

@[reassoc (attr := simp)]
theorem pointSection_projΩ {W : Over (Spec (.of k))} (P : SAV.spec k Ω ⟶ W) :
    pointSection P ≫ projΩ Ω W = P := by
  apply Over.OverMorphism.ext
  exact pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem pointSection_projSpecΩ {W : Over (Spec (.of k))} (P : SAV.spec k Ω ⟶ W) :
    pointSection P ≫ projSpecΩ Ω W = 𝟙 _ := by
  apply Over.OverMorphism.ext
  exact pullback.lift_snd _ _ _

/-- On points, `translateT` is `translatePoint`. -/
theorem translatePoint_eq {N : ℕ} (P : SAV.spec k Ω ⟶ cover 𝒥 z N) (t : Torsion 𝒥 Ω N) :
    translatePoint P t =
      pointSection P ≫ (Over.map sΩ).map (translateT 𝒥 z t) ≫ fstΩ 𝒥 z Ω N := by
  rw [map_translateΩ_fstΩ]
  refine hom_ext 𝒥 z ?_ ?_
  · rw [translatePoint_toCurve, Category.assoc, translateBy_toCurve, pointSection_projΩ_assoc]
  · rw [translatePoint_toJac, Category.assoc, translateBy_toJac, MonObj.comp_mul,
      pointSection_projΩ_assoc, pointSection_projSpecΩ_assoc]

/-- Translating a point by an element of `H` does not change its image in `C_N / H`. -/
theorem CoverQuotient.translatePoint_comp_π {N : ℕ} {H : AddSubgroup (Torsion 𝒥 Ω N)}
    (q : CoverQuotient 𝒥 z Ω N H) (P : SAV.spec k Ω ⟶ cover 𝒥 z N) {t : Torsion 𝒥 Ω N}
    (ht : t ∈ H) : translatePoint P t ≫ q.π = P ≫ q.π := by
  have h := congrArg (fun f ↦ pointSection P ≫ (Over.map sΩ).map f ≫ projΩ Ω q.curve.toOver)
    (q.invariant t ht)
  simp only [Functor.map_comp, Category.assoc, map_baseChange_projΩ,
    pointSection_projΩ_assoc] at h
  rw [translatePoint_eq, Category.assoc, Category.assoc, h]

/-! ### Lifting points along `C_N → C_{N'}` -/

/-- Translating by an element of `J[d](Ω)` does not change the image in `C_{N'}`, `N = N' d`. -/
theorem translatePoint_comp_map {N N' d : ℕ} (h : N = N' * d) (P : SAV.spec k Ω ⟶ cover 𝒥 z N)
    {t : Torsion 𝒥 Ω N} (ht : d • (t : (ofTC 𝒥.J).Point Ω) = 0) :
    translatePoint P t ≫ map 𝒥 z h = P ≫ map 𝒥 z h := by
  refine hom_ext 𝒥 z ?_ ?_
  · simp only [Category.assoc, map_toCurve, translatePoint_toCurve]
  · rw [Category.assoc, Category.assoc, map_toJac, ← Category.assoc, ← Category.assoc P,
      translatePoint_toJac, comp_mulMap, comp_mulMap, mul_pow, ← pointMorph_nsmul, ht,
      pointMorph_zero, mul_one]

/-- Two points of `C_N` with the same image in `C_{N'}`, `N = N' d`, differ by a translation by
an element of `J[d](Ω)`. -/
theorem exists_translatePoint_of_comp_map_eq {N N' d : ℕ} (h : N = N' * d)
    {P₁ P₂ : SAV.spec k Ω ⟶ cover 𝒥 z N} (hP : P₁ ≫ map 𝒥 z h = P₂ ≫ map 𝒥 z h) :
    ∃ t : Torsion 𝒥 Ω N, d • (t : (ofTC 𝒥.J).Point Ω) = 0 ∧ translatePoint P₁ t = P₂ := by
  let w := (P₁ ≫ toJac 𝒥 z N)⁻¹ * (P₂ ≫ toJac 𝒥 z N)
  have hJ : (P₁ ≫ toJac 𝒥 z N) ^ d = (P₂ ≫ toJac 𝒥 z N) ^ d := by
    rw [← comp_mulMap (a := P₁ ≫ toJac 𝒥 z N) (N := d),
      ← comp_mulMap (a := P₂ ≫ toJac 𝒥 z N) (N := d),
      Category.assoc, Category.assoc, ← map_toJac 𝒥 z h, ← Category.assoc, hP, Category.assoc]
  have hw : w ^ d = 1 := by
    rw [mul_pow, inv_pow, hJ, inv_mul_cancel]
  obtain ⟨t₀, ht₀⟩ := pointMorph_surjective 𝒥 k w
  have hd : d • t₀ = 0 := by
    apply pointMorph_injective 𝒥 k
    rw [pointMorph_nsmul, ht₀, hw, pointMorph_zero]
  have hN : t₀ ∈ Torsion 𝒥 Ω N := by
    rw [AddSubgroup.torsionBy.nsmul_iff, h, mul_comm, mul_nsmul, hd, smul_zero]
  refine ⟨⟨t₀, hN⟩, hd, hom_ext 𝒥 z ?_ ?_⟩
  · have hC := congrArg (· ≫ toCurve 𝒥 z N') hP
    simpa only [Category.assoc, map_toCurve, translatePoint_toCurve] using hC
  · rw [translatePoint_toJac]
    change _ * pointMorph 𝒥 k t₀ = _
    rw [ht₀, mul_inv_cancel_left]

/-- **The points of `C_{N'}` lift to `C_N`** over an algebraically closed field, for `N = N' d`
with `d > 0`: `J(Ω)` is divisible. -/
theorem exists_comp_map_eq [CharZero K] [IsAlgClosed Ω] {N N' d : ℕ} (h : N = N' * d)
    (hd : 0 < d) (P' : SAV.spec k Ω ⟶ cover 𝒥 z N') :
    ∃ P : SAV.spec k Ω ⟶ cover 𝒥 z N, P ≫ map 𝒥 z h = P' := by
  obtain ⟨t₀, ht₀⟩ := pointMorph_surjective 𝒥 k (P' ≫ toJac 𝒥 z N')
  obtain ⟨u₀, hu₀⟩ := SAV.PowAPI.surj (ofTC 𝒥.J) Ω hd t₀
  let u := pointMorph 𝒥 k u₀
  have hu : u ^ d = P' ≫ toJac 𝒥 z N' := by
    rw [← ht₀, ← hu₀, pointMorph_nsmul]
  have hc : (P' ≫ toCurve 𝒥 z N') ≫ abelEmbedding 𝒥 z = u ≫ mulMap 𝒥 k N := by
    rw [Category.assoc, toCurve_abelEmbedding, ← Category.assoc, ← hu, comp_mulMap,
      comp_mulMap, h, mul_comm, pow_mul]
  let P : SAV.spec k Ω ⟶ cover 𝒥 z N := pullback.lift (P' ≫ toCurve 𝒥 z N') u hc
  have h1 : P ≫ toCurve 𝒥 z N = P' ≫ toCurve 𝒥 z N' := pullback.lift_fst _ _ _
  have h2 : P ≫ toJac 𝒥 z N = u := pullback.lift_snd _ _ _
  refine ⟨P, hom_ext 𝒥 z ?_ ?_⟩
  · rw [Category.assoc, map_toCurve, h1]
  · rw [Category.assoc, map_toJac, ← Category.assoc, h2, comp_mulMap, hu]

/-! ### Points of the quotients -/

/-- **The points of `C_N / H` over `Ω` lift to `C_N`** (splitlocal.tex l.21–33, l.52–60: `C_N →
C_N / H` is the quotient by the free action of `H`). Let `char k = 0`, `Ω` algebraically closed,
`N > 0`, and `H ⊆ J[N](Ω)` stable under `Aut(Ω/k)`. Then every `Q ∈ (C_N / H)(Ω)` is `π(P)` for
some `P ∈ C_N(Ω)`.

Proof: `H` descends to a finite étale subgroup scheme `𝓗 ⊆ A[N]` (as in `exists_coverQuotient`),
and the quotient `π' : C_N → C_N / 𝓗` of `TranslationSubgroup.exists_quotient` is finite étale and
surjective. It satisfies the universal property `desc`, so `q.curve ≅ C_N / 𝓗` compatibly with
`π`. The fibre of `π'` over `Q : Spec Ω → C_N / 𝓗` is finite étale and nonempty over `Spec Ω`, so
it has an `Ω`-point since `Ω` is algebraically closed (D. Mumford, *Abelian Varieties*, 1970,
§12, Theorem 1: `π'` is finite, surjective and a torsor under `𝓗`). -/
theorem CoverQuotient.exists_comp_π_eq [CharZero k] [IsAlgClosed Ω] {N : ℕ} (hN : 0 < N)
    {H : AddSubgroup (Torsion 𝒥 Ω N)} (hH : ∀ σ : Ω ≃ₐ[k] Ω, H.map (torsionGalois 𝒥 σ N) ≤ H)
    (q : CoverQuotient 𝒥 z Ω N H) (Q : SAV.spec k Ω ⟶ q.curve.toOver) :
    ∃ P : SAV.spec k Ω ⟶ cover 𝒥 z N, P ≫ q.π = Q := by
  obtain ⟨_, _, _, _, q', _, he, hs, _⟩ := exists_coverQuotient_with_kernelPair 𝒥 z hN H hH
  let f := q.lift q'.π q'.invariant
  let g := q'.lift q.π q.invariant
  have hf : q.π ≫ f = q'.π := q.π_lift _ _
  have hg : q'.π ≫ g = q.π := q'.π_lift _ _
  have hfg : f ≫ g = 𝟙 _ := q.hom_ext (by rw [← Category.assoc, hf, hg, Category.comp_id])
  obtain ⟨p, hp⟩ := SAV.Pow.exists_lift q'.π.left (Q ≫ f).left
  have hw : p ≫ (cover 𝒥 z N).hom = (SAV.spec k Ω).hom := by
    rw [← Over.w q'.π, ← Category.assoc, hp, Over.w]
  let P : SAV.spec k Ω ⟶ cover 𝒥 z N := Over.homMk p hw
  have hP : P ≫ q'.π = Q ≫ f := Over.OverMorphism.ext hp
  refine ⟨P, ?_⟩
  rw [← hg, ← Category.assoc, hP, Category.assoc, hfg, Category.comp_id]

/-- The kernel pair identifies points in the same fibre with pairs given by a translation
(splitlocal.tex l.21–33, l.52–60). -/
private theorem exists_translatePoint_eq_of_kernelPair
    {N : ℕ} {S : AddSubgroup (Torsion 𝒥 Ω N)} {G : Over (Spec (.of k))}
    {i : G ⟶ (jac 𝒥 k).toOver} (hi : TranslationSubgroup 𝒥 N i)
    (hS : Set.range (fun x : SAV.spec k Ω ⟶ G ↦ x ≫ i) =
      Set.image (fun t : Torsion 𝒥 Ω N ↦ pointMorph 𝒥 k (t : (ofTC 𝒥.J).Point Ω)) S)
    {V : Over (Spec (.of k))} {π : cover 𝒥 z N ⟶ V}
    (hk : IsKernelPair π.left (prod.snd : G ⨯ cover 𝒥 z N ⟶ cover 𝒥 z N).left (hi.target z).left)
    {P P' : SAV.spec k Ω ⟶ cover 𝒥 z N} (h : P ≫ π = P' ≫ π) :
    ∃ t ∈ S, translatePoint P t = P' := by
  let s : G ⨯ cover 𝒥 z N ⟶ cover 𝒥 z N := prod.snd
  let a := hk.lift P.left P'.left (congrArg Over.Hom.left h)
  have hs : a ≫ s.left = P.left := hk.lift_fst _ _ _
  let b : SAV.spec k Ω ⟶ G ⨯ cover 𝒥 z N := Over.homMk a (by
    rw [← s.w, ← Category.assoc, hs, P.w])
  have hb : b ≫ s = P := Over.OverMorphism.ext hs
  have hb' : b ≫ hi.target z = P' := Over.OverMorphism.ext (hk.lift_snd _ _ _)
  let x : SAV.spec k Ω ⟶ G := b ≫ prod.fst
  have hx : x ≫ i ∈ Set.range (fun y : SAV.spec k Ω ⟶ G ↦ y ≫ i) := ⟨x, rfl⟩
  rw [hS] at hx
  obtain ⟨t, ht, hx⟩ := hx
  have hprod : b = prod.lift x P := by
    apply prod.hom_ext
    · exact (prod.lift_fst _ _).symm
    · exact hb.trans (prod.lift_snd _ _).symm
  refine ⟨t, ht, ?_⟩
  rw [← hb', hprod, hi.lift_target]
  apply hom_ext 𝒥 z
  · rw [translatePoint_toCurve, translateBy_toCurve]
  · rw [translatePoint_toJac, translateBy_toJac]
    exact congrArg ((P ≫ toJac 𝒥 z N) * ·) hx

/-- **The fibres of `C_N(Ω) → (C_N / H)(Ω)` are the `H`-orbits** (splitlocal.tex l.21–33,
l.52–60: `C_N → C_N / H` is the quotient by the free action of `H`). Let `char k = 0`, `Ω`
algebraically closed, `N > 0`, and `H ⊆ J[N](Ω)` stable under `Aut(Ω/k)`. If two points
`P, P' ∈ C_N(Ω)` have the same image in `C_N / H`, then `P' = P + t` for some `t ∈ H`. The
converse is `CoverQuotient.translatePoint_comp_π`.

Proof: as in `exists_comp_π_eq`, `q.curve` is the quotient `C_N / 𝓗` of
`TranslationSubgroup.exists_quotient` by a finite étale subgroup scheme `𝓗 ⊆ A[N]` whose
`Ω`-points are `H`. That quotient is effective: `C_N ×_{C_N / 𝓗} C_N ≅ 𝓗 × C_N`, by
`(h, P) ↦ (P, P + h)` (the `IsKernelPair` clause; D. Mumford, *Abelian Varieties*, 1970, §12,
Theorem 1). So `(P, P')` is `(P, P + h)` for an `Ω`-point `h` of `𝓗`, that is an element of
`H`. -/
theorem CoverQuotient.exists_translatePoint_eq [CharZero k] [IsAlgClosed Ω] {N : ℕ} (hN : 0 < N)
    {H : AddSubgroup (Torsion 𝒥 Ω N)} (hH : ∀ σ : Ω ≃ₐ[k] Ω, H.map (torsionGalois 𝒥 σ N) ≤ H)
    (q : CoverQuotient 𝒥 z Ω N H) {P P' : SAV.spec k Ω ⟶ cover 𝒥 z N}
    (hP : P ≫ q.π = P' ≫ q.π) : ∃ t ∈ H, translatePoint P t = P' := by
  obtain ⟨_, _, hi, hS, q', _, _, _, hk⟩ := exists_coverQuotient_with_kernelPair 𝒥 z hN H hH
  apply exists_translatePoint_eq_of_kernelPair (π := q'.π) hi hS hk
  rw [← q.π_lift q'.π q'.invariant, ← Category.assoc, hP, Category.assoc]

end SectionConjecture.LocalCover

namespace SectionConjecture.SplitLocal

open LocalCover

/-! ### Levels of the Tate module -/

section Tate

variable {p : ℕ} [Fact p.Prime] {A : Type*} [AddCommGroup A]

private theorem proj_pow_smul_eq_nsmul (m j : ℕ) (y : TauCeti.TateModule p A) :
    TauCeti.TateModule.proj m ((p : ℤ_[p]) ^ j • y) = p ^ j • TauCeti.TateModule.proj m y := by
  rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul, map_nsmul]

/-- `y ∈ T` with `y mod p^n = 0` lies in `p^n T`. -/
theorem exists_eq_pow_smul_of_proj_eq_zero {n : ℕ} {y : TauCeti.TateModule p A}
    (hy : TauCeti.TateModule.proj n y = 0) : ∃ w, y = (p : ℤ_[p]) ^ n • w := by
  have key (m : ℕ) : p ^ m • (TauCeti.TateModule.proj (n + m) y : A) = 0 := by
    have h := TauCeti.TateModule.coe_proj_eq_pow_sub_nsmul y (Nat.le_add_right n m)
    rw [Nat.add_sub_cancel_left] at h
    rw [← h, hy]
    rfl
  refine ⟨TauCeti.TateModule.mk
    (fun m ↦ ⟨(TauCeti.TateModule.proj (n + m) y : A), AddSubgroup.torsionBy.nsmul_iff.mpr
      (key m)⟩) fun m ↦ Subtype.ext ?_, TauCeti.TateModule.ext fun m ↦ Subtype.ext ?_⟩
  · have h := congrArg Subtype.val (TauCeti.TateModule.proj_succ y (n + m))
    rw [TauCeti.tateModuleTransition_apply] at h
    rw [TauCeti.tateModuleTransition_apply]
    exact h
  · rw [proj_pow_smul_eq_nsmul, AddSubgroup.coe_nsmul, TauCeti.TateModule.proj_mk]
    have h := TauCeti.TateModule.coe_proj_eq_pow_sub_nsmul y (Nat.le_add_left m n)
    rw [Nat.add_sub_cancel] at h
    exact h

end Tate

/-! ### The lifts of a point of `C_b` to `Z_n` -/

section Lifts

variable {k : Type} [Field k] [CharZero k] {X : SmoothProjCurve k} {𝒥 : X.AbelJacobiSystem}
  {z : X.Point k} {O : ValuationSubring k} {𝒢 : GoodModels 𝒥 z O}
  {Ω : Type} [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] {V : ValuationSubring Ω}
  {hV : V.comap (algebraMap k Ω) = O} {p : ℕ} [Fact p.Prime]

/-- **The lifts of a point of `C_b` to `Z_n` are a torsor under `T/(L + p^{n−b}T)`, with an
affine Galois action** (`lem:splitcount`, splitlocal.tex l.291–296), for any `g : Z_n → C_b`
with `g π_n = π_{nb}` (such as `rho`) and `L` stable under `Aut(Ω/k)`.

Proof: fix a lift `P₀ ∈ C_n(Ω)` of `q` (`exists_comp_map_eq`). The lifts of `q` to `C_n` are the
`P₀ + t` for `t ∈ J[p^{n−b}](Ω) = p^b T/p^n T` (`exists_translatePoint_of_comp_map_eq`), and the
points of `Z_n` are the `H`-orbits of the points of `C_n`, for `H = (p^b L + p^n T)/p^n T`. So
`x ↦ π_n(P₀ + p^b x)` is onto the lifts, and identifies two `x` exactly when they differ by an
element of `L + p^{n−b}T`, since `T` is torsion free. If `σ` fixes `q`, then `σ P₀` and
`P₀ + p^b a` have the same image in `Z_n` for some `a`, and `σ(P₀ + p^b x) = σ P₀ + p^b σ x`. -/
theorem exists_lifts_equiv {b n : ℕ} (hbn : b ≤ n) (qZ : ZQuotient 𝒥 z 𝒢 Ω hV p b n)
    (g : qZ.curve.toOver ⟶ cover 𝒥 z (p ^ b))
    (hg : qZ.π ≫ g = map 𝒥 z (pow_mul_pow_sub p hbn).symm)
    (hL : ∀ σ : Ω ≃ₐ[k] Ω, ∀ t ∈ connected 𝒥 z 𝒢 hV p,
      galoisTate 𝒥 p σ t ∈ connected 𝒥 z 𝒢 hV p)
    (q : SAV.spec k Ω ⟶ cover 𝒥 z (p ^ b)) (σ : Ω ≃ₐ[k] Ω)
    (hσ : SAV.specMap (σ : Ω →ₐ[k] Ω) ≫ q = q) :
    ∃ e : {Q' : SAV.spec k Ω ⟶ qZ.curve.toOver // Q' ≫ g = q} ≃
        tate 𝒥 Ω p ⧸ (connected 𝒥 z 𝒢 hV p ⊔ ((p : ℤ_[p]) ^ (n - b)) • ⊤),
      ∃ a, ∀ Q₁ Q₂, Q₂.1 = SAV.specMap (σ : Ω →ₐ[k] Ω) ≫ Q₁.1 → ∀ x,
        e Q₁ = Submodule.Quotient.mk x →
          e Q₂ = Submodule.Quotient.mk (galoisTate 𝒥 p σ x) + a := by
  classical
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hp0 (j : ℕ) : ((p : ℤ_[p]) ^ j) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne')
  have hN : 0 < p ^ n := pow_pos hp n
  set h := (pow_mul_pow_sub p hbn).symm
  set L := connected 𝒥 z 𝒢 hV p
  set M := L ⊔ ((p : ℤ_[p]) ^ (n - b)) • (⊤ : Submodule ℤ_[p] (tate 𝒥 Ω p))
  set Hs := subgroupOf 𝒥 p (levelSubmodule 𝒥 z 𝒢 hV p b n) n
  let τ := torsionPoint (Ω := Ω) 𝒥 p n
  have hH (σ' : Ω ≃ₐ[k] Ω) : Hs.map (torsionGalois 𝒥 σ' (p ^ n)) ≤ Hs := by
    rintro _ ⟨_, ⟨m, hm, rfl⟩, rfl⟩
    exact ⟨_, galoisTate_mem_levelSubmodule σ' (hL σ') hm, torsionPoint_galoisTate σ' m⟩
  -- `T → J[p^n](Ω)` is onto
  obtain ⟨r, hr⟩ := AV.tate_card (ofTC 𝒥.J) Ω p
  have hτs : Function.Surjective τ := TauCeti.TateModule.proj_surjective
    (TauCeti.TateModule.tateModuleTransition_surjective_of_natCard hp.ne' hr) n
  have hτd (x : tate 𝒥 Ω p) :
      p ^ (n - b) • ((τ ((p : ℤ_[p]) ^ b • x) : Torsion 𝒥 Ω (p ^ n)) : (ofTC 𝒥.J).Point Ω) =
        0 := by
    change p ^ (n - b) •
      ((TauCeti.TateModule.proj n ((p : ℤ_[p]) ^ b • x) : (ofTC 𝒥.J).Point Ω)) = 0
    rw [← TauCeti.TateModule.coe_proj_eq_pow_sub_nsmul _ hbn, proj_pow_smul_eq_nsmul,
      AddSubgroup.coe_nsmul]
    exact AddSubgroup.torsionBy.nsmul_iff.mp (TauCeti.TateModule.proj b x).2
  -- a lift of `q` to `C_n`, and the action of `T` on the lifts
  obtain ⟨P₀, hP₀⟩ := exists_comp_map_eq h (pow_pos hp (n - b)) q
  let act : tate 𝒥 Ω p → (SAV.spec k Ω ⟶ cover 𝒥 z (p ^ n)) :=
    fun x ↦ translatePoint P₀ (τ ((p : ℤ_[p]) ^ b • x))
  have act_add (x y : tate 𝒥 Ω p) :
      act (x + y) = translatePoint (act x) (τ ((p : ℤ_[p]) ^ b • y)) := by
    simp only [act, translatePoint_translatePoint, smul_add, map_add]
  let S := {Q' : SAV.spec k Ω ⟶ qZ.curve.toOver // Q' ≫ g = q}
  let f : tate 𝒥 Ω p → S := fun x ↦ ⟨act x ≫ qZ.π, by
    rw [Category.assoc, hg, translatePoint_comp_map h _ (hτd x), hP₀]⟩
  have hfeq (x y : tate 𝒥 Ω p) : act x ≫ qZ.π = act y ≫ qZ.π ↔ x - y ∈ M := by
    constructor
    · intro hxy
      obtain ⟨t, ⟨m, hm, rfl⟩, hte⟩ := qZ.exists_translatePoint_eq hN hH hxy
      rw [translatePoint_translatePoint] at hte
      have h0 : τ ((p : ℤ_[p]) ^ b • x + m - (p : ℤ_[p]) ^ b • y) = 0 := by
        rw [map_sub, map_add, translatePoint_injective P₀ hte, sub_self]
      obtain ⟨w, hw⟩ := exists_eq_pow_smul_of_proj_eq_zero h0
      obtain ⟨_, hl₀, _, hu₀, hm'⟩ := Submodule.mem_sup.mp hm
      obtain ⟨l, hl, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hl₀
      obtain ⟨u, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hu₀
      have hz : (p : ℤ_[p]) ^ b • (x - y + l - (p : ℤ_[p]) ^ (n - b) • (w - u)) = 0 := by
        rw [smul_sub, smul_add, smul_sub, smul_smul, ← pow_add, Nat.add_sub_cancel' hbn,
          smul_sub, ← hw, ← hm']
        abel
      have hz' := TateModuleTorsionFree.eq_zero_of_smul_eq_zero (hp0 b) hz
      refine Submodule.mem_sup.mpr ⟨-l, L.neg_mem hl, (p : ℤ_[p]) ^ (n - b) • (w - u),
        Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top, ?_⟩
      rw [← sub_eq_zero, ← neg_eq_zero, ← hz']
      abel
    · intro hxy
      obtain ⟨l, hl, _, hw, hlw⟩ := Submodule.mem_sup.mp hxy
      obtain ⟨w, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hw
      have hm : (p : ℤ_[p]) ^ b • (x - y) ∈ levelSubmodule 𝒥 z 𝒢 hV p b n :=
        Submodule.mem_sup.mpr ⟨_, Submodule.smul_mem_pointwise_smul l _ L hl,
          (p : ℤ_[p]) ^ n • w, Submodule.smul_mem_pointwise_smul w _ ⊤ Submodule.mem_top, by
            rw [← hlw, smul_add, smul_smul, ← pow_add, Nat.add_sub_cancel' hbn]⟩
      rw [show x = y + (x - y) by abel, act_add]
      exact qZ.translatePoint_comp_π _ ⟨_, hm, rfl⟩
  -- `f` descends to a bijection from `T/(L + p^{n−b}T)`
  let F : tate 𝒥 Ω p ⧸ M → S := Quotient.lift f fun x y (hxy : M.quotientRel x y) ↦ by
    rw [Submodule.quotientRel_def] at hxy
    exact Subtype.ext ((hfeq x y).mpr hxy)
  have hFmk (x : tate 𝒥 Ω p) : F (Submodule.Quotient.mk x) = f x := rfl
  have hF : Function.Bijective F := by
    constructor
    · intro c d hcd
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ c
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ d
      rw [hFmk, hFmk] at hcd
      exact (Submodule.Quotient.eq M).mpr ((hfeq x y).mp (congrArg Subtype.val hcd))
    · intro Q'
      obtain ⟨P, hP⟩ := qZ.exists_comp_π_eq hN hH Q'.1
      have hPq : P₀ ≫ map 𝒥 z h = P ≫ map 𝒥 z h := by
        rw [hP₀, ← hg, ← Category.assoc, hP, Q'.2]
      obtain ⟨t, htd, rfl⟩ := exists_translatePoint_of_comp_map_eq h hPq
      obtain ⟨y, rfl⟩ := hτs t
      have h0 : τ ((p : ℤ_[p]) ^ (n - b) • y) = 0 := by
        apply Subtype.ext
        change ((TauCeti.TateModule.proj n ((p : ℤ_[p]) ^ (n - b) • y) :
          (ofTC 𝒥.J).Point Ω)) = 0
        rw [proj_pow_smul_eq_nsmul, AddSubgroup.coe_nsmul]
        exact htd
      obtain ⟨w, hw⟩ := exists_eq_pow_smul_of_proj_eq_zero h0
      have hyw : y = (p : ℤ_[p]) ^ b • w := by
        rw [← sub_eq_zero]
        refine TateModuleTorsionFree.eq_zero_of_smul_eq_zero (hp0 (n - b)) ?_
        rw [smul_sub, hw, smul_smul, ← pow_add, Nat.sub_add_cancel hbn, sub_self]
      refine ⟨Submodule.Quotient.mk w, Subtype.ext ?_⟩
      rw [hFmk, ← hP, hyw]
  let e : S ≃ tate 𝒥 Ω p ⧸ M := (Equiv.ofBijective F hF).symm
  have he (x : tate 𝒥 Ω p) : e (f x) = Submodule.Quotient.mk x := by
    show (Equiv.ofBijective F hF).symm ((Equiv.ofBijective F hF) (Submodule.Quotient.mk x)) = _
    exact Equiv.symm_apply_apply _ _
  -- the action of `σ`
  have hact0 : act 0 = P₀ := by
    simp only [act, smul_zero, map_zero, translatePoint_zero]
  let σQ₀ : S := ⟨SAV.specMap (σ : Ω →ₐ[k] Ω) ≫ (f 0).1, by rw [Category.assoc, (f 0).2, hσ]⟩
  obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective M (e σQ₀)
  have hfa : f a = σQ₀ := by
    rw [← hFmk, ha]
    exact (Equiv.ofBijective F hF).apply_symm_apply σQ₀
  obtain ⟨t₀, ht₀, ht₀e⟩ := qZ.exists_translatePoint_eq hN hH
    (P := act a) (P' := SAV.specMap (σ : Ω →ₐ[k] Ω) ≫ P₀) (by
      have h1 := congrArg Subtype.val hfa
      change act a ≫ qZ.π = SAV.specMap (σ : Ω →ₐ[k] Ω) ≫ act 0 ≫ qZ.π at h1
      rw [h1, hact0, Category.assoc])
  have key (x : tate 𝒥 Ω p) : SAV.specMap (σ : Ω →ₐ[k] Ω) ≫ act x ≫ qZ.π =
      act (a + galoisTate 𝒥 p σ x) ≫ qZ.π := by
    rw [← Category.assoc, specMap_comp_translatePoint, ← ht₀e, translatePoint_comm,
      qZ.translatePoint_comp_π _ ht₀, act_add, ← torsionPoint_galoisTate, map_smul]
  refine ⟨e, Submodule.Quotient.mk a, fun Q₁ Q₂ hQ x hx ↦ ?_⟩
  have h1 : Q₁ = f x := by
    have h' : (Equiv.ofBijective F hF) (e Q₁) = Q₁ := Equiv.apply_symm_apply _ _
    rw [← h', hx]
    rfl
  have h2 : Q₂ = f (a + galoisTate 𝒥 p σ x) := by
    apply Subtype.ext
    rw [hQ, h1]
    exact key x
  rw [h2, he, Submodule.Quotient.mk_add, add_comm]

end Lifts

end SectionConjecture.SplitLocal
