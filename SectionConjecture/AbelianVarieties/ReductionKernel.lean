import SectionConjecture.AbelianVarieties.GoodReductionGalois
import OAI.NumberTheory.ShaAV.Pow.Affine

/-!
# The kernel of reduction modulo a square-zero ideal

Draft §2, `intnorms.tex` l.418–420: "on a formal group multiplication by `p` takes the
`p^a`-ball into the `p^{a+1}`-ball for `a ≥ 1`". Let `𝒜` be a good model over a valuation ring
`O`, and `g : S → S'` a surjection of `O`-algebras whose kernel `N` has square zero. The kernel
of `𝒜(S) → 𝒜(S')` is the group `Lie(𝒜) ⊗ N`, so it is killed by every integer that kills `N`
(`GoodModel.nsmul_eq_zero_of_pointMap_eq_zero`).

We avoid tangent spaces, as in openai/math's `SAV.Infinitesimal.divide_kernel` (which treats
abelian varieties over a field). All points of the kernel lie in one affine open of `𝒜`, so finite
families of them glue uniquely to points over the fibre products `S ×_{S'} ⋯ ×_{S'} S`. The maps
`(r₀, r₁) ↦ r₁ + c (r₀ - r₁)` and `(r₀, r₁, r₂) ↦ r₀ + r₁ - r₂` out of these fibre products are
ring maps because `N² = 0`. Applied to the point that glues `x` and `0`, the first gives `c • x`;
for `c = n` it is the second projection, which gives `0`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory SAV.Infinitesimal
open scoped MonObj

namespace SectionConjecture.ReductionKernel

variable {S S' : Type} [CommRing S] [CommRing S'] (g : S →+* S')

/-! ### Fibre products of copies of `S` over `S'` -/

/-- The fibre product `S ×_{S'} ⋯ ×_{S'} S` of copies of `S` indexed by `I`. -/
def joined (I : Type) : Subring (I → S) where
  carrier := {x | ∀ i j, g (x i) = g (x j)}
  mul_mem' {x y} hx hy i j := by simp only [Pi.mul_apply, map_mul, hx i j, hy i j]
  one_mem' _ _ := rfl
  add_mem' {x y} hx hy i j := by simp only [Pi.add_apply, map_add, hx i j, hy i j]
  zero_mem' _ _ := rfl
  neg_mem' {x} hx i j := by simp only [Pi.neg_apply, map_neg, hx i j]

variable {I J : Type}

/-- The `i`-th projection. -/
def pr (i : I) : joined g I →+* S :=
  (Pi.evalRingHom (fun _ : I => S) i).comp (joined g I).subtype

/-- The ring map into the fibre product with components `φ i`. -/
def lift {R : Type} [CommRing R] (φ : J → (R →+* S)) (h : ∀ i j, g.comp (φ i) = g.comp (φ j)) :
    R →+* joined g J :=
  (RingHom.pi φ).codRestrict _ fun r i j => RingHom.congr_fun (h i j) r

@[simp]
theorem pr_apply (i : I) (x : joined g I) : pr g i x = x.1 i :=
  rfl

@[simp]
theorem pr_lift {R : Type} [CommRing R] (φ : J → (R →+* S))
    (h : ∀ i j, g.comp (φ i) = g.comp (φ j)) (i : J) : (pr g i).comp (lift g φ h) = φ i :=
  rfl

/-- The diagonal `S → S ×_{S'} ⋯ ×_{S'} S`. -/
def diag (I : Type) : S →+* joined g I :=
  lift g (fun _ : I => RingHom.id S) fun _ _ => rfl

/-- The ring map `S ×_{S'} ⋯ ×_{S'} S → S ×_{S'} ⋯ ×_{S'} S` reindexing the factors along `τ`. -/
def reindex (τ : J → I) : joined g I →+* joined g J :=
  lift g (fun j => pr g (τ j)) fun _ _ => RingHom.ext fun x => x.2 _ _

@[simp]
theorem pr_reindex (τ : J → I) (j : J) : (pr g j).comp (reindex g τ) = pr g (τ j) :=
  rfl

theorem reindex_comp {O : Type} [CommRing O] {f : O →+* S} (τ : J → I) :
    (reindex g τ).comp ((diag g I).comp f) = (diag g J).comp f :=
  rfl

theorem joined_ext {x y : joined g I} (h : ∀ i, pr g i x = pr g i y) : x = y :=
  Subtype.ext (funext h)

theorem agree (x : joined g I) (i j : I) : g (pr g i x) = g (pr g j x) :=
  x.2 i j

theorem sub_mem_ker (x : joined g I) (i j : I) : g (pr g i x - pr g j x) = 0 := by
  rw [map_sub, agree g x i j, sub_self]

variable {g}

theorem ker_sq_eq_bot (h₂ : ∀ s t, g s = 0 → g t = 0 → s * t = 0) :
    RingHom.ker g ^ 2 = ⊥ := by
  rw [sq, eq_bot_iff, Ideal.mul_le]
  intro s hs t ht
  exact (Ideal.mem_bot).mpr (h₂ s t hs ht)

/-- The projections of the fibre product are surjective on spectra. -/
theorem spec_pr_surjective (h₂ : ∀ s t, g s = 0 → g t = 0 → s * t = 0) (i : I) :
    Function.Surjective (Spec.map (CommRingCat.ofHom (pr g i))) := by
  apply spec_surjective _ (fun x => ⟨diag g I x, rfl⟩)
  rw [sq, eq_bot_iff, Ideal.mul_le]
  intro x hx y hy
  change pr g i x = 0 at hx
  change pr g i y = 0 at hy
  refine (Ideal.mem_bot).mpr (joined_ext g fun j => ?_)
  rw [map_mul, map_zero]
  exact h₂ _ _ (by rw [agree g x j i, hx, map_zero]) (by rw [agree g y j i, hy, map_zero])

/-! ### Gluing points that lie in one affine open -/

section Glue

variable {X : Scheme.{0}} {U : X.Opens}

/-- Two points over the fibre product that agree on every factor are equal, if one factor lies in
an affine open. -/
theorem glue_ext (h₂ : ∀ s t, g s = 0 → g t = 0 → s * t = 0) (hU : IsAffineOpen U)
    {P Q : Spec (.of (joined g I)) ⟶ X}
    (h : ∀ i : I, Spec.map (CommRingCat.ofHom (pr g i)) ≫ P =
      Spec.map (CommRingCat.ofHom (pr g i)) ≫ Q)
    (i : I) (hP : ∀ x, (Spec.map (CommRingCat.ofHom (pr g i)) ≫ P) x ∈ U) :
    P = Q := by
  obtain ⟨p, rfl⟩ := affine_exists hU P <| by
    intro x
    obtain ⟨x, rfl⟩ := spec_pr_surjective h₂ i x
    exact hP x
  rw [h] at hP
  obtain ⟨q, rfl⟩ := affine_exists hU Q <| by
    intro x
    obtain ⟨x, rfl⟩ := spec_pr_surjective h₂ i x
    exact hP x
  apply congrArg (affine hU)
  refine CommRingCat.hom_ext (RingHom.ext fun x => joined_ext g fun j => ?_)
  have e := affine_injective _ ((pre_affine hU _ _).symm.trans ((h j).trans (pre_affine hU _ _)))
  exact congr($(e).hom x)

/-- Points over `S` that agree over `S'` and lie in one affine open glue to a point over the fibre
product. -/
theorem glue_exists (hU : IsAffineOpen U) (P : I → (Spec (.of S) ⟶ X))
    (hP : ∀ i x, P i x ∈ U)
    (h : ∀ i j, Spec.map (CommRingCat.ofHom g) ≫ P i = Spec.map (CommRingCat.ofHom g) ≫ P j) :
    ∃ Q : Spec (.of (joined g I)) ⟶ X, ∀ i, Spec.map (CommRingCat.ofHom (pr g i)) ≫ Q = P i := by
  choose p hp using fun i => affine_exists hU (P i) (hP i)
  have hpg (i j : I) : g.comp (p i).hom = g.comp (p j).hom := by
    have e := affine_injective hU ((pre_affine hU _ _).symm.trans
      ((by rw [hp i, hp j]; exact h i j :
        Spec.map (CommRingCat.ofHom g) ≫ affine hU (p i) =
          Spec.map (CommRingCat.ofHom g) ≫ affine hU (p j)).trans (pre_affine hU _ _)))
    exact congrArg CommRingCat.Hom.hom e
  refine ⟨affine hU (CommRingCat.ofHom (lift g (fun i => (p i).hom) hpg)), fun i => ?_⟩
  rw [pre_affine, ← hp i]
  rfl

end Glue

/-! ### Points of a good model in the kernel of reduction -/

variable {k : Type} [Field k] {A : SAV.AbVar k} {O : ValuationSubring k} (𝒜 : A.GoodModel O)

/-- The unit section `Spec O → 𝒜`. -/
def unitSection : Spec (.of O) ⟶ 𝒜.sch.left :=
  (CartesianMonoidalCategory.toUnit (Over.mk (𝟙 (Spec (.of O))))).left ≫ η[𝒜.sch].left

/-- The zero point over `R` factors through the unit section. -/
theorem zero_left {R : Type} [CommRing R] (f : O →+* R) :
    (Additive.toMul (0 : 𝒜.PointOf f)).left =
      Spec.map (CommRingCat.ofHom f) ≫ unitSection 𝒜 := by
  change (CartesianMonoidalCategory.toUnit _ ≫ η[𝒜.sch]).left = _
  have : CartesianMonoidalCategory.toUnit (specOver f) =
      (Over.homMk (specOver f).hom (by simp) : specOver f ⟶ Over.mk (𝟙 (Spec (.of O)))) ≫
        CartesianMonoidalCategory.toUnit _ :=
    CartesianMonoidalCategory.toUnit_unique _ _
  rw [this]
  rfl

/-- An affine open of `𝒜` containing the unit section. -/
theorem exists_affineOpen_unitSection :
    ∃ U : 𝒜.sch.left.Opens, IsAffineOpen U ∧ ∀ t, unitSection 𝒜 t ∈ U := by
  let c : Spec (.of O) := IsLocalRing.closedPoint O
  obtain ⟨_, ⟨U, hU, rfl⟩, hc, -⟩ :=
    𝒜.sch.left.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (unitSection 𝒜 c)) isOpen_univ
  refine ⟨U, hU, fun t => ?_⟩
  have ht : t ⤳ c := (PrimeSpectrum.le_iff_specializes t c).mp (IsLocalRing.le_maximalIdeal
    t.isPrime.ne_top)
  exact (ht.map (unitSection 𝒜).continuous).mem_open U.isOpen hc

/-- Replace the ring map of `GoodModel.pointMap` by an equal one. -/
theorem pointMap_congr' {R R' : Type} [CommRing R] [CommRing R'] {f : O →+* R}
    {f' : O →+* R'} {u v : R →+* R'} (huv : u = v) (hu : u.comp f = f') (x : 𝒜.PointOf f) :
    𝒜.pointMap u hu x = 𝒜.pointMap v (huv ▸ hu) x := by
  subst huv
  rfl

section Kernel

variable (hs : Function.Surjective g) (h₂ : ∀ s t, g s = 0 → g t = 0 → s * t = 0)
include hs h₂

/-- A point in the kernel of `𝒜(S) → 𝒜(S')` lies in every open containing the unit section,
since `Spec S' → Spec S` is surjective. -/
theorem mem_of_pointMap_eq_zero {U : 𝒜.sch.left.Opens} (hU : ∀ t, unitSection 𝒜 t ∈ U)
    {f : O →+* S} (P : 𝒜.PointOf f) (hP : 𝒜.pointMap g rfl P = 0) (z : Spec (.of S)) :
    (Additive.toMul P).left z ∈ U := by
  obtain ⟨y, rfl⟩ := spec_surjective (CommRingCat.ofHom g) hs (ker_sq_eq_bot h₂) z
  have h : Spec.map (CommRingCat.ofHom g) ≫ (Additive.toMul P).left =
      (Additive.toMul (0 : 𝒜.PointOf (g.comp f))).left :=
    congrArg (fun Q => (Additive.toMul Q).left) hP
  rw [zero_left] at h
  change (Spec.map (CommRingCat.ofHom g) ≫ (Additive.toMul P).left) y ∈ U
  rw [h]
  exact hU _

omit hs h₂ in
theorem pr_comp_diag_comp {f : O →+* S} (i : I) : (pr g i).comp ((diag g I).comp f) = f :=
  rfl

/-- **Gluing in the kernel of reduction.** A family of points of `𝒜(S)` in the kernel of
`𝒜(S) → 𝒜(S')` glues uniquely to a point over the fibre product of copies of `S` over `S'`. -/
theorem kernel_glue [Nonempty I] {f : O →+* S} (P : I → 𝒜.PointOf f)
    (hP : ∀ i, 𝒜.pointMap g rfl (P i) = 0) :
    ∃! Q : 𝒜.PointOf ((diag g I).comp f),
      ∀ i, 𝒜.pointMap (pr g i) (pr_comp_diag_comp i) Q = P i := by
  obtain ⟨j⟩ := ‹Nonempty I›
  obtain ⟨U, hU, hUe⟩ := exists_affineOpen_unitSection 𝒜
  have hmem := mem_of_pointMap_eq_zero 𝒜 hs h₂ hUe (f := f)
  obtain ⟨q, hq⟩ := glue_exists hU (fun i => (Additive.toMul (P i)).left)
    (fun i => hmem _ (hP i)) (fun i l => by
      have hi := congrArg (fun Q => (Additive.toMul Q).left) (hP i)
      have hl := congrArg (fun Q => (Additive.toMul Q).left) (hP l)
      exact hi.trans hl.symm)
  have hqO : q ≫ 𝒜.sch.hom = Spec.map (CommRingCat.ofHom ((diag g I).comp f)) := by
    apply glue_ext h₂ (isAffineOpen_top (Spec (.of O))) _ j (fun _ => trivial)
    intro i
    rw [← Category.assoc, hq, Over.w (Additive.toMul (P i)), ← Spec.map_comp]
    rfl
  let Q : 𝒜.PointOf ((diag g I).comp f) := Additive.ofMul (Over.homMk q hqO)
  refine ⟨Q, fun i => ?_, fun Q' hQ' => ?_⟩
  · apply Additive.toMul.injective
    exact Over.OverMorphism.ext (hq i)
  · apply Additive.toMul.injective
    apply Over.OverMorphism.ext
    change (Additive.toMul Q').left = q
    refine (glue_ext h₂ hU (fun i => ?_) j ?_).symm
    · rw [hq]
      exact (congrArg (fun Q => (Additive.toMul Q).left) (hQ' i)).symm
    · rw [hq]
      exact hmem _ (hP j)

end Kernel

/-! ### Two ring maps out of fibre products -/

section RingMaps

variable (h₂ : ∀ s t, g s = 0 → g t = 0 → s * t = 0)

/-- `(r₀, r₁) ↦ r₁ + c (r₀ - r₁)`, a ring map because the kernel of `g` has square zero. -/
def lineMap (c : ℕ) : joined g (Fin 2) →+* S where
  toFun r := pr g 1 r + c * (pr g 0 r - pr g 1 r)
  map_one' := by simp
  map_mul' a b := by
    have h := h₂ _ _ (sub_mem_ker g a 0 1) (sub_mem_ker g b 0 1)
    simp only [map_mul]
    linear_combination ((c : S) - (c : S) ^ 2) * h
  map_zero' := by simp
  map_add' a b := by simp only [map_add]; ring

theorem lineMap_apply (c : ℕ) (r : joined g (Fin 2)) :
    lineMap h₂ c r = pr g 1 r + c * (pr g 0 r - pr g 1 r) :=
  rfl

/-- `(r₀, r₁, r₂) ↦ r₀ + r₁ - r₂`, a ring map because the kernel of `g` has square zero. -/
def sumMap : joined g (Fin 3) →+* S where
  toFun r := pr g 0 r + pr g 1 r - pr g 2 r
  map_one' := by simp
  map_mul' a b := by
    have h01 := h₂ _ _ (sub_mem_ker g a 0 2) (sub_mem_ker g b 1 2)
    have h10 := h₂ _ _ (sub_mem_ker g a 1 2) (sub_mem_ker g b 0 2)
    simp only [map_mul]
    linear_combination -h01 - h10
  map_zero' := by simp
  map_add' a b := by simp only [map_add]; ring

theorem sumMap_apply (r : joined g (Fin 3)) :
    sumMap h₂ r = pr g 0 r + pr g 1 r - pr g 2 r :=
  rfl


theorem lineMap_comp {O : Type} [CommRing O] {f : O →+* S} (c : ℕ) :
    (lineMap h₂ c).comp ((diag g (Fin 2)).comp f) = f :=
  RingHom.ext fun o => by
    change f o + c * (f o - f o) = f o
    ring

theorem sumMap_comp {O : Type} [CommRing O] {f : O →+* S} :
    (sumMap h₂).comp ((diag g (Fin 3)).comp f) = f :=
  RingHom.ext fun o => by
    change f o + f o - f o = f o
    ring

/-- `lineMap c` agrees with the second projection modulo the kernel of `g`. -/
theorem comp_lineMap (c : ℕ) : g.comp (lineMap h₂ c) = g.comp (pr g 1) :=
  RingHom.ext fun r => by
    change g (pr g 1 r + c * (pr g 0 r - pr g 1 r)) = g (pr g 1 r)
    rw [map_add, map_mul, sub_mem_ker g r 0 1, mul_zero, add_zero]

end RingMaps

/-! ### The kernel is killed by every integer that kills `N` -/

section Torsion

variable (hs : Function.Surjective g) (h₂ : ∀ s t, g s = 0 → g t = 0 → s * t = 0)
include hs h₂

variable {f : O →+* S}

/-- `(r₀, r₁, r₂) ↦ r₀ + r₁ - r₂` adds points of the kernel. -/
theorem pointMap_sumMap {y₁ y₂ : 𝒜.PointOf f} (hy₁ : 𝒜.pointMap g rfl y₁ = 0)
    (hy₂ : 𝒜.pointMap g rfl y₂ = 0) (Q : 𝒜.PointOf ((diag g (Fin 3)).comp f))
    (hQ : ∀ i, 𝒜.pointMap (pr g i) (pr_comp_diag_comp i) Q = ![y₁, y₂, 0] i) :
    𝒜.pointMap (sumMap h₂) (sumMap_comp h₂) Q = y₁ + y₂ := by
  obtain ⟨q₁, hq₁, -⟩ := kernel_glue 𝒜 hs h₂ (I := Fin 2) ![y₁, 0]
    (by intro i; fin_cases i <;> simp [hy₁])
  obtain ⟨q₂, hq₂, -⟩ := kernel_glue 𝒜 hs h₂ (I := Fin 2) ![y₂, 0]
    (by intro i; fin_cases i <;> simp [hy₂])
  have hQ' : Q = 𝒜.pointMap (reindex g ![0, 1, 1]) (reindex_comp g _) q₁ +
      𝒜.pointMap (reindex g ![1, 0, 1]) (reindex_comp g _) q₂ := by
    refine (kernel_glue 𝒜 hs h₂ ![y₁, y₂, 0] ?_).unique hQ fun i => ?_
    · intro i; fin_cases i <;> simp [hy₁, hy₂]
    rw [map_add, pointMap_pointMap, pointMap_pointMap,
      pointMap_congr' 𝒜 (pr_reindex g _ i), pointMap_congr' 𝒜 (pr_reindex g _ i)]
    fin_cases i
    · simp [hq₁ 0, hq₂ 1]
    · simp [hq₁ 1, hq₂ 0]
    · simp [hq₁ 1, hq₂ 1]
  have e₁ : (sumMap h₂).comp (reindex g (![0, 1, 1] : Fin 3 → Fin 2)) = pr g 0 :=
    RingHom.ext fun r => by
      change pr g 0 r + pr g 1 r - pr g 1 r = pr g 0 r
      ring
  have e₂ : (sumMap h₂).comp (reindex g (![1, 0, 1] : Fin 3 → Fin 2)) = pr g 0 :=
    RingHom.ext fun r => by
      change pr g 1 r + pr g 0 r - pr g 1 r = pr g 0 r
      ring
  rw [hQ', map_add, pointMap_pointMap, pointMap_pointMap, pointMap_congr' 𝒜 e₁,
    pointMap_congr' 𝒜 e₂, hq₁ 0, hq₂ 0]
  rfl

/-- The kernel of `𝒜(S) → 𝒜(S')` is killed by every `n` that kills the kernel of `g`. -/
theorem nsmul_eq_zero {n : ℕ} (hn : ∀ s, g s = 0 → (n : S) * s = 0) {y : 𝒜.PointOf f}
    (hy : 𝒜.pointMap g rfl y = 0) : n • y = 0 := by
  obtain ⟨q, hq, -⟩ := kernel_glue 𝒜 hs h₂ (I := Fin 2) ![y, 0]
    (by intro i; fin_cases i <;> simp [hy])
  have key (c : ℕ) : 𝒜.pointMap (lineMap h₂ c) (lineMap_comp h₂ c) q = c • y := by
    induction c with
    | zero =>
      have e : lineMap h₂ 0 = pr g 1 := RingHom.ext fun r => by simp [lineMap_apply]
      rw [zero_smul, pointMap_congr' 𝒜 e, hq 1]
      rfl
    | succ c ih =>
      have hφ (i : Fin 3) :
          g.comp (![lineMap h₂ c, pr g 0, pr g 1] i) = g.comp (pr g 1) := by
        fin_cases i
        · exact comp_lineMap h₂ c
        · exact RingHom.ext fun r => agree g r 0 1
        · rfl
      let β := lift g ![lineMap h₂ c, pr g 0, pr g 1] fun i j => (hφ i).trans (hφ j).symm
      have hσβ : (sumMap h₂).comp β = lineMap h₂ (c + 1) :=
        RingHom.ext fun r => by
          change pr g 1 r + c * (pr g 0 r - pr g 1 r) + pr g 0 r - pr g 1 r = _
          rw [lineMap_apply]
          push_cast
          ring
      have hF : 𝒜.pointMap g rfl (𝒜.pointMap (lineMap h₂ c) (lineMap_comp h₂ c) q) = 0 := by
        rw [pointMap_pointMap, pointMap_congr' 𝒜 (comp_lineMap h₂ c),
          ← pointMap_pointMap 𝒜 (pr g 1) g (pr_comp_diag_comp 1) rfl, hq 1]
        exact map_zero _
      have hβ : β.comp ((diag g (Fin 2)).comp f) = (diag g (Fin 3)).comp f :=
        RingHom.ext fun o => joined_ext g fun i => by
          fin_cases i
          · exact RingHom.congr_fun (lineMap_comp h₂ c) o
          · rfl
          · rfl
      have hsum := pointMap_sumMap 𝒜 hs h₂ hF hy (𝒜.pointMap β hβ q) (fun i => by
        rw [pointMap_pointMap, pointMap_congr' 𝒜 (pr_lift g _ _ i)]
        fin_cases i
        · rfl
        · exact hq 0
        · exact hq 1)
      rw [pointMap_pointMap, pointMap_congr' 𝒜 hσβ, ih] at hsum
      rw [hsum, succ_nsmul]
  have e : lineMap h₂ n = pr g 1 :=
    RingHom.ext fun r => by
      rw [lineMap_apply, hn _ (sub_mem_ker g r 0 1), add_zero]
  rw [← key n, pointMap_congr' 𝒜 e, hq 1]
  rfl

end Torsion

/-- **The kernel of reduction modulo a square-zero ideal is killed by every integer that kills
the ideal.** Let `𝒜` be a good model over `O` and `g : S → S'` a surjection of `O`-algebras whose
kernel `N` satisfies `N² = 0`. If `n N = 0`, then `n x = 0` for every `x ∈ 𝒜(S)` that maps to
`0` in `𝒜(S')`. (The kernel is `Lie(𝒜) ⊗ N`: SGA 3, Exposé II, §4.) -/
theorem _root_.SAV.AbVar.GoodModel.nsmul_eq_zero_of_pointMap_eq_zero {f : O →+* S}
    {f' : O →+* S'} (g : S →+* S') (h : g.comp f = f') (hs : Function.Surjective g)
    (h₂ : ∀ s t, g s = 0 → g t = 0 → s * t = 0) {n : ℕ} (hn : ∀ s, g s = 0 → (n : S) * s = 0)
    {x : 𝒜.PointOf f} (hx : 𝒜.pointMap g h x = 0) : n • x = 0 := by
  subst h
  exact nsmul_eq_zero 𝒜 hs h₂ hn hx

end SectionConjecture.ReductionKernel
