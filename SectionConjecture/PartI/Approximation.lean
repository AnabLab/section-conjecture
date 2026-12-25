import SectionConjecture.Foundations.UniformGroups
import SectionConjecture.Standard.GlobalGaloisCohomology
import SectionConjecture.PartI.CohomologySpecialization
import SectionConjecture.PartI.TwistedMeasures
import SectionConjecture.PartI.ApproximationShapiro
import SectionConjecture.PartI.RegularSpecialization
import SectionConjecture.PartI.LevelBridge
import SectionConjecture.PartI.UniformRank
import SectionConjecture.Standard.OreDomain
import SectionConjecture.Standard.UniformIwasawa

/-!
# Approximation in the cohomology of a uniform tower

Draft §5, Lemma 5.2 (`lem:approx`, splitglobal.tex lines 191–288). Choose
a basis of the finite free lattice. The completed coefficients are then a
product of copies of the Iwasawa algebra. At a finite level they are a
product of copies of the functions on the quotient with values in `ℚ_p`.
The same matrix acts on the lattice factor at every level.
-/

noncomputable section

namespace SectionConjecture.PartI

open CategoryTheory Filter Approximation Module
open scoped Topology Matrix

variable {G Γ : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ]

/-- On every open subgroup, cohomology with finite discrete `p`-primary
coefficients is finite in every degree and vanishes above a uniform bound. -/
def HasFinitePCohomology (p : ℕ) (G : Type) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] : Prop :=
  ∃ b : ℕ, ∀ (H : OpenSubgroup G) (M : TopRep.{0} ℤ H.toSubgroup),
    Standard.IsFiniteDiscreteRep M → (∃ n : ℕ, Nat.card M = p ^ n) →
      ∀ i : ℕ, Finite (continuousCohomology i M) ∧
        (b < i → Subsingleton (continuousCohomology i M))

variable {p : ℕ} [Fact p.Prime] {d : ℕ} (φ : G →ₜ* Γ)
  (A : G →* Matrix (Fin d) (Fin d) ℤ_[p]) (U : OpenNormalSubgroup Γ)

/-- Specialization of continuous cohomology with a finite free twist in
draft §5, Lemma 5.2. The target carries the same twist extended to `ℚ_p`. -/
def twistedSpecialization (i : ℕ) :=
  cohomologySpecialization (twistMap A (specialize p φ U))
    (twistMap_equivariant A (specialize p φ U) (specialize_equivariant p φ U)) i

/-- Finite-level cohomology modulo the rational span of the specialized classes. -/
abbrev ApproximationQuotient (i : ℕ) :=
  CohomologySpecializationQuotient (twistMap A (specialize p φ U))
    (twistMap_equivariant A (specialize p φ U) (specialize_equivariant p φ U)) i

/-- Open subgroups inherit bounded finite cohomology: an open subgroup of an open subgroup
`H` of `G` is an open subgroup of `G`, with the same cohomology. Used in draft §5, Lemma 5.2
(`lem:approx`, splitglobal.tex l.209) to pass to the preimage of `P`. -/
theorem HasFinitePCohomology.of_isOpen {p : ℕ} (hG : HasFinitePCohomology p G) {H : Subgroup G}
    (hH : IsOpen (H : Set G)) : HasFinitePCohomology p H := by
  obtain ⟨b, hb⟩ := hG
  refine ⟨b, fun K M hM hcard i ↦ ?_⟩
  have hmem (y : K.toSubgroup.map H.subtype) : (y : G) ∈ H :=
    Subgroup.map_subtype_le K.toSubgroup y.2
  have hmem' (y : K.toSubgroup.map H.subtype) : (⟨y, hmem y⟩ : H) ∈ K.toSubgroup := by
    obtain ⟨x, hx, hxy⟩ := y.2
    have : x = ⟨y, hmem y⟩ := Subtype.ext hxy
    exact this ▸ hx
  let K' : OpenSubgroup G :=
    { toSubgroup := K.toSubgroup.map H.subtype
      isOpen' := hH.isOpenEmbedding_subtypeVal.isOpenMap _ K.isOpen }
  let f : K'.toSubgroup →ₜ* K.toSubgroup :=
    { toFun := fun y ↦ ⟨⟨y, hmem y⟩, hmem' y⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      continuous_toFun := by fun_prop }
  let g : K.toSubgroup →ₜ* K'.toSubgroup :=
    { toFun := fun x ↦ ⟨((x : H) : G), Subgroup.mem_map_of_mem _ x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      continuous_toFun := by fun_prop }
  let M' := TopRep.res (f : K'.toSubgroup →* K.toSubgroup) M
  have hM' : Standard.IsFiniteDiscreteRep M' :=
    ⟨hM.finite, hM.discrete, hM.continuous_action.comp
      ((f.continuous.comp continuous_fst).prodMk continuous_snd)⟩
  obtain ⟨h1, h2⟩ := hb K' M' hM' hcard i
  let α := ContinuousCohomology.map f (𝟙 M') i
  let β := ContinuousCohomology.map (X := M') (Y := M) g (𝟙 M) i
  have hαβ : α ≫ β = 𝟙 _ := by
    change ContinuousCohomology.map f (𝟙 M') i ≫
      ContinuousCohomology.map (X := M') (Y := M) g (𝟙 M) i = _
    refine (ContinuousCohomology.map_comp (X := M) (Y := M') (Z := M) f g (𝟙 M') (𝟙 M)
      i).symm.trans ?_
    rw [CategoryTheory.Functor.map_id]
    erw [Category.id_comp]
    exact ContinuousCohomology.map_id M i
  have hinj : Function.Injective α.hom := Function.LeftInverse.injective (g := β.hom) fun x ↦ by
    have := congrArg (fun φ ↦ φ.hom x) hαβ
    simpa using this
  exact ⟨Finite.of_injective _ hinj, fun hi ↦ by have := h2 hi; exact hinj.subsingleton⟩

/-- Bounded finite cohomology of `G` itself, the case of the open subgroup `G`. -/
theorem HasFinitePCohomology.exists_bound {p : ℕ} (hG : HasFinitePCohomology p G) :
    ∃ b : ℕ, ∀ M : TopRep.{0} ℤ G, Standard.IsFiniteDiscreteRep M →
      (∃ n : ℕ, Nat.card M = p ^ n) → ∀ i : ℕ, Finite (continuousCohomology i M) ∧
        (b < i → Subsingleton (continuousCohomology i M)) := by
  obtain ⟨b, hb⟩ := hG
  refine ⟨b, fun M hM hcard i ↦ ?_⟩
  let T : OpenSubgroup G := ⊤
  let f : T.toSubgroup →ₜ* G :=
    { toFun := fun y ↦ y
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      continuous_toFun := continuous_subtype_val }
  let g : G →ₜ* T.toSubgroup :=
    { toFun := fun x ↦ ⟨x, trivial⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      continuous_toFun := continuous_id.subtype_mk _ }
  let M' := TopRep.res (f : T.toSubgroup →* G) M
  have hM' : Standard.IsFiniteDiscreteRep M' :=
    ⟨hM.finite, hM.discrete, hM.continuous_action.comp
      ((f.continuous.comp continuous_fst).prodMk continuous_snd)⟩
  obtain ⟨h1, h2⟩ := hb T M' hM' hcard i
  let α := ContinuousCohomology.map f (𝟙 M') i
  let β := ContinuousCohomology.map (X := M') (Y := M) g (𝟙 M) i
  have hαβ : α ≫ β = 𝟙 _ := by
    change ContinuousCohomology.map f (𝟙 M') i ≫
      ContinuousCohomology.map (X := M') (Y := M) g (𝟙 M) i = _
    refine (ContinuousCohomology.map_comp (X := M) (Y := M') (Z := M) f g (𝟙 M') (𝟙 M)
      i).symm.trans ?_
    rw [CategoryTheory.Functor.map_id]
    erw [Category.id_comp]
    exact ContinuousCohomology.map_id M i
  have hinj : Function.Injective α.hom := Function.LeftInverse.injective (g := β.hom) fun x ↦ by
    have := congrArg (fun φ ↦ φ.hom x) hαβ
    simpa using this
  exact ⟨Finite.of_injective _ hinj, fun hi ↦ by have := h2 hi; exact hinj.subsingleton⟩

/-- Left multiplication of columns by a matrix over the completed group algebra, after
specialization to the rational group algebra of a finite quotient. -/
noncomputable def levelMatrixMap (N : OpenNormalSubgroup Γ) {m n : ℕ}
    (B : Matrix (Fin m) (Fin n) (TauCeti.completedGroupAlgebra ℤ_[p] Γ)) :
    (Fin n → MonoidAlgebra ℚ_[p] (Γ ⧸ N.toSubgroup)) →ₗ[ℚ_[p]]
      (Fin m → MonoidAlgebra ℚ_[p] (Γ ⧸ N.toSubgroup)) :=
  Matrix.mulVecBilin (MonoidAlgebra ℚ_[p] (Γ ⧸ N.toSubgroup)) ℚ_[p]
    (B.map (uniformRankSpecialization (p := p) N))

open scoped BoundedModel in
/-- The specialized matrix with columns `Cⱼ` acts as the combination `BoundedModel.lin C`. -/
theorem levelMatrixMap_of (N : OpenNormalSubgroup Γ) {m n : ℕ}
    (C : Fin n → C(Fin m, TauCeti.completedGroupAlgebra ℤ_[p] Γ))
    (w : Fin n → MonoidAlgebra ℚ_[p] (Γ ⧸ N.toSubgroup)) :
    levelMatrixMap N (Matrix.of fun k j ↦ C j k) w = BoundedModel.lin C w := by
  funext k
  rw [levelMatrixMap, Matrix.mulVecBilin_apply, BoundedModel.lin_apply]
  rfl

/-- The middle cohomology of `Rᵃ → Rᵇ → Rᶜ`, given by left multiplication by `B` and `C` on
columns over `R = ℤ_p[[Γ]]`, after specialization to `ℚ_p[Γ/N]`. -/
abbrev LevelModelCohomology (N : OpenNormalSubgroup Γ) {a b c : ℕ}
    (B : Matrix (Fin b) (Fin a) (TauCeti.completedGroupAlgebra ℤ_[p] Γ))
    (C : Matrix (Fin c) (Fin b) (TauCeti.completedGroupAlgebra ℤ_[p] Γ)) :=
  LinearMap.ker (levelMatrixMap N C) ⧸
    (LinearMap.range (levelMatrixMap N B)).comap (LinearMap.ker (levelMatrixMap N C)).subtype

open BoundedModel in
/-- The construction behind `exists_boundedFreeModel` (draft §5, Lemma 5.2, splitglobal.tex
l.219–251). The twisted cochains are a complex of natural operators (`cochainOp`) with finitely
many classes modulo `𝔪` in every degree and none in high degrees. So they have a finite free
model `Rᵃ → Rᵇ → Rᶜ` around degree `i` for all good coefficients (`hasModel_cochainOp`), which
stays a model for `ℚ_p[Γ/N]` through the lattice `ℤ_p[Γ/N]` (`HasModel.levQ`). The cocycle
`e'(w)` of a cycle `w` of the model then gives the isomorphism, and specialization commutes
with it. -/
theorem exists_boundedFreeModel_aux [CompactSpace G] [T2Space G]
    (hG : HasFinitePCohomology p G) (hA : Continuous A) (hΓ : IsUniform p Γ) (i : ℕ) :
    ∃ (a b c : ℕ) (B : Matrix (Fin b) (Fin a) (TauCeti.completedGroupAlgebra ℤ_[p] Γ))
      (C : Matrix (Fin c) (Fin b) (TauCeti.completedGroupAlgebra ℤ_[p] Γ)), C * B = 0 ∧
      ∀ N : OpenNormalSubgroup Γ, ∃ θ : continuousCohomology i
          (twist ((algebraMap ℤ_[p] ℚ_[p]).mapMatrix.toMonoidHom.comp A) (finiteLevel p φ N))
            ≃ₗ[ℚ_[p]] LevelModelCohomology N B C,
        ∀ (z : Fin b → TauCeti.completedGroupAlgebra ℤ_[p] Γ)
          (y : LinearMap.ker (levelMatrixMap N C)), C *ᵥ z = 0 →
          (y : Fin b → MonoidAlgebra ℚ_[p] (Γ ⧸ N.toSubgroup)) =
            (fun k ↦ uniformRankSpecialization N (z k)) →
          θ.symm (Submodule.Quotient.mk y) ∈
            Submodule.span ℚ_[p] (Set.range (twistedSpecialization φ A N i)) := by
  classical
  obtain ⟨b₀, hb₀⟩ := hG.exists_bound
  have hc := continuous_coefMat (p := p) φ A hA
  have hK := hb₀ (actRep (coefMat φ A) (Kp p Γ) hc) (isFiniteDiscreteRep_actRep _ hc)
    ⟨d, card_actRep _ hc⟩
  obtain ⟨U, hU⟩ := Standard.exists_uniformPower p Γ hΓ
  have hUc : ∀ V : OpenNormalSubgroup Γ, ∃ j, ∀ j' ≥ j, U j' ≤ V := by
    intro V
    obtain ⟨j, hj⟩ := Standard.exists_powerSubgroup_le hΓ.1.1 V
    refine ⟨j, fun j' hj' ↦ ?_⟩
    change (U j').toSubgroup ≤ V.toSubgroup
    rw [hU j']
    refine le_trans (Subgroup.topologicalClosure_mono (Subgroup.closure_mono ?_)) hj
    rintro _ ⟨x, rfl⟩
    exact ⟨x ^ p ^ (j' - j), by rw [← pow_mul, ← pow_add, Nat.sub_add_cancel hj']⟩
  obtain ⟨a, b, r, Bv, Cv, e, e', hcx, hz, hN⟩ :=
    (hasModel_cochainOp (coefMat φ A) hc (hasSimple_residue hΓ.1.1) (isGood_self (p := p) U hUc)
      (fun m ↦ (hK m).1) (fun m hm ↦ (hK m).2 hm) i).levQ
  refine ⟨a, b, r, Matrix.of fun k j ↦ Bv j k, Matrix.of fun k j ↦ Cv j k, ?_, fun N ↦ ?_⟩
  · refine Matrix.ext fun k l ↦ ?_
    have h := hcx (TauCeti.completedGroupAlgebra ℤ_[p] Γ)
      (glue 0 (⟨Pi.single l 1, continuous_of_discreteTopology⟩ :
        C(Fin a, TauCeti.completedGroupAlgebra ℤ_[p] Γ)))
    rw [cone_app, map_zero, zero_add, cone_app, glue_eq_zero_iff] at h
    have h2 := DFunLike.congr_fun h.2 k
    rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Eq.trans ?_ h2
    rw [lin_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change Cv j k * Bv l j = Cv j k • (lin Bv (Pi.single l 1)) j
    rw [lin_single, smul_eq_mul, smul_eq_mul, mul_one]
  have hY := continuous_levRep N φ A hA
  let toC : (Fin b → LevQ p N) → C(Fin b, LevQ p N) := fun w ↦
    ⟨w, continuous_of_discreteTopology⟩
  have hker0 (w : LinearMap.ker (levelMatrixMap N (Matrix.of fun k j ↦ Cv j k))) :
      lin Cv (w : Fin b → LevQ p N) = 0 := by
    have h := w.2
    rw [LinearMap.mem_ker, levelMatrixMap_of] at h
    exact ContinuousMap.ext fun k ↦ congrFun h k
  let Ψc (w : LinearMap.ker (levelMatrixMap N (Matrix.of fun k j ↦ Cv j k))) :
      cocyclesF (levRep N φ A) i :=
    cocycleQ N φ A hA (lin e' (w : Fin b → LevQ p N)) (hz _ (toC w) (hker0 w))
  have hΨc_add (w w') : Ψc (w + w') = Ψc w + Ψc w' := by
    refine Subtype.ext (ContinuousMap.ext fun s ↦ ?_)
    change kap N (curryC (lin e' (↑(w + w') : Fin b → LevQ p N)) s) =
      kap N (curryC (lin e' (w : Fin b → LevQ p N)) s) +
        kap N (curryC (lin e' (w' : Fin b → LevQ p N)) s)
    rw [← map_add]
    congr 1
    funext k
    change lin e' (↑(w + w') : Fin b → LevQ p N) (s, k) =
      lin e' (w : Fin b → LevQ p N) (s, k) + lin e' (w' : Fin b → LevQ p N) (s, k)
    rw [Submodule.coe_add, lin_add]
    rfl
  have hΨc_smul (t : ℚ_[p]) (w) : Ψc (t • w) = t • Ψc w := by
    refine Subtype.ext (ContinuousMap.ext fun s ↦ ?_)
    change kap N (curryC (lin e' (↑(t • w) : Fin b → LevQ p N)) s) =
      t • kap N (curryC (lin e' (w : Fin b → LevQ p N)) s)
    rw [← kap_smul]
    congr 1
    funext k
    change ∑ j, e' j (s, k) • (t • (w : Fin b → LevQ p N) j) =
      t • ∑ j, e' j (s, k) • (w : Fin b → LevQ p N) j
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ smul_comm_levQ N _ _ _
  let Ψ : LinearMap.ker (levelMatrixMap N (Matrix.of fun k j ↦ Cv j k)) →ₗ[ℚ_[p]]
      continuousCohomology i (levRep N φ A) :=
    { toFun w := cocycleClass hY i (Ψc w)
      map_add' w w' := by rw [hΨc_add, map_add]
      map_smul' t w := by rw [hΨc_smul, map_smul]; rfl }
  have hΨ (w) : Ψ w = cocycleClass hY i (Ψc w) := rfl
  have hsurj : Function.Surjective Ψ := by
    intro ξ
    obtain ⟨h, rfl⟩ := cocycleClass_surjective hY i ξ
    obtain ⟨x, hx, rfl⟩ := exists_cocycleQ_eq N φ A hA h
    obtain ⟨y, hy⟩ := (hN N).2 x hx
    rw [← glue_parts y, cone_app] at hy
    have h1 := congrArg fstPart hy
    have h2 := congrArg sndPart hy
    simp only [fstPart_glue, sndPart_glue] at h1 h2
    have hw : (⇑(sndPart y) : Fin b → LevQ p N) ∈
        LinearMap.ker (levelMatrixMap N (Matrix.of fun k j ↦ Cv j k)) := by
      rw [LinearMap.mem_ker, levelMatrixMap_of, h2]
      rfl
    refine ⟨⟨_, hw⟩, ?_⟩
    rw [hΨ, ← sub_eq_zero, ← map_sub]
    have hxx : (cochainOp (coefMat φ A) (continuous_coefMat φ A hA) (i + 2)).app _
        (lin e' ⇑(sndPart y) - x) = 0 := by
      rw [map_sub, hz _ (sndPart y) h2, hx, sub_zero]
    change cocycleClass hY i (cocycleQ N φ A hA (lin e' ⇑(sndPart y)) _ - cocycleQ N φ A hA x hx)
      = 0
    rw [← cocycleQ_sub N φ A hA _ _ _ hx hxx, cocycleClass_cocycleQ_eq_zero_iff]
    exact ⟨-fstPart y, by rw [map_neg, ← h1]; abel⟩
  have hker : LinearMap.ker Ψ = (LinearMap.range (levelMatrixMap N
      (Matrix.of fun k j ↦ Bv j k))).comap
        (LinearMap.ker (levelMatrixMap N (Matrix.of fun k j ↦ Cv j k))).subtype := by
    ext w
    rw [LinearMap.mem_ker, Submodule.mem_comap, LinearMap.mem_range, hΨ]
    change cocycleClass hY i (cocycleQ N φ A hA (lin e' (w : Fin b → LevQ p N)) _) = 0 ↔ _
    rw [cocycleClass_cocycleQ_eq_zero_iff]
    constructor
    · rintro ⟨f, hf⟩
      obtain ⟨u, hu⟩ := (hN N).1 (glue (-f) (toC w)) (by
        rw [cone_app, glue_eq_zero_iff, map_neg, hf]
        exact ⟨neg_add_cancel _, hker0 w⟩)
      refine ⟨sndPart u, ?_⟩
      rw [← glue_parts u, cone_app] at hu
      have h3 := congrArg sndPart hu
      simp only [sndPart_glue] at h3
      rw [levelMatrixMap_of, h3]
      rfl
    · rintro ⟨u, hu⟩
      let uC : C(Fin a, LevQ p N) := ⟨u, continuous_of_discreteTopology⟩
      have h := hcx _ (glue 0 uC)
      rw [cone_app, map_zero, zero_add, cone_app, glue_eq_zero_iff] at h
      have hw : ⇑(lin Bv ⇑uC) = (w : Fin b → LevQ p N) := by
        rw [← levelMatrixMap_of]
        exact hu
      refine ⟨-(lin e ⇑uC), ?_⟩
      rw [map_neg, neg_eq_iff_add_eq_zero]
      have h4 := h.1
      rw [hw] at h4
      exact h4
  let θ := ((Submodule.quotEquivOfEq _ _ hker.symm).trans
    (Ψ.quotKerEquivOfSurjective hsurj)).symm
  refine ⟨θ, fun z y hz0 hy ↦ ?_⟩
  have hθ : θ.symm (Submodule.Quotient.mk y) = Ψ y := by
    simp only [θ, LinearEquiv.symm_symm, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
      LinearMap.quotKerEquivOfSurjective_apply_mk]
  rw [hθ, hΨ]
  let zC : C(Fin b, TauCeti.completedGroupAlgebra ℤ_[p] Γ) :=
    ⟨z, continuous_of_discreteTopology⟩
  have hCz : lin Cv ⇑zC = 0 := ContinuousMap.ext fun k ↦ congrFun hz0 k
  have hxz := hz _ zC hCz
  have hx' : (cochainOp (coefMat φ A) (continuous_coefMat φ A hA) (i + 2)).app _
      (post (specL N) (lin e' ⇑zC)) = 0 := by
    rw [NatOp.app_post, hxz]
    exact ContinuousMap.ext fun _ ↦ map_zero (specL N)
  have hyz : lin e' (y : Fin b → LevQ p N) = post (specL N) (lin e' ⇑zC) := by
    rw [post_lin]
    exact congrArg (lin e') hy
  have he : Ψc y = cocycleQ N φ A hA (post (specL N) (lin e' ⇑zC)) hx' :=
    Subtype.ext (ContinuousMap.ext fun s ↦ by
      exact congrArg (fun x : C(Xsp G d (i + 2), LevQ p N) ↦ kap N (curryC x s)) hyz)
  rw [he, ← cohomologySpecialization_cocycleZ N φ A hA (lin e' ⇑zC) hxz hx']
  exact Submodule.subset_span ⟨_, rfl⟩

/-- Draft §5, Lemma 5.2 (`lem:approx`, splitglobal.tex l.219–251): the bounded finite free
model. For a profinite group `G` with bounded finite `p`-primary cohomology acting through
`φ` on the Iwasawa algebra `R = ℤ_p[[Γ]]` of a uniform group `Γ`, the continuous cochains
with coefficients in `R ⊗ V` are homotopy equivalent, as complexes of right `R`-modules, to a
bounded complex of finite free right `R`-modules. This survives completed change of scalars
to `ℤ_p[Γ/N]` and rationalization. Around degree `i` the model is `Rᵃ → Rᵇ → Rᶜ`, left
multiplication by `B` and `C` on columns. So at every finite level the cohomology is that of
the specialized model, and a cycle `z` of the model specializes to the image of an integral
class: its class lies in the rational span of the specialized integral classes. -/
theorem exists_boundedFreeModel [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]
    (hG : HasFinitePCohomology p G) (hA : Continuous A) (hΓ : IsUniform p Γ) (i : ℕ) :
    ∃ (a b c : ℕ) (B : Matrix (Fin b) (Fin a) (TauCeti.completedGroupAlgebra ℤ_[p] Γ))
      (C : Matrix (Fin c) (Fin b) (TauCeti.completedGroupAlgebra ℤ_[p] Γ)), C * B = 0 ∧
      ∀ N : OpenNormalSubgroup Γ, ∃ θ : continuousCohomology i
          (twist ((algebraMap ℤ_[p] ℚ_[p]).mapMatrix.toMonoidHom.comp A) (finiteLevel p φ N))
            ≃ₗ[ℚ_[p]] LevelModelCohomology N B C,
        ∀ (z : Fin b → TauCeti.completedGroupAlgebra ℤ_[p] Γ)
          (y : LinearMap.ker (levelMatrixMap N C)), C *ᵥ z = 0 →
          (y : Fin b → MonoidAlgebra ℚ_[p] (Γ ⧸ N.toSubgroup)) =
            (fun k ↦ uniformRankSpecialization N (z k)) →
          θ.symm (Submodule.Quotient.mk y) ∈
            Submodule.span ℚ_[p] (Set.range (twistedSpecialization φ A N i)) :=
  exists_boundedFreeModel_aux φ A hG hA hΓ i

/-- Draft §5, Lemma 5.2 (`lem:approx`, splitglobal.tex l.209–216): Shapiro's lemma for a
profinite group `G` acting on `V` through a continuous `A`. Put `U = φ⁻¹(P)`. Since `P` is
normal, `U` is the stabilizer of every coset `γP`. Over each `G`-orbit on `Γ/P` the
coefficients are induced from `U` acting on the fibre over one coset `γP`. Identify that
fibre with `P` by `x ↦ γ⁻¹x`: then `U` acts through `u ↦ γ⁻¹ φ(u) γ`, and `V` keeps its
restricted action. This holds for `ℤ_p[[Γ]]` and for
`ℚ_p[Γ/L]` with `L ≤ P`, compatibly with specialization. So the quotient of `H^i` by the
specialized integral classes is the product over the orbits of the quotients for `U`.
This needs further decomposition. -/
theorem exists_approximationQuotient_equiv_pi [CompactSpace G] [TotallyDisconnectedSpace G]
    [T2Space G] (hA : Continuous A) (P : OpenNormalSubgroup Γ) [CompactSpace P.toSubgroup] :
    ∃ (m : ℕ) (ψ : Fin m → (P.toSubgroup.comap φ.toMonoidHom →ₜ* P.toSubgroup)),
      ∀ (M : OpenNormalSubgroup P.toSubgroup) (L : OpenNormalSubgroup Γ),
        L.toSubgroup = M.toSubgroup.map P.toSubgroup.subtype → ∀ i : ℕ,
        Nonempty (ApproximationQuotient φ A L i ≃ₗ[ℚ_[p]]
          ∀ k, ApproximationQuotient (ψ k) (A.comp (P.toSubgroup.comap φ.toMonoidHom).subtype)
            M i) :=
  exists_specializationQuotient_equiv_pi φ A P

section Model

open Module

variable {a b c r i : ℕ} {B : Matrix (Fin b) (Fin a) (TauCeti.completedGroupAlgebra ℤ_[p] Γ)}
  {C : Matrix (Fin c) (Fin b) (TauCeti.completedGroupAlgebra ℤ_[p] Γ)}

omit [IsTopologicalGroup Γ] [CompactSpace Γ] in
private theorem span_range_uniformRankSpecialization (N : OpenNormalSubgroup Γ) :
    Submodule.span ℚ_[p] (Set.range (uniformRankSpecialization (p := p) N)) = ⊤ := by
  refine Submodule.eq_top_iff'.mpr fun x ↦ ?_
  induction x using MonoidAlgebra.induction_linear with
  | zero => exact Submodule.zero_mem _
  | add x y hx hy => exact Submodule.add_mem _ hx hy
  | single q t =>
    obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective q
    have h : uniformRankSpecialization (p := p) N (TauCeti.completedGroupAlgebra.of ℤ_[p] Γ γ) =
        MonoidAlgebra.single (γ : Γ ⧸ N.toSubgroup) 1 := by
      simp [uniformRankSpecialization]
    have : MonoidAlgebra.single (γ : Γ ⧸ N.toSubgroup) t =
        t • MonoidAlgebra.single (γ : Γ ⧸ N.toSubgroup) (1 : ℚ_[p]) := by
      simp
    rw [this, ← h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

omit [IsTopologicalGroup Γ] [CompactSpace Γ] in
private theorem levelMatrixMap_mul (N : OpenNormalSubgroup Γ) {m n k : ℕ}
    (X : Matrix (Fin m) (Fin n) (TauCeti.completedGroupAlgebra ℤ_[p] Γ))
    (Y : Matrix (Fin n) (Fin k) (TauCeti.completedGroupAlgebra ℤ_[p] Γ)) (v) :
    levelMatrixMap N X (levelMatrixMap N Y v) = levelMatrixMap N (X * Y) v := by
  simp [levelMatrixMap, Matrix.mulVec_mulVec, Matrix.map_mul]

/-- The finite-level bound in draft §5, Lemma 5.2 (splitglobal.tex l.275–283): the cycles
of the model with integral columns `Z` specialize into the rational span of the integral
classes, together with their group-ring multiples by the right module structure. -/
private theorem finrank_approximationQuotient_add_le (N : OpenNormalSubgroup Γ)
    (θ : continuousCohomology i
          (twist ((algebraMap ℤ_[p] ℚ_[p]).mapMatrix.toMonoidHom.comp A) (finiteLevel p φ N))
            ≃ₗ[ℚ_[p]] LevelModelCohomology N B C)
    (hθ : ∀ (z : Fin b → TauCeti.completedGroupAlgebra ℤ_[p] Γ)
          (y : LinearMap.ker (levelMatrixMap N C)), C *ᵥ z = 0 →
          (y : Fin b → MonoidAlgebra ℚ_[p] (Γ ⧸ N.toSubgroup)) =
            (fun k ↦ uniformRankSpecialization N (z k)) →
          θ.symm (Submodule.Quotient.mk y) ∈
            Submodule.span ℚ_[p] (Set.range (twistedSpecialization φ A N i)))
    (Z : Matrix (Fin b) (Fin r) (TauCeti.completedGroupAlgebra ℤ_[p] Γ)) (hZ : C * Z = 0) :
    FiniteDimensional ℚ_[p] (ApproximationQuotient φ A N i) ∧
      finrank ℚ_[p] (ApproximationQuotient φ A N i) +
        finrank ℚ_[p] (LinearMap.range (levelMatrixMap N Z)) ≤
        finrank ℚ_[p] (LinearMap.ker (levelMatrixMap N C)) := by
  have : Finite (Γ ⧸ N.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ N.isOpen
  have : FiniteDimensional ℚ_[p] (MonoidAlgebra ℚ_[p] (Γ ⧸ N.toSubgroup)) :=
    Module.Finite.of_basis (MonoidAlgebra.basis _ _)
  set K := LinearMap.ker (levelMatrixMap N C)
  set B'' := (LinearMap.range (levelMatrixMap N B)).comap K.subtype
  set W := Submodule.span ℚ_[p] (Set.range (twistedSpecialization φ A N i))
  have hfin : FiniteDimensional ℚ_[p] (continuousCohomology i
      (twist ((algebraMap ℤ_[p] ℚ_[p]).mapMatrix.toMonoidHom.comp A) (finiteLevel p φ N))) :=
    LinearEquiv.finiteDimensional θ.symm
  refine ⟨inferInstance, ?_⟩
  have hle : LinearMap.range (levelMatrixMap N Z) ≤ K := by
    rintro _ ⟨v, rfl⟩
    change levelMatrixMap N C (levelMatrixMap N Z v) = 0
    rw [levelMatrixMap_mul, hZ]
    simp [levelMatrixMap]
  let g : (Fin r → MonoidAlgebra ℚ_[p] (Γ ⧸ N.toSubgroup)) →ₗ[ℚ_[p]] K :=
    (levelMatrixMap N Z).codRestrict K fun v ↦ hle ⟨v, rfl⟩
  let Φ : K →ₗ[ℚ_[p]] continuousCohomology i
      (twist ((algebraMap ℤ_[p] ℚ_[p]).mapMatrix.toMonoidHom.comp A) (finiteLevel p φ N)) :=
    θ.symm.toLinearMap ∘ₗ B''.mkQ
  have hgen (l : Fin r) (t : TauCeti.completedGroupAlgebra ℤ_[p] Γ) :
      Φ (g (Pi.single l (uniformRankSpecialization N t))) ∈ W := by
    refine hθ (fun k ↦ Z k l * t) _ ?_ ?_
    · funext k'
      have := congr_fun (congr_fun hZ k') l
      simp only [Matrix.mul_apply, Matrix.zero_apply] at this
      simp [Matrix.mulVec, dotProduct, ← mul_assoc, ← Finset.sum_mul, this]
    · funext k
      simp [g, levelMatrixMap, Matrix.mulVec_single]
  have hall (v : Fin r → MonoidAlgebra ℚ_[p] (Γ ⧸ N.toSubgroup)) : Φ (g v) ∈ W := by
    rw [← Finset.univ_sum_single v, map_sum, map_sum]
    refine Submodule.sum_mem _ fun l _ ↦ ?_
    have hs : ∀ s ∈ Submodule.span ℚ_[p] (Set.range (uniformRankSpecialization (p := p) N)),
        Φ (g (Pi.single l s)) ∈ W := by
      intro s hs
      induction hs using Submodule.span_induction with
      | mem x hx => obtain ⟨t, rfl⟩ := hx; exact hgen l t
      | zero => rw [Pi.single_zero, map_zero, map_zero]; exact W.zero_mem
      | add x y _ _ hx hy => rw [Pi.single_add, map_add, map_add]; exact W.add_mem hx hy
      | smul s x _ hx =>
        have : (Pi.single l (s • x) : Fin r → MonoidAlgebra ℚ_[p] (Γ ⧸ N.toSubgroup)) =
            s • Pi.single l x := by
          ext k; by_cases h : k = l <;> simp [h]
        rw [this, map_smul, map_smul]; exact W.smul_mem s hx
    exact hs _ (by rw [span_range_uniformRankSpecialization]; trivial)
  set Z'' := (LinearMap.range (levelMatrixMap N Z)).comap K.subtype
  have hZW : Z''.map Φ ≤ W := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨v, hv⟩ := hy
    have : y = g v := Subtype.ext hv.symm
    rw [this]
    exact hall v
  have hkerΦ : LinearMap.ker Φ = B'' := by
    ext x
    rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.map_eq_zero_iff, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  have h1 : finrank ℚ_[p] (ApproximationQuotient φ A N i) + finrank ℚ_[p] W =
      finrank ℚ_[p] (LevelModelCohomology N B C) := by
    rw [← θ.finrank_eq]; exact Submodule.finrank_quotient_add_finrank W
  have h2 : finrank ℚ_[p] (LevelModelCohomology N B C) + finrank ℚ_[p] B'' =
      finrank ℚ_[p] K := Submodule.finrank_quotient_add_finrank B''
  have h3 := LinearMap.finrank_range_add_finrank_ker (K := ℚ_[p]) (V := Z'') (Φ.domRestrict Z'')
  have h4 : finrank ℚ_[p] (LinearMap.range (Φ.domRestrict Z'')) ≤ finrank ℚ_[p] W := by
    rw [LinearMap.range_domRestrict]
    exact Submodule.finrank_mono hZW
  have h5 : finrank ℚ_[p] (LinearMap.ker (Φ.domRestrict Z'')) ≤ finrank ℚ_[p] B'' := by
    let f : LinearMap.ker (Φ.domRestrict Z'') →ₗ[ℚ_[p]] LinearMap.ker Φ :=
      LinearMap.codRestrict (LinearMap.ker Φ)
        (Z''.subtype ∘ₗ (LinearMap.ker (Φ.domRestrict Z'')).subtype)
        fun x ↦ LinearMap.mem_ker.mp x.2
    have hf : Function.Injective f := fun x y h ↦
      Subtype.ext (Subtype.ext (congrArg (fun z : LinearMap.ker Φ ↦ (z : K)) h))
    rw [← hkerΦ]
    exact LinearMap.finrank_le_finrank_of_injective hf
  have h6 : finrank ℚ_[p] Z'' = finrank ℚ_[p] (LinearMap.range (levelMatrixMap N Z)) :=
    (Submodule.comapSubtypeEquivOfLe hle).finrank_eq
  omega

end Model

/-- Draft §5, Lemma 5.2 (`lem:approx`, splitglobal.tex l.219–283) for a homomorphism into a
uniform group `Γ` with its levels `Γ^{p^j}`: the bounded finite free model and the two rank
limits. The `D`-rank of the outgoing differential plus the dimension of the `D`-cycles is the
number of columns, and integral cycles with a common denominator span the `D`-cycles. -/
theorem tendsto_approximation_codimension_of_uniform [CompactSpace G]
    [TotallyDisconnectedSpace G] [T2Space G]
    (hG : HasFinitePCohomology p G) (hA : Continuous A) (hΓ : IsUniform p Γ)
    (M : ℕ → OpenNormalSubgroup Γ) (hM : ∀ j, (M j).toSubgroup = powerSubgroup Γ (p ^ j))
    (i : ℕ) :
    (∀ j, FiniteDimensional ℚ_[p] (ApproximationQuotient φ A (M j) i)) ∧
      Tendsto (fun j ↦ (finrank ℚ_[p] (ApproximationQuotient φ A (M j) i) : ℝ) /
        Nat.card (Γ ⧸ (M j).toSubgroup)) atTop (𝓝 0) := by
  obtain ⟨a, b, c, B, C, -, hmodel⟩ := exists_boundedFreeModel φ A hG hA hΓ i
  obtain ⟨hnoeth, hnoeth', hdom⟩ := Standard.uniform_iwasawa_noetherian_domain p Γ hΓ
  obtain ⟨D, _, e, he, hfrac⟩ :=
    Standard.exists_divisionRing_rightFractions (TauCeti.completedGroupAlgebra ℤ_[p] Γ)
  let L := Matrix.mulVecBilin D Dᵐᵒᵖ (C.map e)
  obtain ⟨v, hv⟩ := exists_surjective_coordinate_projection (LinearMap.ker L)
  obtain ⟨β, Z, hβ, hCZ, hZ⟩ := exists_projected_kernel e he hfrac C v hv
  have key (j : ℕ) := fun N ↦ (hmodel N).elim fun θ hθ ↦
    finrank_approximationQuotient_add_le φ A N θ hθ Z hCZ
  have hcard (j : ℕ) : 0 < Nat.card (Γ ⧸ (M j).toSubgroup) := by
    have := Subgroup.quotient_finite_of_isOpen _ (M j).isOpen
    exact Nat.card_pos
  refine ⟨fun j ↦ (key j (M j)).1, ?_⟩
  have hbound (j : ℕ) : finrank ℚ_[p] (ApproximationQuotient φ A (M j) i) +
      uniformQuotientMatrixRank (M j) C + finrank Dᵐᵒᵖ (LinearMap.ker L) *
        uniformQuotientScalarRank (M j) β ≤ b * Nat.card (Γ ⧸ (M j).toSubgroup) := by
    have : Finite (Γ ⧸ (M j).toSubgroup) := Subgroup.quotient_finite_of_isOpen _ (M j).isOpen
    have : Fintype (Γ ⧸ (M j).toSubgroup) := Fintype.ofFinite _
    have : FiniteDimensional ℚ_[p] (MonoidAlgebra ℚ_[p] (Γ ⧸ (M j).toSubgroup)) :=
      Module.Finite.of_basis (MonoidAlgebra.basis _ _)
    have h1 := (key j (M j)).2
    have h2 := LinearMap.finrank_range_add_finrank_ker (levelMatrixMap (M j) C)
    have h3 : finrank ℚ_[p] (Fin b → MonoidAlgebra ℚ_[p] (Γ ⧸ (M j).toSubgroup)) =
        b * Nat.card (Γ ⧸ (M j).toSubgroup) := by
      rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, finrank_eq_card_basis (MonoidAlgebra.basis _ _), Nat.card_eq_fintype_card]
    have h4 : finrank Dᵐᵒᵖ (LinearMap.ker L) * uniformQuotientScalarRank (M j) β ≤
        finrank ℚ_[p] (LinearMap.range (levelMatrixMap (M j) Z)) := by
      refine rank_le_of_projected_mul (K := ℚ_[p]) (Z.map (uniformRankSpecialization (M j))) v 1
        (uniformRankSpecialization (M j) β) fun k l ↦ ?_
      rw [Matrix.mul_one, Matrix.map_apply, hZ k l]
      split_ifs <;> simp
    have h5 : uniformQuotientMatrixRank (M j) C =
        finrank ℚ_[p] (LinearMap.range (levelMatrixMap (M j) C)) := rfl
    omega
  have hC := tendsto_uniformQuotientMatrixRank hΓ M hM e he hfrac C
  have hβ' := tendsto_uniformQuotientScalarRank hΓ M hM β hβ
  have hnull := divisionMatrixRank_add_nullity e C
  rw [Fintype.card_fin] at hnull
  have hup : Tendsto (fun j ↦ (b : ℝ) - (uniformQuotientMatrixRank (M j) C : ℝ) /
      Nat.card (Γ ⧸ (M j).toSubgroup) - (finrank Dᵐᵒᵖ (LinearMap.ker L) : ℝ) *
        ((uniformQuotientScalarRank (M j) β : ℝ) / Nat.card (Γ ⧸ (M j).toSubgroup)))
      atTop (𝓝 0) := by
    have := ((tendsto_const_nhds (x := (b : ℝ))).sub hC).sub
      (hβ'.const_mul (finrank Dᵐᵒᵖ (LinearMap.ker L) : ℝ))
    convert this using 2
    have hb : (b : ℝ) = divisionMatrixRank e C + finrank Dᵐᵒᵖ (LinearMap.ker L) := by
      exact_mod_cast hnull.symm
    rw [hb]; ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
    (fun j ↦ by positivity) fun j ↦ ?_
  have hn : (0 : ℝ) < Nat.card (Γ ⧸ (M j).toSubgroup) := by exact_mod_cast hcard j
  have := hbound j
  rw [div_le_iff₀ hn, sub_mul, sub_mul, div_mul_cancel₀ _ hn.ne', mul_assoc,
    div_mul_cancel₀ _ hn.ne', le_sub_iff_add_le, le_sub_iff_add_le]
  exact_mod_cast (by omega : finrank ℚ_[p] (ApproximationQuotient φ A (M j) i) +
    finrank Dᵐᵒᵖ (LinearMap.ker L) * uniformQuotientScalarRank (M j) β +
      uniformQuotientMatrixRank (M j) C ≤ b * Nat.card (Γ ⧸ (M j).toSubgroup))

/-- Draft §5, Lemma 5.2 (`lem:approx`). For a continuous homomorphism
from a profinite group with bounded finite cohomology to a profinite group
with an open normal uniform subgroup `P`, the rational span of the image
of integral Iwasawa cohomology in the cohomology of the finite levels has
codimension `o([Γ : P^{p^j}])`. The finite free twist is expressed in a
basis, with `A` its action. The homomorphism `φ` can have proper image.

The proof passes by Shapiro to the preimage of `P`, constructs a bounded
finite free model, and applies the two rank limits. This lemma needs further decomposition. -/
theorem tendsto_approximation_codimension [CompactSpace G] [TotallyDisconnectedSpace G]
    [T2Space G] [TotallyDisconnectedSpace Γ] [T2Space Γ]
    (hG : HasFinitePCohomology p G) (hA : Continuous A)
    (P : OpenNormalSubgroup Γ) (hP : IsUniform p P.toSubgroup)
    (L : ℕ → OpenNormalSubgroup Γ)
    (hL : ∀ j, (L j).toSubgroup = (powerSubgroup P.toSubgroup (p ^ j)).map P.toSubgroup.subtype)
    (i : ℕ) :
    (∀ j, FiniteDimensional ℚ_[p] (ApproximationQuotient φ A (L j) i)) ∧
      Tendsto (fun j ↦ (Module.finrank ℚ_[p] (ApproximationQuotient φ A (L j) i) : ℝ) /
        Nat.card (Γ ⧸ (L j).toSubgroup)) atTop (𝓝 0) := by
  have : CompactSpace P.toSubgroup :=
    isCompact_iff_compactSpace.mp (Subgroup.isClosed_of_isOpen _ P.isOpen).isCompact
  set U := P.toSubgroup.comap φ.toMonoidHom
  have hU : IsOpen (U : Set G) := P.isOpen.preimage φ.continuous
  have : CompactSpace U :=
    isCompact_iff_compactSpace.mp (Subgroup.isClosed_of_isOpen _ hU).isCompact
  obtain ⟨m, ψ, hψ⟩ := exists_approximationQuotient_equiv_pi φ A hA P
  let M : ℕ → OpenNormalSubgroup P.toSubgroup := fun j ↦
    { toSubgroup := (L j).toSubgroup.comap P.toSubgroup.subtype
      isOpen' := (L j).isOpen.preimage continuous_subtype_val
      isNormal' := inferInstanceAs ((L j).toSubgroup.comap P.toSubgroup.subtype).Normal }
  have hM (j : ℕ) : (M j).toSubgroup = powerSubgroup P.toSubgroup (p ^ j) := by
    change (L j).toSubgroup.comap P.toSubgroup.subtype = _
    rw [hL j]
    exact Subgroup.comap_map_eq_self_of_injective P.toSubgroup.subtype_injective _
  have hLM (j : ℕ) : (L j).toSubgroup = (M j).toSubgroup.map P.toSubgroup.subtype := by
    rw [hM, hL]
  have hpiece (k : Fin m) := tendsto_approximation_codimension_of_uniform (ψ k)
    (A.comp U.subtype) (hG.of_isOpen hU) (hA.comp continuous_subtype_val) hP M hM i
  have e (j : ℕ) := (hψ (M j) (L j) (hLM j) i).some
  have hfin (j : ℕ) : FiniteDimensional ℚ_[p] (ApproximationQuotient φ A (L j) i) := by
    have := fun k ↦ (hpiece k).1 j
    exact LinearEquiv.finiteDimensional (e j).symm
  refine ⟨hfin, ?_⟩
  have hsum (j : ℕ) : finrank ℚ_[p] (ApproximationQuotient φ A (L j) i) =
      ∑ k, finrank ℚ_[p] (ApproximationQuotient (ψ k) (A.comp U.subtype) (M j) i) := by
    have := fun k ↦ (hpiece k).1 j
    rw [(e j).finrank_eq, Module.finrank_pi_fintype]
  have hcard (j : ℕ) : 0 < Nat.card (P.toSubgroup ⧸ (M j).toSubgroup) := by
    have := Subgroup.quotient_finite_of_isOpen _ (M j).isOpen
    exact Nat.card_pos
  have hle (j : ℕ) : Nat.card (P.toSubgroup ⧸ (M j).toSubgroup) ≤
      Nat.card (Γ ⧸ (L j).toSubgroup) := by
    have hLP : (L j).toSubgroup ≤ P.toSubgroup := by
      rw [hLM]; exact Subgroup.map_subtype_le _
    have : Finite (Γ ⧸ P.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ P.isOpen
    have hP0 : P.toSubgroup.index ≠ 0 := Subgroup.index_ne_zero_of_finite
    have h := Subgroup.relIndex_mul_index hLP
    change (L j).toSubgroup.relIndex P.toSubgroup ≤ (L j).toSubgroup.index
    rw [← h]
    exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hP0)
  have hlim : Tendsto (fun j ↦ ∑ k, (finrank ℚ_[p]
      (ApproximationQuotient (ψ k) (A.comp U.subtype) (M j) i) : ℝ) /
        Nat.card (P.toSubgroup ⧸ (M j).toSubgroup)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun k _ ↦ (hpiece k).2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun j ↦ by positivity) fun j ↦ ?_
  rw [← Finset.sum_div, ← Nat.cast_sum, ← hsum]
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Nat.cast_pos.mpr (hcard j))
    (Nat.cast_le.mpr (hle j))

end SectionConjecture.PartI
