import SectionConjecture.AbelianVarieties.GoodReductionRetract
import SectionConjecture.AbelianVarieties.FlatTorsion
import SectionConjecture.Foundations.AbVarBridge
import SectionConjecture.Standard.SubgroupClosure
import OAI.AlgebraicGeometry.FormalGeometry.Completion.SmoothGeometricIntegrality
import OAI.AlgebraicGeometry.Picard.PoincareBundle.Epi
import OAI.AlgebraicGeometry.Quotients.FiniteDescent.Scheme
import TauCeti.AlgebraicGeometry.AbelianVariety.Product

/-!
# Good reduction of isogeny factors

Over a discrete valuation ring `O ⊆ k`, following the plan on #1231 (#2172), without the
Néron–Ogg–Shafarevich criterion:

* `hasGoodReduction_quotient`: if `A` has good reduction and `H ⊆ A` is a finite closed
  subgroup, then there is a faithfully flat homomorphism `π : A → D` with kernel `H` onto an
  abelian variety `D` with good reduction. `D` is the generic fibre of the quotient of a good
  model `𝒜` of `A` by the closure of `H` (`Standard.exists_finiteLocallyFree_closure`), formed by
  openai/math's `exists_abelian_scheme_quotient`.
* `hasGoodReduction_prod`, `hasGoodReduction_trivial`: products and the trivial abelian variety.
* `hasGoodReduction_of_comp_eq_pow`: if `t ≫ s = [N]` for `t : B → A`, `s : A → B` and `A` has
  good reduction, so does `B`: it is a retract of `A / (ker s ∩ A[N])`.
* `exists_hasGoodReduction_comp_eq_prod`: finitely many `t_i`, `s_i` combine through `∏ A_i`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open scoped MonObj CategoryTheory.Obj TauCeti.AlgebraicGeometry.AbelianVariety.Hom

namespace SectionConjecture

open OAI.AlgebraicGeometry.Quotients.FiniteDescent.AbelianQuotient.Construction
  (AbelianScheme FiniteLocallyFree)
open OAI.AlgebraicGeometry.Quotients.FiniteDescent.Scheme.Construction
  (exists_abelian_scheme_quotient)
open OAI.AlgebraicGeometry.FormalGeometry.Completion.SmoothGeometricIntegrality.Construction
  (proper_smooth_geometricallyIntegral_of_geometricallyConnected)
open OAI.AlgebraicGeometry.Quotients.FiniteDescent.RelativeFinitenessIs.Construction
open RelativeFiniteness (baseChange_isPullback)
open OAI.AlgebraicGeometry.Picard.PoincareBundle.Kernel.Scheme
open OAI.AlgebraicGeometry.Picard.PoincareBundle.Epi.Construction
  (fpqc_group_hom_descent isMonHom_pow)
open OAI.AlgebraicGeometry.AbelianScheme.IsogenyQuotient.Multiplication.Construction
  (multiplication_finite_flat multiplication_surjective)

variable {k : Type} [Field k]

/-- Under the adjunction `Over.map ⊣ Over.pullback`, the trivial morphism into a group object
corresponds to the trivial morphism. -/
theorem adjunction_homEquiv_symm_one {C D : Type*} [Category C] [Category D]
    [CartesianMonoidalCategory C] [CartesianMonoidalCategory D] {L : D ⥤ C} {F : C ⥤ D}
    (adj : L ⊣ F) [F.Monoidal] (X : D) (G : C) [GrpObj G] :
    (adj.homEquiv X G).symm 1 = 1 := by
  have h := adjunction_homEquiv_symm_mul adj X G 1 1
  rw [mul_one] at h
  exact left_eq_mul.mp h

/-- **Good reduction passes to quotients by finite subgroups.** Let `O ⊆ k` be a discrete
valuation ring, `A` an abelian variety with good reduction over `O`, and `j : H → A` a closed
immersion of group schemes with `H` finite over `k`. Then there is a homomorphism `π : A → D`
onto an abelian variety `D` with good reduction, flat, surjective and quasi-compact, whose
kernel is `H` on every test scheme. -/
theorem hasGoodReduction_quotient (O : ValuationSubring k) [IsDiscreteValuationRing O]
    {A : AbelianVariety k} (hA : (ofTC A).HasGoodReduction O) {H : Over (Spec (.of k))}
    [GrpObj H] [IsFinite H.hom] (j : H ⟶ A.toOver) [IsMonHom j]
    (hj : IsClosedImmersion j.left) :
    ∃ (D : AbelianVariety k) (π : A ⟶ D), (ofTC D).HasGoodReduction O ∧
      Flat (AbelianVariety.Hom.toOverHom π).left ∧
      Surjective (AbelianVariety.Hom.toOverHom π).left ∧
      QuasiCompact (AbelianVariety.Hom.toOverHom π).left ∧
      ∀ (T : Over (Spec (.of k))) (a : T ⟶ A.toOver),
        a ≫ AbelianVariety.Hom.toOverHom π = 1 ↔ ∃ h : T ⟶ H, h ≫ j = a := by
  obtain ⟨𝒜⟩ := hA
  let F := genericFibre O
  let g := Spec.map (CommRingCat.ofHom (algebraMap O k))
  let adj := Over.mapPullbackAdj g
  -- The closure of `H` in `𝒜`, and the quotient `𝒟 = 𝒜 / H̄`.
  let j₀ : H ⟶ (ofTC A).sch := j
  have : IsMonHom j₀ := ‹IsMonHom j›
  let j' : H ⟶ F.obj 𝒜.sch := j₀ ≫ 𝒜.generic.inv
  have : IsClosedImmersion j₀.left := hj
  have : IsIso 𝒜.generic.inv.left := inferInstanceAs (IsIso ((Over.forget _).map 𝒜.generic.inv))
  have hj' : IsClosedImmersion j'.left := by
    change IsClosedImmersion (j₀.left ≫ 𝒜.generic.inv.left)
    infer_instance
  have : IsMonHom j' := inferInstanceAs (IsMonHom (j₀ ≫ 𝒜.generic.inv))
  obtain ⟨H', _, i, e, hi, hic, hH', hie⟩ :=
    Standard.exists_finiteLocallyFree_closure O 𝒜.sch H j' hj'
  obtain ⟨𝒟, q, hq, ⟨_, _, _⟩, _, hker, -⟩ :=
    exists_abelian_scheme_quotient (Spec (.of O)) ⟨𝒜.sch⟩ H' i hic hH'
  change 𝒜.sch ⟶ 𝒟.toOver at q
  have hiq : i ≫ q = 1 := (hker H' i).mpr ⟨𝟙 _, Category.id_comp i, fun c hc => by
    have : Mono i.left := inferInstance
    have : Mono i := Over.mono_of_mono_left i
    exact (cancel_mono i).mp (hc.trans (Category.id_comp i).symm)⟩
  -- `D` is the generic fibre of `𝒟`.
  let D₀ := F.obj 𝒟.toOver
  have : IsProper D₀.hom := inferInstanceAs (IsProper (pullback.snd 𝒟.toOver.hom g))
  have : Smooth D₀.hom := inferInstanceAs (Smooth (pullback.snd 𝒟.toOver.hom g))
  have : GeometricallyConnected D₀.hom :=
    inferInstanceAs (GeometricallyConnected (pullback.snd 𝒟.toOver.hom g))
  let D : AbelianVariety k :=
    { toOver := D₀
      grpObj := inferInstance
      isProper := inferInstance
      geometricallyIntegral := proper_smooth_geometricallyIntegral_of_geometricallyConnected _ }
  have hD : (ofTC D).HasGoodReduction O :=
    ⟨{ sch := 𝒟.toOver
       generic := Iso.refl _
       isMonHom_generic := inferInstanceAs (IsMonHom (𝟙 D₀)) }⟩
  -- The homomorphism `π : A → D`.
  let π₀ : A.toOver ⟶ D.toOver := 𝒜.generic.inv ≫ F.map q
  have : IsMonHom π₀ := inferInstanceAs (IsMonHom (𝒜.generic.inv ≫ F.map q))
  let π := AbelianVariety.Hom.mk' π₀ (IsMonHom.one_hom π₀) (IsMonHom.mul_hom π₀)
  have hπ : AbelianVariety.Hom.toOverHom π = π₀ :=
    AbelianVariety.Hom.toOverHom_mk' π₀ (IsMonHom.one_hom π₀) (IsMonHom.mul_hom π₀)
  have : IsIso 𝒜.generic.inv.left := inferInstanceAs (IsIso ((Over.forget _).map 𝒜.generic.inv))
  have hbc := baseChange_isPullback g q
  have : Flat (F.map q).left := MorphismProperty.of_isPullback hbc inferInstance
  have : Surjective (F.map q).left := MorphismProperty.of_isPullback hbc inferInstance
  have : QuasiCompact (F.map q).left := MorphismProperty.of_isPullback hbc inferInstance
  refine ⟨D, π, hD, ?_, ?_, ?_, fun T a => ?_⟩
  · rw [hπ]
    exact inferInstanceAs (Flat (𝒜.generic.inv.left ≫ (F.map q).left))
  · rw [hπ]
    exact inferInstanceAs (Surjective (𝒜.generic.inv.left ≫ (F.map q).left))
  · rw [hπ]
    exact inferInstanceAs (QuasiCompact (𝒜.generic.inv.left ≫ (F.map q).left))
  rw [hπ]
  have hj'e : e.inv ≫ F.map i = j' := by rw [hie, Iso.inv_hom_id_assoc]
  constructor
  · intro ha
    let a' : T ⟶ F.obj 𝒜.sch := a ≫ 𝒜.generic.inv
    have ha' : (adj.homEquiv _ _).symm a' ≫ q = 1 := by
      rw [← Adjunction.homEquiv_naturality_right_symm]
      have ha2 : a' ≫ F.map q = 1 := (Category.assoc _ _ _).trans ha
      exact (congrArg _ ha2).trans (adjunction_homEquiv_symm_one adj T 𝒟.toOver)
    obtain ⟨c, hc, -⟩ := (hker _ _).mp ha'
    refine ⟨adj.homEquiv _ _ c ≫ e.hom, ?_⟩
    have : a' = adj.homEquiv _ _ c ≫ e.hom ≫ j' := by
      rw [← hie, ← Adjunction.homEquiv_naturality_right, hc, Equiv.apply_symm_apply]
    have h2 := congrArg (· ≫ 𝒜.generic.hom) this
    simp only [a', j', Category.assoc, Iso.inv_hom_id, Category.comp_id] at h2
    have h3 : (a ≫ 𝒜.generic.inv) ≫ 𝒜.generic.hom = a :=
      (Category.assoc _ _ _).trans ((congrArg (a ≫ ·) 𝒜.generic.inv_hom_id).trans
        (Category.comp_id _))
    exact (Category.assoc _ _ _).trans (h2.symm.trans h3)
  · rintro ⟨h, rfl⟩
    change h ≫ j' ≫ F.map q = 1
    rw [← hj'e, Category.assoc, ← F.map_comp, hiq, Functor.map_one, MonObj.comp_one,
      MonObj.comp_one]

open MonoidalCategory CartesianMonoidalCategory in
/-- **Good reduction of a product.** If `A₁` and `A₂` have good reduction over `O`, so does
`A₁ × A₂`, with good model the fibre product of good models. -/
theorem hasGoodReduction_prod (O : ValuationSubring k) {A₁ A₂ : AbelianVariety k}
    (h₁ : (ofTC A₁).HasGoodReduction O) (h₂ : (ofTC A₂).HasGoodReduction O) :
    (ofTC (AbelianVariety.prod A₁ A₂)).HasGoodReduction O := by
  obtain ⟨𝒜₁⟩ := h₁
  obtain ⟨𝒜₂⟩ := h₂
  let F := genericFibre O
  let P := 𝒜₁.sch ⊗ 𝒜₂.sch
  have hP : P.hom = pullback.fst 𝒜₁.sch.hom 𝒜₂.sch.hom ≫ 𝒜₁.sch.hom := Over.tensorObj_hom _ _
  have : IsProper P.hom := by rw [hP]; infer_instance
  have : Smooth P.hom := by rw [hP]; infer_instance
  have : GeometricallyConnected P.hom := by
    rw [hP]
    exact GeometricallyConnected.comp _ _
  let X₀ : F.obj P ⟶ (ofTC A₁).sch ⊗ (ofTC A₂).sch :=
    lift (F.map (fst _ _) ≫ 𝒜₁.generic.hom) (F.map (snd _ _) ≫ 𝒜₂.generic.hom)
  have hX₀ : IsMonHom X₀ := by
    change IsMonHom (lift _ _)
    infer_instance
  have : IsIso X₀ := by
    have : X₀ = CartesianMonoidalCategory.prodComparison F 𝒜₁.sch 𝒜₂.sch ≫
        (𝒜₁.generic.hom ⊗ₘ 𝒜₂.generic.hom) := by
      ext <;> simp [X₀]
    rw [this]
    infer_instance
  let X : F.obj P ⟶ (ofTC (AbelianVariety.prod A₁ A₂)).sch := X₀
  have : IsIso X := ‹IsIso X₀›
  exact ⟨{ sch := P, generic := asIso X, isMonHom_generic := hX₀ }⟩

open MonoidalCategory CartesianMonoidalCategory in
/-- The trivial abelian variety has good reduction, with good model `Spec O`. -/
theorem hasGoodReduction_trivial (O : ValuationSubring k) :
    (ofTC (AbelianVariety.trivial k)).HasGoodReduction O := by
  let F := genericFibre O
  let U := 𝟙_ (Over (Spec (.of O)))
  have hU : U.hom = 𝟙 _ := Over.tensorUnit_hom
  have : IsProper U.hom := by rw [hU]; infer_instance
  have : Smooth U.hom := by rw [hU]; infer_instance
  have : GeometricallyConnected U.hom := by
    rw [hU]
    refine ⟨fun K _ y Z fst snd h => ?_⟩
    have : IsIso snd := h.isIso_snd_of_isIso
    exact (asIso snd).hom.homeomorph.connectedSpace_iff.mpr inferInstance
  have ht := AbelianVariety.isTerminalTrivialToOver k
  let e : F.obj U ≅ (ofTC (AbelianVariety.trivial k)).sch :=
    (Functor.Monoidal.εIso F).symm ≪≫ isTerminalTensorUnit.uniqueUpToIso ht
  exact ⟨{ sch := U, generic := e, isMonHom_generic := ⟨ht.hom_ext _ _, ht.hom_ext _ _⟩ }⟩

/-- `toOverHom` sends powers of a homomorphism to powers. -/
theorem toOverHom_pow {A B : AbelianVariety k} (f : A ⟶ B) (n : ℕ) :
    AbelianVariety.Hom.toOverHom (f ^ n) = AbelianVariety.Hom.toOverHom f ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, AbelianVariety.Hom.toOverHom_mul, ih]

section

attribute [local instance] kernelGroup

/-- The unit section of a separated group scheme is a closed immersion. -/
private theorem isClosedImmersion_one {S : Scheme} (X : Over S) [GrpObj X] [IsSeparated X.hom] :
    IsClosedImmersion η[X].left := by
  have : IsClosedImmersion (η[X].left ≫ X.hom) := by
    rw [Over.w]
    exact inferInstanceAs (IsClosedImmersion (𝟙 S))
  exact IsClosedImmersion.of_comp η[X].left X.hom

/-- **Good reduction of an isogeny factor.** Let `O ⊆ k` be a discrete valuation ring, and
`t : B → A`, `s : A → B` homomorphisms of abelian varieties with `t ≫ s = [N]` for some
`N > 0`. If `A` has good reduction, so does `B`.

Let `H = ker s ∩ A[N]`, finite, and `π : A → D = A/H` (`hasGoodReduction_quotient`). Then `s`
factors as `π ≫ p`, and `t ≫ π` kills `B[N]`, so it factors as `[N] ≫ q`. As
`[N] ≫ q ≫ p = t ≫ s = [N]`, `q ≫ p = 𝟙`: `B` is a retract of `D`
(`hasGoodReduction_of_retract`). -/
theorem hasGoodReduction_of_comp_eq_pow (O : ValuationSubring k) [IsDiscreteValuationRing O]
    {A B : AbelianVariety k} (t : B ⟶ A) (s : A ⟶ B) {N : ℕ} (hN : 0 < N)
    (h : t ≫ s = 𝟙 B ^ N) (hA : (ofTC A).HasGoodReduction O) :
    (ofTC B).HasGoodReduction O := by
  let s' := AbelianVariety.Hom.toOverHom s
  let t' := AbelianVariety.Hom.toOverHom t
  -- `[N]` on `A` and on `B`.
  let mA := (𝟙 A.toOver) ^ N
  let mB := (𝟙 B.toOver) ^ N
  obtain ⟨_, _, _⟩ := multiplication_finite_flat A.toOver N
    (AV.torsionScheme_finite_flat A.toOver N hN).1
  have hTB := (AV.torsionScheme_finite_flat B.toOver N hN).1
  obtain ⟨_, _, _⟩ := multiplication_finite_flat B.toOver N hTB
  have : Surjective mB.left := multiplication_surjective B.toOver N hTB
  have : IsMonHom mA := isMonHom_pow (𝟙 A.toOver) N
  have : IsMonHom mB := isMonHom_pow (𝟙 B.toOver) N
  have hts : t' ≫ s' = mB := by
    rw [← AbelianVariety.Hom.toOverHom_comp, h, toOverHom_pow, AbelianVariety.Hom.toOverHom_id]
  -- `H = ker s ∩ A[N]`.
  let iN := kernelInclusion mA
  let iH := kernelInclusion (iN ≫ s')
  let H := kernelObject (iN ≫ s')
  let j : H ⟶ A.toOver := iH ≫ iN
  have : IsClosedImmersion iN.left :=
    MorphismProperty.of_isPullback (kernel_isPullback mA).flip (isClosedImmersion_one A.toOver)
  have : IsClosedImmersion iH.left :=
    MorphismProperty.of_isPullback (kernel_isPullback _).flip (isClosedImmersion_one B.toOver)
  have hj : IsClosedImmersion j.left := inferInstanceAs (IsClosedImmersion (iH.left ≫ iN.left))
  have : IsFinite (kernelObject mA).hom := kernel_isFinite mA
  have : IsFinite H.hom := by
    rw [← Over.w iH]
    infer_instance
  obtain ⟨D, π, hD, _, _, _, hker⟩ := hasGoodReduction_quotient O hA j hj
  let π' := AbelianVariety.Hom.toOverHom π
  -- `s = π ≫ p`.
  obtain ⟨p', ⟨_, hπp⟩, -⟩ := fpqc_group_hom_descent π' s' fun T x hx => by
    obtain ⟨y, rfl⟩ := (hker T x).mp hx
    simp only [j, iH, Category.assoc, kernelInclusion_comp, MonObj.comp_one]
  -- `t ≫ π = [N] ≫ q`.
  obtain ⟨q', ⟨_, hmq⟩, -⟩ := fpqc_group_hom_descent mB (t' ≫ π') fun T x hx => by
    have h1 : (x ≫ t') ≫ mA = 1 := by
      rw [MonObj.comp_pow, Category.comp_id, ← MonObj.pow_comp, ← Category.comp_id x,
        ← MonObj.comp_pow, hx, MonObj.one_comp]
    let z := (kernelPointsEquiv mA T).symm ⟨x ≫ t', h1⟩
    have hz : z ≫ iN = x ≫ t' := congrArg Subtype.val ((kernelPointsEquiv mA T).apply_symm_apply _)
    have h2 : z ≫ iN ≫ s' = 1 := by rw [← Category.assoc, hz, Category.assoc, hts, hx]
    let y := (kernelPointsEquiv (iN ≫ s') T).symm ⟨z, h2⟩
    have hy : y ≫ iH = z :=
      congrArg Subtype.val ((kernelPointsEquiv (iN ≫ s') T).apply_symm_apply _)
    have hyj : y ≫ j = x ≫ t' := by rw [← hz, ← hy, Category.assoc]
    rw [← Category.assoc, ← hyj]
    exact (hker T _).mpr ⟨y, rfl⟩
  -- `q ≫ p = 𝟙`.
  have hqp : q' ≫ p' = 𝟙 B.toOver :=
    (fpqc_group_hom_descent mB mB fun _ _ hx => hx).unique
      ⟨inferInstance, by rw [reassoc_of% hmq, hπp, hts]⟩ ⟨inferInstance, Category.comp_id _⟩
  let q := AbelianVariety.Hom.mk' q' (IsMonHom.one_hom q') (IsMonHom.mul_hom q')
  let p := AbelianVariety.Hom.mk' p' (IsMonHom.one_hom p') (IsMonHom.mul_hom p')
  refine hasGoodReduction_of_retract O q p (AbelianVariety.Hom.toOverHom_injective ?_) hD
  rw [AbelianVariety.Hom.toOverHom_comp,
    AbelianVariety.Hom.toOverHom_mk' q' (IsMonHom.one_hom q') (IsMonHom.mul_hom q'),
    AbelianVariety.Hom.toOverHom_mk' p' (IsMonHom.one_hom p') (IsMonHom.mul_hom p'), hqp,
    AbelianVariety.Hom.toOverHom_id]

end

/-- Finitely many homomorphisms `t_i : B → A_i`, `s_i : A_i → B` combine into `t : B → P` and
`s : P → B` with `P = ∏_{i ∈ S} A_i`, so that `t ≫ s = ∏_{i ∈ S} t_i ≫ s_i` in the group of
homomorphisms. If every `A_i` has good reduction, so does `P`. -/
theorem exists_hasGoodReduction_comp_eq_prod (O : ValuationSubring k) {B : AbelianVariety k}
    {J : Type} {A : J → AbelianVariety k} (t : ∀ i, B ⟶ A i) (s : ∀ i, A i ⟶ B)
    (hA : ∀ i, (ofTC (A i)).HasGoodReduction O) (S : Finset J) :
    ∃ (P : AbelianVariety k) (t' : B ⟶ P) (s' : P ⟶ B), (ofTC P).HasGoodReduction O ∧
      t' ≫ s' = ∏ c ∈ S, (t c ≫ s c) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨_, AbelianVariety.toTrivial B, AbelianVariety.fromTrivial B,
      hasGoodReduction_trivial O, by simp⟩
  | insert a S ha ih =>
    obtain ⟨P, t', s', hP, hts⟩ := ih
    refine ⟨AbelianVariety.prod (A a) P, AbelianVariety.prod.lift (t a) t',
      AbelianVariety.prod.snd _ _ ≫ s' * AbelianVariety.prod.fst _ _ ≫ s a,
      hasGoodReduction_prod O (hA a) hP, ?_⟩
    rw [Finset.prod_insert ha, AbelianVariety.Hom.comp_mul, ← Category.assoc, ← Category.assoc,
      AbelianVariety.prod.lift_snd, AbelianVariety.prod.lift_fst, hts, mul_comm]

/-- `toHom` sends finite sums in `End B` to finite products of homomorphisms. -/
theorem _root_.TauCeti.AlgebraicGeometry.AbelianVariety.End.toHom_sum {B : AbelianVariety k}
    {J : Type} (S : Finset J) (x : J → AbelianVariety.End B) :
    AbelianVariety.End.toHom (∑ c ∈ S, x c) = ∏ c ∈ S, AbelianVariety.End.toHom (x c) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha,
      AbelianVariety.End.toHom_add, ih]

end SectionConjecture
