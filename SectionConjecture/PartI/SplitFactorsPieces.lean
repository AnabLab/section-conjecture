import SectionConjecture.PartI.SplitIsogeny
import SectionConjecture.PartI.SplitFactors
import SectionConjecture.PartI.SplitField.FactorLocal
import SectionConjecture.PartI.SplitField.Torsion
import SectionConjecture.PartI.BoundedDifferent
import SectionConjecture.AbelianVarieties.GoodReductionSpecialHom
import SectionConjecture.AbelianVarieties.Tate
import SectionConjecture.Foundations.AbelJacobiBaseChange
import SectionConjecture.Foundations.IntSubringDVR
import SectionConjecture.Standard.AbelianHomTorsionFree
import SectionConjecture.Standard.AbelJacobiSystem
import SectionConjecture.Standard.GoodReductionFactor
import SectionConjecture.Standard.MultiplicativeTate
import SectionConjecture.Standard.CompactTypeJacobian
import SectionConjecture.Standard.CurveFunctionFieldBaseChange
import SectionConjecture.Standard.ResidueCurves
import SectionConjecture.PartI.TranslationSeparation
import SectionConjecture.PartI.SplitSpecialFibre
import SectionConjecture.PartI.SplitRowCover
import SectionConjecture.PartI.SplitResidueData

/-!
# The pieces of `exists_split_factors` (#1302)

The reduction of `SplitLocal.exists_split_factors` (draft §4, `splitlocal.tex` l.98–183),
following the plan on #1302.

* Piece 1, `exists_splitting_field_setup` (proved): pass to a finite extension `K ⊆ ℂ_p` of `k`
  over which `J[p^b]` is rational (l.99–117).
* Piece 2, `exists_special_splitting` (open): good models over one finite `E ⊇ K` of the
  Jacobians of the covers `D_{χ,n}`, whose geometric special fibres split into a central factor
  and a product from one fixed list of `p`-rank zero abelian varieties (l.115–156). It is
  reduced to one row `L → ℤ/p^b` at a time, `exists_specialFibre_splitting_row` (proved), and
  further, through `exists_row_extension` (proved, l.99–100) and `isPullback_rowCover` (open,
  l.104–113), to the special fibres of `D_{χ,n} = D_χ ×_X Y_n`,
  `exists_specialFibre_splitting_of_isPullback` (open, l.115–156), and Poincaré reducibility,
  `Standard.exists_pow_comp_eq_comp_of_points` (open).
* Piece 3, `toHom_deckNorm_comp_rowPull` (proved): the norm of `L_n` kills `s_χ` (l.179–181).
* The assembly over `K`, `exists_split_factors_of_setup` (proved, l.157–183), and the transport
  back to `k`, `exists_hasSpecialFactorization_of_iso` (proved). `exists_split_factors` combines
  them.

Two smaller facts are proved here too: the deck action on `C_N / H` is faithful modulo `H`
(`CoverQuotient.mem_of_deck_eq_one`, #868 item 5), and `q_χ^*` is defined over `k`
(`exists_baseChange_eq_rowPullbackΩ`, the hypothesis `hq` of `splitisog`).
-/

noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open scoped Pointwise MonObj TauCeti.AlgebraicGeometry.AbelianVariety.Hom

namespace SectionConjecture

namespace LocalCover.CoverQuotient

variable {K : Type} [Field K] {X : SmoothProjCurve K} {𝒥 : X.AbelJacobiSystem}
  {k : Type} [Field k] [Algebra K k] {z : X.Point k} {Ω : Type} [Field Ω] [Algebra k Ω]
  [Algebra K Ω] [IsScalarTower K k Ω]

/-- **The deck action on `C_N / H` is faithful modulo `H`** (#868, item 5; splitlocal.tex
l.110–113, where `q_χ` "realizes the quotient by `ker χ`"): if the translation by `t ∈ J[N](Ω)`
induces the identity of `(C_N / H)_Ω`, then `t ∈ H`.

Why it is true: by `descΩ`, `π_Ω : (C_N)_Ω → (C_N / H)_Ω` is a categorical quotient by the finite
group `H` among schemes over `Ω`, so it is the geometric quotient (D. Mumford, *Abelian
Varieties*, §7; SGA 1, Exposé V, §1), whose fibres over the points of `(C_N / H)_Ω` are the
`H`-orbits, `Ω` being algebraically closed. If `t` acts trivially on the quotient, then
`π_Ω (x + t) = π_Ω x`, so `x + t = x + h` for a point `x` and some `h ∈ H`. The translations by
`J[N](Ω)` act freely on `C_N = X ×_{J,[N]} J`, through the second factor, so `t = h ∈ H`. Here
`N > 0` and characteristic `0` make `C_N → X_k` finite étale.
Proof: from `descΩ` and `exists_translateT_comp_eq_self_iff`. -/
theorem mem_of_deck_eq_one [CharZero k] [IsAlgClosed Ω] {N : ℕ} (hN : 0 < N)
    {H : AddSubgroup (Torsion 𝒥 Ω N)} (q : CoverQuotient 𝒥 z Ω N H) {t : Torsion 𝒥 Ω N}
    (h : q.deck (Multiplicative.ofAdd t) = 1) : t ∈ H := by
  obtain ⟨V, F, hF⟩ := exists_translateT_comp_eq_self_iff (z := z) hN H
  have hd : q.deckHom t = 𝟙 _ := congrArg Iso.hom h
  rw [← hF, ← q.π_liftΩ F fun s hs ↦ (hF s).mpr hs, ← Category.assoc, ← q.π_deckHom, hd,
    Category.comp_id]

end LocalCover.CoverQuotient

namespace SplitPieces

open LocalCover SplitLocal SplitIsog SmoothProjCurve AbelJacobiSystem

/-- A point of a Tate module whose `n`-th component vanishes is divisible by `p ^ n`. -/
theorem mem_pow_smul_top_of_proj_eq_zero {A : Type*} [AddCommGroup A] {p : ℕ} [Fact p.Prime]
    {n : ℕ} {t : TauCeti.TateModule p A} (h : TauCeti.TateModule.proj n t = 0) :
    t ∈ ((p : ℤ_[p]) ^ n) • (⊤ : Submodule ℤ_[p] (TauCeti.TateModule p A)) := by
  have hmem (m : ℕ) : (TauCeti.TateModule.proj (m + n) t : A) ∈
      AddSubgroup.torsionBy A ((p ^ m : ℕ) : ℤ) := by
    apply AddSubgroup.torsionBy.nsmul_iff.mpr
    rw [add_comm, ← TauCeti.TateModule.coe_proj_eq_pow_nsmul t n m, h]
    rfl
  let s : TauCeti.TateModule p A := TauCeti.TateModule.mk (fun m ↦ ⟨_, hmem m⟩) fun m ↦ by
    apply Subtype.ext
    rw [TauCeti.tateModuleTransition_apply]
    change p • (TauCeti.TateModule.proj (m + 1 + n) t : A) = TauCeti.TateModule.proj (m + n) t
    rw [TauCeti.TateModule.coe_proj_eq_pow_nsmul t (m + n) 1, pow_one, add_right_comm]
  have hs : t = ((p : ℤ_[p]) ^ n) • s := by
    rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
    refine TauCeti.TateModule.ext fun m ↦ Subtype.ext ?_
    rw [map_nsmul]
    exact TauCeti.TateModule.coe_proj_eq_pow_nsmul t m n
  rw [hs]
  exact Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top

/-- Rationality of the geometric torsion at level `b` gives the trivial action on
the Tate module modulo `p ^ b` used for the cyclic rows of §4 (lines 99–117). -/
theorem galoisTate_sub_mem_of_fixed {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {X : SmoothProjCurve k} (𝒥 : X.AbelJacobiSystem) {p : ℕ} [Fact p.Prime] {b : ℕ}
    (h : ∀ (σ : Ω ≃ₐ[k] Ω) (P : (ofTC 𝒥.J).Point Ω),
      p ^ b • P = 0 → (ofTC 𝒥.J).map σ.toAlgHom P = P) (σ : Ω ≃ₐ[k] Ω) (t : tate 𝒥 Ω p) :
    galoisTate 𝒥 p σ t - t ∈ ((p : ℤ_[p]) ^ b) • (⊤ : Submodule ℤ_[p] (tate 𝒥 Ω p)) := by
  apply mem_pow_smul_top_of_proj_eq_zero
  rw [map_sub, sub_eq_zero]
  exact Subtype.ext (h σ _ (TauCeti.TateModule.proj b t).property)

section HomGroup

variable {K : Type} [Field K] {A B C : AbelianVariety K}

theorem comp_finsetProd {I : Type*} (s : Finset I) (f : A ⟶ B) (g : I → (B ⟶ C)) :
    f ≫ ∏ i ∈ s, g i = ∏ i ∈ s, (f ≫ g i) :=
  map_prod (AbelianVariety.Hom.leftComp C f) g s

theorem finsetProd_comp {I : Type*} (s : Finset I) (g : I → (A ⟶ B)) (h : B ⟶ C) :
    (∏ i ∈ s, g i) ≫ h = ∏ i ∈ s, (g i ≫ h) :=
  map_prod (AbelianVariety.Hom.rightComp A h) g s

theorem comp_npow (f : A ⟶ B) (g : B ⟶ C) (m : ℕ) : f ≫ (g ^ m) = (f ≫ g) ^ m :=
  map_pow (AbelianVariety.Hom.leftComp C f) g m

theorem npow_comp (f : A ⟶ B) (g : B ⟶ C) (m : ℕ) : (f ^ m) ≫ g = (f ≫ g) ^ m :=
  map_pow (AbelianVariety.Hom.rightComp A g) f m

theorem toHom_finsetSum {I : Type*} (s : Finset I) (x : I → AbelianVariety.End A) :
    AbelianVariety.End.toHom (∑ i ∈ s, x i) = ∏ i ∈ s, AbelianVariety.End.toHom (x i) :=
  toMul_sum s x

theorem comp_monPow {C : Type*} [Category C] [CartesianMonoidalCategory C] {X Y M : C}
    [MonObj M] (f : Y ⟶ X) (g : X ⟶ M) (m : ℕ) : f ≫ (g ^ m) = (f ≫ g) ^ m := by
  induction m with
  | zero => simp only [pow_zero, MonObj.comp_one]
  | succ m ih => rw [pow_succ, pow_succ, MonObj.comp_mul, ih]

end HomGroup

section Descent

open Limits MonoidalCategory

variable {K L : Type} [Field K] [Field L] [Algebra K L] {A B : AbelianVariety K}

/-- Galois conjugation fixes the base change of a homomorphism. -/
theorem galoisConjHomAV_baseChange (σ : L ≃ₐ[K] L) (g : A ⟶ B) :
    galoisConjHomAV σ (AbelianVariety.Hom.baseChange g L) = AbelianVariety.Hom.baseChange g L := by
  apply AbelianVariety.Hom.toOverHom_injective
  change toBCHom (galoisConjHomAV σ (AbelianVariety.Hom.baseChange g L)) =
    toBCHom (AbelianVariety.Hom.baseChange g L)
  rw [toBCHom_galoisConjHomAV, galoisConjHom_eq_self_iff, toBCHom_baseChange]
  exact galoisConj_naturality _ σ

/-- **Descent of homomorphisms along an overfield whose automorphisms separate `L ⊗_K L`**:
a homomorphism `A_L → B_L` fixed by `Aut(L/K)` is the base change of a homomorphism `A → B`.
`exists_end_of_galoisTensorHom_injective` is the case of endomorphisms. -/
theorem exists_hom_of_galoisTensorHom_injective
    (hinj : Function.Injective (Standard.galoisTensorHom K L))
    (f : A.baseChange L ⟶ B.baseChange L) (hf : ∀ σ : L ≃ₐ[K] L, galoisConjHomAV σ f = f) :
    ∃ g : A ⟶ B, AbelianVariety.Hom.baseChange g L = f := by
  have := Standard.isReduced_galoisPullback hinj
  have hd := Standard.dense_galoisPair hinj
  have hf' (σ : L ≃ₐ[K] L) : Standard.galoisConj A.toOver σ ≫ (toBCHom f).left =
      (toBCHom f).left ≫ Standard.galoisConj B.toOver σ :=
    (galoisConjHom_eq_self_iff σ (toBCHom f)).mp (by rw [← toBCHom_galoisConjHomAV, hf σ])
  obtain ⟨g, hg, -⟩ :=
    Standard.existsUnique_galoisDescent_hom_of_dense A.toOver B.toOver hd (toBCHom f) hf'
  have hη : η[A.toOver] ≫ g = η[B.toOver] := by
    have h : (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K L)))).map
        (η[A.toOver] ≫ g) =
          (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K L)))).map η[B.toOver] := by
      rw [Functor.map_comp, hg]
      have h := unitBC_toBCHom (L := L) f
      rw [unitBC_eq, unitBC_eq, Category.assoc] at h
      exact (cancel_epi _).mp h
    apply Over.OverMorphism.ext
    rw [← cancel_epi (pullback.fst (𝟙_ (Over (Spec (.of K)))).hom
      (Spec.map (CommRingCat.ofHom (algebraMap K L)))), ← pullback_map_left_fst,
      ← pullback_map_left_fst, h]
  refine ⟨(AbelianVariety.Hom.equivPointed A B).symm ⟨g, hη⟩, ?_⟩
  apply AbelianVariety.Hom.toOverHom_injective
  change toBCHom (AbelianVariety.Hom.baseChange _ L) = toBCHom f
  rw [toBCHom_baseChange, AbelianVariety.Hom.toOverHom_equivPointed_symm_apply, hg]

end Descent

section Setting

variable {k : Type} [Field k] {X : SmoothProjCurve k} {𝒥 : X.AbelJacobiSystem} {z : X.Point k}
  {O : ValuationSubring k} {𝒢 : GoodModels 𝒥 z O}
  {Ω : Type} [Field Ω] [Algebra k Ω] {V : ValuationSubring Ω}
  {hV : V.comap (algebraMap k Ω) = O} {p : ℕ} [Fact p.Prime] {b n : ℕ}

/-- `p^n T` maps to zero in `J[p^n](Ω)`. -/
theorem torsionPoint_pow_smul (t : tate 𝒥 Ω p) :
    torsionPoint 𝒥 p n (((p : ℤ_[p]) ^ n) • t) = 0 := by
  change TauCeti.TateModule.proj n _ = 0
  rw [TauCeti.TateModule.proj_smul, map_pow, map_natCast, ← Nat.cast_pow, ZMod.natCast_self,
    zero_smul]

/-- The group `rowSubgroup χ` of `C_n → D_{χ,n}` lies in the image of `L` in `J[p^n](Ω)`. -/
theorem rowSubgroup_le (χ : Row 𝒢 hV p b n) :
    rowSubgroup χ ≤ subgroupOf 𝒥 p (connected 𝒥 z 𝒢 hV p) n := by
  rintro _ ⟨t, ⟨c, -, hc⟩, rfl⟩
  obtain ⟨l, hl, hlc⟩ := c.2
  have hmem : t - l ∈ levelSubmodule 𝒥 z 𝒢 hV p b n := by
    rw [← Submodule.Quotient.eq]
    exact hc.symm.trans hlc.symm
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hmem
  obtain ⟨l', hl', rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hu
  obtain ⟨w, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hv
  refine ⟨l + ((p : ℤ_[p]) ^ b) • l', (connected 𝒥 z 𝒢 hV p).add_mem hl
    ((connected 𝒥 z 𝒢 hV p).smul_mem _ hl'), ?_⟩
  have ht : t = l + ((p : ℤ_[p]) ^ b) • l' + ((p : ℤ_[p]) ^ n) • w := by
    rw [add_assoc, huv]
    abel
  rw [ht, map_add _ (l + _), torsionPoint_pow_smul, add_zero]

/-- `rowSubgroup χ ⊆ L_n`, as needed for the map `D_{χ,n} → Y_n` of quotients of `C_n`. -/
theorem map_rowSubgroup_le_subgroupOf (χ : Row 𝒢 hV p b n) :
    (rowSubgroup χ).map (torsionMap 𝒥 (mul_one (p ^ n)).symm) ≤
      subgroupOf 𝒥 p (connected 𝒥 z 𝒢 hV p) n := by
  rintro _ ⟨t, ht, rfl⟩
  have h1 : torsionMap 𝒥 (mul_one (p ^ n)).symm t = t :=
    Subtype.ext (by rw [coe_torsionMap, one_smul])
  rw [h1]
  exact rowSubgroup_le χ ht

/-- **`D_{χ,n}` maps to `D_χ`** (splitlocal.tex l.104–108): if `χ' : J[p^b](Ω) → ℤ/p^b` extends the
row `χ₀ : L → ℤ/p^b` of `χ`, then `p^{n-b} : J[p^n](Ω) → J[p^b](Ω)` maps `rowSubgroup χ` into
`ker χ'`. Indeed `rowSubgroup χ` is the image of `ker χ₀`, as `T → J[p^b]` kills `p^b L + p^n T`. -/
theorem map_rowSubgroup_le_ker (hbn : b ≤ n) {χ₀ : connected 𝒥 z 𝒢 hV p →+ ZMod (p ^ b)}
    {χ' : Torsion 𝒥 Ω (p ^ b) →+ ZMod (p ^ b)}
    (hχ' : ∀ x : connected 𝒥 z 𝒢 hV p, χ' (torsionPoint 𝒥 p b x) = χ₀ x)
    {χ : Row 𝒢 hV p b n}
    (hχ : ∀ x : connected 𝒥 z 𝒢 hV p,
      χ ⟨(levelSubmodule 𝒥 z 𝒢 hV p b n).mkQ x, Submodule.mem_map_of_mem x.2⟩ = χ₀ x) :
    (rowSubgroup χ).map (torsionMap 𝒥 (pow_mul_pow_sub p hbn).symm) ≤ χ'.ker := by
  rintro _ ⟨_, ⟨t, ⟨c, hc, hct⟩, rfl⟩, rfl⟩
  obtain ⟨l, hl, hlc⟩ := c.2
  have hmem : t - l ∈ levelSubmodule 𝒥 z 𝒢 hV p b n := by
    rw [← Submodule.Quotient.eq]
    exact hct.symm.trans hlc.symm
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hmem
  obtain ⟨l', -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hu
  obtain ⟨w, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hv
  -- `p^{n-b}` takes the image of `t` in `J[p^n]` to its image in `J[p^b]`, that of `l`
  have h1 : torsionMap 𝒥 (pow_mul_pow_sub p hbn).symm (torsionPoint 𝒥 p n t) =
      torsionPoint 𝒥 p b t :=
    Subtype.ext ((coe_torsionMap _ _).trans
      (TauCeti.TateModule.coe_proj_eq_pow_sub_nsmul t hbn).symm)
  have h2 : torsionPoint 𝒥 p b t = torsionPoint 𝒥 p b l := by
    have hw : ((p : ℤ_[p]) ^ n) • w = ((p : ℤ_[p]) ^ b) • (((p : ℤ_[p]) ^ (n - b)) • w) := by
      rw [smul_smul, ← pow_add, Nat.add_sub_cancel' hbn]
    rw [← sub_eq_zero, ← map_sub, ← huv, hw, map_add, torsionPoint_pow_smul,
      torsionPoint_pow_smul, add_zero]
  have hc' : (⟨(levelSubmodule 𝒥 z 𝒢 hV p b n).mkQ l, Submodule.mem_map_of_mem hl⟩ :
      connQuot 𝒢 hV p b n) = c := Subtype.ext hlc
  change χ' _ = 0
  rw [h1, h2, hχ' ⟨l, hl⟩, ← hχ ⟨l, hl⟩, hc']
  exact hc

/-- `T → J[p^n](Ω)` is onto, for `k` of characteristic `0` and `Ω` algebraically closed: the
`p^m`-torsion of `J(Ω)` has `(p^m)^r` points for every `m` (`AV.tate_card`). -/
theorem torsionPoint_surjective [CharZero k] [IsAlgClosed Ω] (m : ℕ) :
    Function.Surjective (torsionPoint (Ω := Ω) 𝒥 p m) := by
  obtain ⟨r, hr⟩ := AV.tate_card (ofTC 𝒥.J) Ω p
  exact TauCeti.TateModule.proj_surjective (fun i ↦
    TauCeti.TateModule.tateModuleTransition_surjective_of_natCard
      (Fact.out : p.Prime).ne_zero hr i) m

/-- **A row extends to `J[p^b](Ω)`** (splitlocal.tex l.99–100: "Extend it to `T_b` using any
module splitting"): for `k` of characteristic `0` and `Ω` algebraically closed, every additive map
`χ₀ : L → ℤ/p^b` is the restriction of some `χ' : J[p^b](Ω) → ℤ/p^b` along
`L ⊆ T → T/p^bT = J[p^b](Ω)`. Indeed `T` is finitely generated and `T/L` is torsion free, as `L`
is saturated (`mem_connected_of_pow_smul`), so `T/L` is free and `L` has a linear retraction
`π : T → L`; then `χ₀ ∘ π` kills `p^b T`, the kernel of `T → J[p^b](Ω)`. -/
theorem exists_row_extension [CharZero k] [IsAlgClosed Ω]
    (χ₀ : connected 𝒥 z 𝒢 hV p →+ ZMod (p ^ b)) :
    ∃ χ' : Torsion 𝒥 Ω (p ^ b) →+ ZMod (p ^ b),
      ∀ x : connected 𝒥 z 𝒢 hV p, χ' (torsionPoint 𝒥 p b x) = χ₀ x := by
  obtain ⟨r, hr⟩ := AV.tate_card (ofTC 𝒥.J) Ω p
  have : Module.Finite ℤ_[p] (tate 𝒥 Ω p) := TauCeti.TateModule.finite_of_natCard hr
  -- `T/L` is torsion free, as `L` is saturated, so it is free and `L` has a retraction `π`
  have : Module.IsTorsionFree ℤ_[p] (tate 𝒥 Ω p ⧸ connected 𝒥 z 𝒢 hV p) :=
    ⟨fun a ha x y hxy ↦ by
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      obtain ⟨u, v, rfl⟩ : ∃ (u : ℤ_[p]ˣ) (v : ℕ), a = u * (p : ℤ_[p]) ^ v :=
        ⟨_, _, PadicInt.unitCoeff_spec ha.ne_zero⟩
      have hmem : ((u : ℤ_[p]) * (p : ℤ_[p]) ^ v) • (x - y) ∈ connected 𝒥 z 𝒢 hV p := by
        rw [smul_sub, ← Submodule.Quotient.eq, Submodule.Quotient.mk_smul,
          Submodule.Quotient.mk_smul]
        exact hxy
      have h := (connected 𝒥 z 𝒢 hV p).smul_mem ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) hmem
      rw [smul_smul, ← mul_assoc, Units.inv_mul, one_mul] at h
      exact (Submodule.Quotient.eq _).mpr (mem_connected_of_pow_smul v h)⟩
  obtain ⟨s, hs⟩ := Module.projective_lifting_property (connected 𝒥 z 𝒢 hV p).mkQ
    LinearMap.id (connected 𝒥 z 𝒢 hV p).mkQ_surjective
  let π : tate 𝒥 Ω p →ₗ[ℤ_[p]] connected 𝒥 z 𝒢 hV p :=
    LinearMap.codRestrict _ (LinearMap.id - s ∘ₗ (connected 𝒥 z 𝒢 hV p).mkQ) fun t ↦ by
      rw [← Submodule.Quotient.mk_eq_zero]
      have h := LinearMap.congr_fun hs ((connected 𝒥 z 𝒢 hV p).mkQ t)
      simp only [LinearMap.comp_apply, LinearMap.id_apply, Submodule.mkQ_apply] at h
      simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
        Submodule.mkQ_apply, Submodule.Quotient.mk_sub, h, sub_self]
  have hπ (x : connected 𝒥 z 𝒢 hV p) : π x = x := by
    apply Subtype.ext
    simp only [π, LinearMap.codRestrict_apply, LinearMap.sub_apply, LinearMap.id_apply,
      LinearMap.comp_apply, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr x.2,
      map_zero, sub_zero]
  -- `χ₀ ∘ π` kills `p^b T`, the kernel of `T → J[p^b](Ω)`
  have hsurj := torsionPoint_surjective (𝒥 := 𝒥) (Ω := Ω) (p := p) b
  have hker : (torsionPoint 𝒥 p b).ker ≤ (χ₀.comp π.toAddMonoidHom).ker := by
    intro t ht
    obtain ⟨u, -, rfl⟩ :=
      (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp (mem_pow_smul_top_of_proj_eq_zero ht)
    rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, map_smul,
      ← Nat.cast_pow, Nat.cast_smul_eq_nsmul, map_nsmul, nsmul_eq_mul, ZMod.natCast_self,
      zero_mul]
  refine ⟨AddMonoidHom.liftOfRightInverse (torsionPoint 𝒥 p b) (Function.surjInv hsurj)
    (Function.rightInverse_surjInv hsurj) ⟨_, hker⟩, fun x ↦ ?_⟩
  rw [AddMonoidHom.liftOfRightInverse_comp_apply, AddMonoidHom.comp_apply,
    LinearMap.toAddMonoidHom_coe, hπ]

/-- An element of `A ⊆ T_{b,n}` acts on `Z_n` as the translation by an element of the image of
`L` in `J[p^n](Ω)`. -/
theorem exists_deck_eq_of_mem_connQuot (qZ : ZQuotient 𝒥 z 𝒢 Ω hV p b n)
    {x : levelQuot 𝒥 z 𝒢 hV p b n} (hx : x ∈ connQuot 𝒢 hV p b n) :
    ∃ s ∈ subgroupOf 𝒥 p (connected 𝒥 z 𝒢 hV p) n,
      Additive.toMul (deckQuot qZ x) = qZ.deck (Multiplicative.ofAdd s) := by
  obtain ⟨l, hl, rfl⟩ := hx
  exact ⟨torsionPoint 𝒥 p n l, ⟨l, hl, rfl⟩, rfl⟩

/-- `p^n T ⊆ p^b L + p^n T`. -/
theorem pow_smul_top_le_levelSubmodule :
    ((p : ℤ_[p]) ^ n) • (⊤ : Submodule ℤ_[p] (tate 𝒥 Ω p)) ≤
      levelSubmodule 𝒥 z 𝒢 hV p b n :=
  le_sup_right

/-- `T_{b,n}` is finite once `J[p^n](Ω)` is: it is a quotient of `T/p^n T`, which embeds in
`J[p^n](Ω)`. -/
theorem finite_levelQuot [Finite (Torsion 𝒥 Ω (p ^ n))] :
    Finite (levelQuot 𝒥 z 𝒢 hV p b n) := by
  classical
  refine Finite.of_surjective (fun y : Torsion 𝒥 Ω (p ^ n) ↦
    Submodule.Quotient.mk (Function.invFun (torsionPoint 𝒥 p n) y)) fun x ↦ ?_
  obtain ⟨t, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  refine ⟨torsionPoint 𝒥 p n t, (Submodule.Quotient.eq _).mpr ?_⟩
  apply pow_smul_top_le_levelSubmodule
  apply mem_pow_smul_top_of_proj_eq_zero
  change torsionPoint 𝒥 p n _ = 0
  rw [map_sub, Function.invFun_eq (f := torsionPoint 𝒥 p n) ⟨t, rfl⟩, sub_self]

/-- **`T_{b,n}` acts faithfully on `Z_n`** (`hfaith` of `splitisog`), from
`CoverQuotient.mem_of_deck_eq_one`. -/
theorem deckQuot_faithful [CharZero k] [IsAlgClosed Ω] (qZ : ZQuotient 𝒥 z 𝒢 Ω hV p b n) :
    ∀ x ∈ connQuot 𝒢 hV p b n, deckQuot qZ x = 0 → x = 0 := by
  intro x _ hx
  obtain ⟨t, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  have h1 : qZ.deck (Multiplicative.ofAdd (torsionPoint 𝒥 p n t)) = 1 :=
    congrArg Additive.toMul hx
  obtain ⟨t', ht', he⟩ := CoverQuotient.mem_of_deck_eq_one (pow_pos (Fact.out : p.Prime).pos n)
    qZ h1
  refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
  have hsub : t - t' ∈ levelSubmodule 𝒥 z 𝒢 hV p b n := by
    apply pow_smul_top_le_levelSubmodule
    apply mem_pow_smul_top_of_proj_eq_zero
    change torsionPoint 𝒥 p n _ = 0
    rw [map_sub, he, sub_self]
  simpa using (levelSubmodule 𝒥 z 𝒢 hV p b n).add_mem hsub ht'

/-- If `σ` preserves `L` and acts trivially on `T/p^b T`, then `σ l - l ∈ p^b L` for `l ∈ L`,
since `L` is saturated. -/
theorem galoisTate_sub_mem {σ : Ω ≃ₐ[k] Ω}
    (hL : ∀ t ∈ connected 𝒥 z 𝒢 hV p, galoisTate 𝒥 p σ t ∈ connected 𝒥 z 𝒢 hV p)
    (hsplit : ∀ t : tate 𝒥 Ω p, galoisTate 𝒥 p σ t - t ∈
      ((p : ℤ_[p]) ^ b) • (⊤ : Submodule ℤ_[p] (tate 𝒥 Ω p)))
    {l : tate 𝒥 Ω p} (hl : l ∈ connected 𝒥 z 𝒢 hV p) :
    galoisTate 𝒥 p σ l - l ∈ ((p : ℤ_[p]) ^ b) • connected 𝒥 z 𝒢 hV p := by
  obtain ⟨w, -, hw⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp (hsplit l)
  have hwL : w ∈ connected 𝒥 z 𝒢 hV p :=
    mem_connected_of_pow_smul b (by rw [hw]; exact sub_mem (hL l hl) hl)
  rw [← hw]
  exact Submodule.smul_mem_pointwise_smul _ _ _ hwL

/-- **`rowSubgroup χ` is Galois stable** under an automorphism that preserves `L` and acts
trivially on `T/p^b T`: it then acts trivially on `A = L/p^b L`. -/
theorem map_rowSubgroup_le (σ : Ω ≃ₐ[k] Ω)
    (hL : ∀ t ∈ connected 𝒥 z 𝒢 hV p, galoisTate 𝒥 p σ t ∈ connected 𝒥 z 𝒢 hV p)
    (hsplit : ∀ t : tate 𝒥 Ω p, galoisTate 𝒥 p σ t - t ∈
      ((p : ℤ_[p]) ^ b) • (⊤ : Submodule ℤ_[p] (tate 𝒥 Ω p)))
    (χ : Row 𝒢 hV p b n) :
    (rowSubgroup χ).map (torsionGalois 𝒥 σ (p ^ n)) ≤ rowSubgroup χ := by
  rintro _ ⟨_, ⟨t, ⟨c, hc, hct⟩, rfl⟩, rfl⟩
  refine ⟨galoisTate 𝒥 p σ t, ⟨c, hc, ?_⟩, torsionPoint_galoisTate σ t⟩
  obtain ⟨l, hl, hlc⟩ := c.2
  have htl : t - l ∈ levelSubmodule 𝒥 z 𝒢 hV p b n := by
    rw [← Submodule.Quotient.eq]
    exact hct.symm.trans hlc.symm
  have h1 : galoisTate 𝒥 p σ l - l ∈ levelSubmodule 𝒥 z 𝒢 hV p b n :=
    Submodule.mem_sup_left (galoisTate_sub_mem hL hsplit hl)
  have h2 := SplitLocal.galoisTate_mem_levelSubmodule σ hL htl
  change (c : levelQuot 𝒥 z 𝒢 hV p b n) = Submodule.Quotient.mk (galoisTate 𝒥 p σ t)
  rw [← hlc]
  refine ((Submodule.Quotient.eq _).mpr ?_).symm
  convert (levelSubmodule 𝒥 z 𝒢 hV p b n).add_mem h1 h2 using 1
  rw [map_sub]
  abel

/-- For `b ≤ m`, the kernel of `L → T_{b,m}` is `p^b L`, since `L` is saturated. -/
theorem comap_levelSubmodule {m : ℕ} (hbm : b ≤ m) :
    (levelSubmodule 𝒥 z 𝒢 hV p b m).comap (connected 𝒥 z 𝒢 hV p).subtype =
      ((p : ℤ_[p]) ^ b) • (⊤ : Submodule ℤ_[p] (connected 𝒥 z 𝒢 hV p)) := by
  ext ⟨x, hx⟩
  rw [Submodule.mem_comap, Submodule.subtype_apply]
  constructor
  · intro h
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp h
    obtain ⟨l, hl, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hu
    obtain ⟨w, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hv
    have hx' : x = ((p : ℤ_[p]) ^ b) • (l + ((p : ℤ_[p]) ^ (m - b)) • w) := by
      rw [smul_add, smul_smul, ← pow_add, Nat.add_sub_cancel' hbm, huv]
    have hmem : l + ((p : ℤ_[p]) ^ (m - b)) • w ∈ connected 𝒥 z 𝒢 hV p :=
      mem_connected_of_pow_smul b (hx' ▸ hx)
    rw [Submodule.mem_smul_pointwise_iff_exists]
    exact ⟨⟨_, hmem⟩, Submodule.mem_top, Subtype.ext hx'.symm⟩
  · intro h
    obtain ⟨⟨l, hl⟩, -, hle⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp h
    rw [← hle]
    exact Submodule.mem_sup_left (Submodule.smul_mem_pointwise_smul _ _ _ hl)

/-- `|A| = |L/p^b L|` at every level `m ≥ b`. -/
theorem card_connQuot {m : ℕ} (hbm : b ≤ m) :
    Nat.card (connQuot 𝒢 hV p b m) = Nat.card ((connected 𝒥 z 𝒢 hV p) ⧸
      ((p : ℤ_[p]) ^ b) • (⊤ : Submodule ℤ_[p] (connected 𝒥 z 𝒢 hV p))) := by
  let φ := (levelSubmodule 𝒥 z 𝒢 hV p b m).mkQ ∘ₗ (connected 𝒥 z 𝒢 hV p).subtype
  have hker : LinearMap.ker φ = ((p : ℤ_[p]) ^ b) • ⊤ := by
    rw [← comap_levelSubmodule hbm, LinearMap.ker_comp, Submodule.ker_mkQ]
  have hrange : LinearMap.range φ = connQuot 𝒢 hV p b m := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
    rfl
  rw [← hrange, ← hker]
  exact (Nat.card_congr (LinearMap.quotKerEquivRange φ).toEquiv).symm

/-- `|A|` is a power of `p`, since `p^b` kills `A`. -/
theorem exists_card_connQuot_eq_pow [Finite (levelQuot 𝒥 z 𝒢 hV p b n)] :
    ∃ k₀, Nat.card (connQuot 𝒢 hV p b n) = p ^ k₀ := by
  have : IsPGroup p (Multiplicative (connQuot 𝒢 hV p b n)) := fun g ↦ ⟨b, by
    rw [← ofAdd_toAdd g, ← ofAdd_nsmul, pow_smul_connQuot, ofAdd_zero]⟩
  obtain ⟨k₀, hk⟩ := IsPGroup.iff_card.mp this
  exact ⟨k₀, hk⟩

/-- **There are finitely many rows `L → ℤ/p^b`** once `J[p^b](Ω)` is finite: a row kills `p^b L`,
the kernel of `L → T_{b,b}` (`comap_levelSubmodule`), so it is determined by its values on chosen
preimages of the elements of the finite group `T_{b,b}` (`finite_levelQuot`). -/
theorem finite_addMonoidHom_connected [Finite (Torsion 𝒥 Ω (p ^ b))] :
    Finite (connected 𝒥 z 𝒢 hV p →+ ZMod (p ^ b)) := by
  classical
  have : Finite (levelQuot 𝒥 z 𝒢 hV p b b) := finite_levelQuot
  let π := (levelSubmodule 𝒥 z 𝒢 hV p b b).mkQ ∘ₗ (connected 𝒥 z 𝒢 hV p).subtype
  refine Finite.of_injective (fun (χ : connected 𝒥 z 𝒢 hV p →+ ZMod (p ^ b))
    (x : levelQuot 𝒥 z 𝒢 hV p b b) ↦ χ (Function.invFun π x)) fun χ₁ χ₂ h ↦ ?_
  ext l
  -- `l` and the chosen preimage of `π l` differ by an element of `p^b L`, which rows kill
  have hl : l - Function.invFun π (π l) ∈
      ((p : ℤ_[p]) ^ b) • (⊤ : Submodule ℤ_[p] (connected 𝒥 z 𝒢 hV p)) := by
    rw [← comap_levelSubmodule le_rfl, Submodule.mem_comap, ← Submodule.Quotient.mk_eq_zero]
    change π (l - Function.invFun π (π l)) = 0
    rw [map_sub, Function.invFun_eq (f := π) ⟨l, rfl⟩, sub_self]
  obtain ⟨w, -, hw⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hl
  have h0 (χ : connected 𝒥 z 𝒢 hV p →+ ZMod (p ^ b)) : χ (l - Function.invFun π (π l)) = 0 := by
    rw [← hw, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul ℤ_[p], map_nsmul, nsmul_eq_mul,
      ZMod.natCast_self, zero_mul]
  have h1 : χ₁ (Function.invFun π (π l)) = χ₂ (Function.invFun π (π l)) := congrFun h (π l)
  rw [← sub_add_cancel l (Function.invFun π (π l)), map_add, map_add, h0, h0, h1]

/-- `p^b` divides `|A|` once `p^{b-1} W` is nonzero in `T_{b,n}`: an element `a ∈ A` with
`p^{b-1} a ≠ 0` has order `p^b`. -/
theorem pow_dvd_card_connQuot [Finite (levelQuot 𝒥 z 𝒢 hV p b n)] (hb : 1 ≤ b)
    {W : Submodule ℤ_[p] (tate 𝒥 Ω p)} (hWL : W ≤ connected 𝒥 z 𝒢 hV p)
    (hW : 1 < Nat.card (wImage 𝒢 hV p b n W)) :
    p ^ b ∣ Nat.card (connQuot 𝒢 hV p b n) := by
  have := Finite.one_lt_card_iff_nontrivial.mp hW
  obtain ⟨⟨x, hx⟩, hx0⟩ := exists_ne (0 : wImage 𝒢 hV p b n W)
  have hxA := wImage_le_connQuot (b := b) (n := n) hWL hx
  obtain ⟨a, ha⟩ := exists_eq_pow_smul_of_mem_wSel (n := n) hWL (x := ⟨x, hxA⟩) hx
  have hord : addOrderOf a = p ^ b := by
    obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
    refine addOrderOf_eq_prime_pow (fun h ↦ hx0 ?_) (pow_smul_connQuot a)
    rw [Nat.add_sub_cancel] at ha
    have h' := congrArg Subtype.val (ha.trans h)
    exact Subtype.ext h'
  exact hord ▸ addOrderOf_dvd_natCard a

/-- The exponent in `splitisog` does not depend on the level: if `|W/(W ∩ pL)| = p^{f'}` with
`f' > 0`, then `|A|/p^b · |W_{b,m}| = p^a` for one `a` and every `m ≥ b`, as `|A| = |L/p^b L|`. -/
theorem exists_card_div_mul_card_eq_pow (hfin : ∀ m, Finite (Torsion 𝒥 Ω (p ^ m)))
    (hb : 1 ≤ b) {W : Submodule ℤ_[p] (tate 𝒥 Ω p)} (hWL : W ≤ connected 𝒥 z 𝒢 hV p) {f' : ℕ}
    (hf' : 0 < f')
    (hW : Nat.card (W ⧸ ((p : ℤ_[p]) • connected 𝒥 z 𝒢 hV p).comap W.subtype) = p ^ f') :
    ∃ a, ∀ m, b ≤ m →
      Nat.card (connQuot 𝒢 hV p b m) / p ^ b * Nat.card (wImage 𝒢 hV p b m W) = p ^ a := by
  obtain ⟨k₀, hk₀⟩ : ∃ k₀, Nat.card ((connected 𝒥 z 𝒢 hV p) ⧸
      ((p : ℤ_[p]) ^ b) • (⊤ : Submodule ℤ_[p] (connected 𝒥 z 𝒢 hV p))) = p ^ k₀ := by
    have := hfin b
    have : Finite (levelQuot 𝒥 z 𝒢 hV p b b) := finite_levelQuot
    obtain ⟨k₀, hk₀⟩ := exists_card_connQuot_eq_pow (𝒢 := 𝒢) (hV := hV) (p := p) (b := b)
      (n := b)
    exact ⟨k₀, (card_connQuot le_rfl).symm.trans hk₀⟩
  refine ⟨k₀ - b + f', fun m hm ↦ ?_⟩
  have := hfin m
  have : Finite (levelQuot 𝒥 z 𝒢 hV p b m) := finite_levelQuot
  have hwcard : Nat.card (wImage 𝒢 hV p b m W) = p ^ f' := (card_wImage hb hm W hWL).trans hW
  have hw1 : 1 < Nat.card (wImage 𝒢 hV p b m W) := by
    rw [hwcard]
    exact Nat.one_lt_pow hf'.ne' (Fact.out : p.Prime).one_lt
  have hcardA : Nat.card (connQuot 𝒢 hV p b m) = p ^ k₀ := (card_connQuot hm).trans hk₀
  have hbk : b ≤ k₀ := (Nat.pow_dvd_pow_iff_le_right (Fact.out : p.Prime).one_lt).mp
    (hcardA ▸ pow_dvd_card_connQuot hb hWL hw1)
  rw [hcardA, hwcard, Nat.pow_div hbk (Fact.out : p.Prime).pos, ← pow_add]

/-- **The norm of `M ⊆ J[N](Ω)` on a quotient `C_N / H`**: `Σ_{t ∈ M} [t]`, the sum of the
deck translations by the elements of `M`, acting on `(J_{C_N/H})_Ω`. For `M` the image `L_n` of `L`
in `J[p^n](Ω)` and `C_N / H = D_{χ,n}`, it is the endomorphism `q^* q_*` for the quotient
`q : D_{χ,n} → C_n / L_n = Y_n`, up to the factor `|M ∩ H|`; so its image is the pullback of
`J_{Y_n}` (splitlocal.tex l.150–153). If `M` is infinite, it is `0`. -/
def deckNorm {N : ℕ} {H : AddSubgroup (Torsion 𝒥 Ω N)} (qD : CoverQuotient 𝒥 z Ω N H)
    (𝒥D : qD.curve.AbelJacobiSystem) (M : AddSubgroup (Torsion 𝒥 Ω N)) :
    AbelianVariety.End (𝒥D.J.baseChange Ω) :=
  ∑ᶠ t : M, 𝒥D.autAction Ω qD.basePointΩ (qD.deck (Multiplicative.ofAdd (t : Torsion 𝒥 Ω N)))

/-- **The norm of `M` is `|M|` times an idempotent**: `(Σ_{t ∈ M} [t])² = |M| Σ_{t ∈ M} [t]` for
finite `M`, since `[s] Σ_{t ∈ M} [t] = Σ_{t ∈ M} [t]` for `s ∈ M`. -/
theorem deckNorm_mul_self {N : ℕ} {H : AddSubgroup (Torsion 𝒥 Ω N)}
    (qD : CoverQuotient 𝒥 z Ω N H) (𝒥D : qD.curve.AbelJacobiSystem)
    (M : AddSubgroup (Torsion 𝒥 Ω N)) [Finite M] :
    deckNorm qD 𝒥D M * deckNorm qD 𝒥D M = Nat.card M • deckNorm qD 𝒥D M := by
  classical
  let := Fintype.ofFinite M
  let e : Torsion 𝒥 Ω N → AbelianVariety.End (𝒥D.J.baseChange Ω) :=
    fun t ↦ 𝒥D.autAction Ω qD.basePointΩ (qD.deck (Multiplicative.ofAdd t))
  have he (s t : Torsion 𝒥 Ω N) : e s * e t = e (s + t) := by
    simp only [e, ofAdd_add, _root_.map_mul]
  have hinv (s : M) : e s * ∑ t : M, e t = ∑ t : M, e t := by
    simp only [Finset.mul_sum, he]
    exact Fintype.sum_equiv (Equiv.addLeft s) _ _ fun t ↦ by
      simp only [Equiv.coe_addLeft, AddSubgroup.coe_add]
  change (∑ᶠ t : M, e t) * (∑ᶠ t : M, e t) = Nat.card M • ∑ᶠ t : M, e t
  rw [finsum_eq_sum_of_fintype, Finset.sum_mul]
  simp only [hinv, Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card]

open scoped CategoryTheory.Obj in
/-- **The norm acts as `[|M|]` on the part of a special fibre it covers** (splitlocal.tex
l.151–156): let `ν` over `k` have base change to `Ω` the norm `N = Σ_{t ∈ M} [t]`, let `Ν` extend
`ν_L` to a good model `𝒟` over a discrete valuation ring of `L`, and let `ε` be a homomorphism of
the geometric special fibre `𝒟₀`. If `ε [d] = Ν₀ ρ` for some `d > 0` and some `ρ`, then
`ε [|M|] = Ν₀ ε`. Indeed `N² = |M| N` (`deckNorm_mul_self`), so `ν² = |M| ν`, hence `Ν² = |M| Ν`
(`GoodModel.IsExtension.comp_self_eq_pow`) and `Ν₀² = |M| Ν₀`
(`GoodModel.pow_comp_eq_comp_of_comp_self_eq_pow`). -/
theorem pow_comp_eq_comp_of_deckNorm {N : ℕ} {H : AddSubgroup (Torsion 𝒥 Ω N)}
    {qD : CoverQuotient 𝒥 z Ω N H} {𝒥D : qD.curve.AbelJacobiSystem}
    {M : AddSubgroup (Torsion 𝒥 Ω N)} [Finite M] {ν : AbelianVariety.End 𝒥D.J}
    (hν : AbelianVariety.End.baseChange 𝒥D.J Ω ν = deckNorm qD 𝒥D M) {L : Type} [Field L]
    [Algebra k L] {O' : ValuationSubring L} [IsDiscreteValuationRing O']
    {𝒟 : (ofTC (𝒥D.J.baseChange L)).GoodModel O'} {Ν : 𝒟.sch ⟶ 𝒟.sch}
    (hΝ : 𝒟.IsExtension 𝒟 (AbelianVariety.Hom.baseChange (AbelianVariety.End.toHom ν) L) Ν)
    {ε ρ : 𝒟.specialFibre ⟶ 𝒟.specialFibre} [IsMonHom ε] {d : ℕ} (hd : 0 < d)
    (hρ : ((𝟙 𝒟.specialFibre) ^ d) ≫ ε = ρ ≫ (Over.pullback (specialPoint O')).map Ν) :
    ((𝟙 𝒟.specialFibre) ^ Nat.card M) ≫ ε = ε ≫ (Over.pullback (specialPoint O')).map Ν := by
  have hνν : ν * ν = Nat.card M • ν := by
    apply AbelianVariety.End.toHom_injective
    apply AbelianVariety.baseChange_injective (L := Ω)
    rw [← AbelianVariety.End.toHom_baseChange, ← AbelianVariety.End.toHom_baseChange, map_mul,
      map_nsmul, hν, deckNorm_mul_self]
  have hνL : AbelianVariety.Hom.baseChange (AbelianVariety.End.toHom ν) L ≫
      AbelianVariety.Hom.baseChange (AbelianVariety.End.toHom ν) L =
      AbelianVariety.Hom.baseChange (AbelianVariety.End.toHom ν) L ^ Nat.card M := by
    have h := congrArg (fun x ↦ AbelianVariety.End.toHom
      (AbelianVariety.End.baseChange 𝒥D.J L x)) hνν
    simpa only [map_mul, map_nsmul, AbelianVariety.End.toHom_mul,
      AbelianVariety.End.toHom_nsmul, AbelianVariety.End.toHom_baseChange] using h
  have hΝ₀ : (Over.pullback (specialPoint O')).map Ν ≫ (Over.pullback (specialPoint O')).map Ν =
      (Over.pullback (specialPoint O')).map Ν ^ Nat.card M := by
    rw [← Functor.map_comp, hΝ.comp_self_eq_pow hνL]
    exact map_pow (Over.pullback (specialPoint O')).homMonoidHom Ν _
  exact 𝒟.pow_comp_eq_comp_of_comp_self_eq_pow hΝ₀ hd hρ

/-- **Piece 3: `s_χ` kills the norm of `L`**: `(s_χ)_Ω ∘ Σ_{t ∈ L_n} [t] = 0` on `J_{D_{χ,n}}`
(splitlocal.tex l.179–181: "Each `s_χ` annihilates the pullback of `J_{Y_n}` since `E`
annihilates invariants for `L/p^b L`").

Proof. Write `q = q_χ`, `S = Σ_{t ∈ L_n} [t]` on `(J'_n)_Ω` and `N_D = Σ_{t ∈ L_n} [t]` on
`(J_{D_{χ,n}})_Ω`. Then `q_* [t] = [t] q_*`, so `q_* S = N_D q_*`; `S [s] = S` for `s ∈ L_n`;
hence `S (|W| E) = 0`, as the elements of `wImage` act through `L_n`, and with `a_n i_n = [|W|]`
this gives `a_n S = 0` (homomorphism groups are torsion-free). Finally
`(a_n q^* N_D) [|G|] = a_n q^* N_D q_* q^* = a_n q^* q_* S q^* = a_n S^{|G|} q^* = 0` for the deck
group `G` of `q`, since `q^* q_* = Σ_{τ ∈ G} τ` and `G ⊆ L_n`. If `q^*` is not defined over `k`,
`s_χ = 0`. -/
theorem toHom_deckNorm_comp_rowPull [CharZero Ω] [Finite (Torsion 𝒥 Ω (p ^ n))]
    [Finite (levelQuot 𝒥 z 𝒢 hV p b n)] (qZ : ZQuotient 𝒥 z 𝒢 Ω hV p b n)
    (𝒥Z : qZ.curve.AbelJacobiSystem) (W : Submodule ℤ_[p] (tate 𝒥 Ω p))
    (hWL : W ≤ connected 𝒥 z 𝒢 hV p) {χ : Row 𝒢 hV p b n}
    (qD : CoverQuotient 𝒥 z Ω (p ^ n) (rowSubgroup χ)) (𝒥D : qD.curve.AbelJacobiSystem)
    (hE : ∃ e : AbelianVariety.End 𝒥Z.J,
      AbelianVariety.End.baseChange 𝒥Z.J Ω e = projectorNum qZ 𝒥Z W) :
    AbelianVariety.End.toHom (deckNorm qD 𝒥D (subgroupOf 𝒥 p (connected 𝒥 z 𝒢 hV p) n)) ≫
      AbelianVariety.Hom.baseChange (rowPull qZ 𝒥Z W qD 𝒥D) Ω = 1 := by
  classical
  by_cases hq : ∃ g : 𝒥D.J ⟶ 𝒥Z.J,
      AbelianVariety.Hom.baseChange g Ω = rowPullbackΩ qZ 𝒥Z qD 𝒥D
  swap
  · rw [rowPull, rowPullback, dite_eq_right hq, AbelianVariety.Hom.one_comp,
      AbelianVariety.Hom.baseChange_one, AbelianVariety.Hom.comp_one]
  have := finite_rowDeck qZ χ
  let := Fintype.ofFinite (rowDeck qZ χ)
  let M := subgroupOf 𝒥 p (connected 𝒥 z 𝒢 hV p) n
  let := Fintype.ofFinite M
  have hpull : AbelianVariety.Hom.baseChange (rowPullback qZ 𝒥Z qD 𝒥D) Ω =
      rowPullbackΩ qZ 𝒥Z qD 𝒥D := by
    rw [rowPullback, dite_eq_left hq]
    exact hq.choose_spec
  -- the deck actions on `(J'_n)_Ω` and `(J_{D_{χ,n}})_Ω`
  let eZ : Torsion 𝒥 Ω (p ^ n) → AbelianVariety.End (𝒥Z.J.baseChange Ω) :=
    fun t ↦ 𝒥Z.autAction Ω qZ.basePointΩ (qZ.deck (Multiplicative.ofAdd t))
  let eD : Torsion 𝒥 Ω (p ^ n) → AbelianVariety.End (𝒥D.J.baseChange Ω) :=
    fun t ↦ 𝒥D.autAction Ω qD.basePointΩ (qD.deck (Multiplicative.ofAdd t))
  have heZ (s t : Torsion 𝒥 Ω (p ^ n)) : eZ s * eZ t = eZ (s + t) := by
    simp only [eZ, ofAdd_add, _root_.map_mul]
  let SE : AbelianVariety.End (𝒥Z.J.baseChange Ω) := ∑ t : M, eZ t
  have hinv {s : Torsion 𝒥 Ω (p ^ n)} (hs : s ∈ M) : eZ s * SE = SE := by
    simp only [SE, Finset.mul_sum, heZ]
    refine Fintype.sum_equiv (Equiv.addLeft ⟨s, hs⟩) _ _ fun t ↦ ?_
    simp only [Equiv.coe_addLeft, AddSubgroup.coe_add]
  -- `q_* [t] = [t] q_*`
  have hequiv (t : Torsion 𝒥 Ω (p ^ n)) :
      AbelianVariety.End.toHom (eZ t) ≫
          𝒥Z.pushforwardAt 𝒥D Ω (baseChangeMap (rowMap qZ qD) Ω) qZ.basePointΩ =
        𝒥Z.pushforwardAt 𝒥D Ω (baseChangeMap (rowMap qZ qD) Ω) qZ.basePointΩ ≫
          AbelianVariety.End.toHom (eD t) := by
    change 𝒥Z.pushforwardAt 𝒥Z Ω (qZ.deckHom t) qZ.basePointΩ ≫ _ =
      _ ≫ 𝒥D.pushforwardAt 𝒥D Ω (qD.deckHom t) qD.basePointΩ
    have hρ : qZ.deckHom t ≫ baseChangeMap (rowMap qZ qD) Ω =
        baseChangeMap (rowMap qZ qD) Ω ≫ qD.deckHom t := by
      have h := qZ.deckHom_map qD (mul_one (p ^ n)).symm (map_le_rowSubgroup χ) t
      rwa [show torsionMap 𝒥 (mul_one (p ^ n)).symm t = t from Subtype.ext (one_smul ℕ _)] at h
    rw [pushforwardAt_eq 𝒥Z 𝒥D Ω _ qZ.basePointΩ (qZ.basePointΩ ≫ qZ.deckHom t),
      ← pushforwardAt_comp, hρ, pushforwardAt_comp, pushforwardAt_eq 𝒥Z 𝒥D Ω _
        (qZ.basePointΩ ≫ qZ.deckHom t) qZ.basePointΩ,
      pushforwardAt_eq 𝒥D 𝒥D Ω (qD.deckHom t) _ qD.basePointΩ]
  -- `q_* S = N_D q_*`
  have hnorm : 𝒥Z.pushforwardAt 𝒥D Ω (baseChangeMap (rowMap qZ qD) Ω) qZ.basePointΩ ≫
        AbelianVariety.End.toHom (deckNorm qD 𝒥D M) =
      AbelianVariety.End.toHom SE ≫
        𝒥Z.pushforwardAt 𝒥D Ω (baseChangeMap (rowMap qZ qD) Ω) qZ.basePointΩ := by
    rw [deckNorm, finsum_eq_sum_of_fintype, toHom_finsetSum, toHom_finsetSum, comp_finsetProd,
      finsetProd_comp]
    exact Finset.prod_congr rfl fun t _ ↦ (hequiv t).symm
  -- `S (|W| E) = 0`
  have hwfin : (wImage 𝒢 hV p b n W : Set (levelQuot 𝒥 z 𝒢 hV p b n)).Finite := Set.toFinite _
  have hterm : ∀ x ∈ (wImage 𝒢 hV p b n W : Set (levelQuot 𝒥 z 𝒢 hV p b n)),
      𝒥Z.autAction Ω qZ.basePointΩ (Additive.toMul (deckQuot qZ x)) * SE = SE := by
    intro x hx
    obtain ⟨s, hs, hsx⟩ := exists_deck_eq_of_mem_connQuot qZ (wImage_le_connQuot hWL hx)
    rw [hsx]
    exact hinv hs
  have hcard : Nat.card (wImage 𝒢 hV p b n W) = hwfin.toFinset.card :=
    Nat.card_eq_card_finite_toFinset hwfin
  have hP : projectorNum qZ 𝒥Z W * SE = 0 := by
    rw [projectorNum, sub_mul, finsum_mem_eq_finite_toFinset_sum _ hwfin, Finset.sum_mul,
      Finset.sum_congr rfl fun x hx ↦ hterm x (hwfin.mem_toFinset.mp hx), Finset.sum_const, hcard,
      smul_mul_assoc, one_mul, natCast_zsmul, sub_self]
  -- `a_n S = 0`
  have hai : AbelianVariety.Hom.baseChange (imageProj qZ 𝒥Z W) Ω ≫
      AbelianVariety.Hom.baseChange (imageIncl qZ 𝒥Z W) Ω =
        AbelianVariety.End.toHom (projectorNum qZ 𝒥Z W) := by
    rw [← AbelianVariety.Hom.baseChange_comp, imageProj_imageIncl,
      ← AbelianVariety.End.toHom_baseChange, baseChange_smallE qZ 𝒥Z W hE]
  have hia : AbelianVariety.Hom.baseChange (imageIncl qZ 𝒥Z W) Ω ≫
      AbelianVariety.Hom.baseChange (imageProj qZ 𝒥Z W) Ω =
        AbelianVariety.mulBy _ (Nat.card (wImage 𝒢 hV p b n W)) := by
    rw [← AbelianVariety.Hom.baseChange_comp, imageIncl_imageProj,
      AbelianVariety.baseChange_mulBy]
  have hSa : AbelianVariety.End.toHom SE ≫
      AbelianVariety.Hom.baseChange (imageProj qZ 𝒥Z W) Ω = 1 := by
    refine Standard.hom_eq_one_of_pow_eq_one (Nat.card_pos (α := wImage 𝒢 hV p b n W)) ?_
    calc _ = (AbelianVariety.End.toHom SE ≫ AbelianVariety.Hom.baseChange (imageProj qZ 𝒥Z W) Ω) ≫
          AbelianVariety.Hom.baseChange (imageIncl qZ 𝒥Z W) Ω ≫
            AbelianVariety.Hom.baseChange (imageProj qZ 𝒥Z W) Ω := by
          rw [hia, AbelianVariety.mulBy_eq_zpow, AbelianVariety.Hom.comp_zpow, Category.comp_id,
            zpow_natCast]
      _ = AbelianVariety.End.toHom (projectorNum qZ 𝒥Z W * SE) ≫
          AbelianVariety.Hom.baseChange (imageProj qZ 𝒥Z W) Ω := by
          rw [AbelianVariety.End.toHom_mul, ← hai]
          simp only [Category.assoc]
      _ = 1 := by rw [hP, AbelianVariety.End.toHom_zero, AbelianVariety.Hom.one_comp]
  -- `S q^* q_* = S^{|G|}`
  have hSG : AbelianVariety.End.toHom SE ≫
      (∏ τ : rowDeck qZ χ, 𝒥Z.pushforwardAt 𝒥Z Ω τ.val.hom qZ.basePointΩ) =
        AbelianVariety.End.toHom SE ^ Fintype.card (rowDeck qZ χ) := by
    rw [comp_finsetProd, ← Finset.card_univ, ← Finset.prod_const]
    refine Finset.prod_congr rfl fun τ _ ↦ ?_
    obtain ⟨s, hs, hsτ⟩ := exists_of_mem_rowDeck qZ τ.2
    change AbelianVariety.End.toHom SE ≫
      AbelianVariety.End.toHom (𝒥Z.autAction Ω qZ.basePointΩ τ.val) = _
    rw [← hsτ, ← AbelianVariety.End.toHom_mul]
    exact congrArg AbelianVariety.End.toHom (hinv (rowSubgroup_le χ hs))
  have hqs : 𝒥Z.pushforwardAt 𝒥D Ω (baseChangeMap (rowMap qZ qD) Ω) qZ.basePointΩ ≫
      rowPullbackΩ qZ 𝒥Z qD 𝒥D =
        ∏ τ : rowDeck qZ χ, 𝒥Z.pushforwardAt 𝒥Z Ω τ.val.hom qZ.basePointΩ :=
    pushforwardAt_comp_pullbackAt 𝒥D 𝒥Z (isQuotient_rowMap qZ qD) qZ.basePointΩ
  have hsq : rowPullbackΩ qZ 𝒥Z qD 𝒥D ≫
      𝒥Z.pushforwardAt 𝒥D Ω (baseChangeMap (rowMap qZ qD) Ω) qZ.basePointΩ =
        𝟙 _ ^ Fintype.card (rowDeck qZ χ) :=
    pullbackAt_comp_pushforwardAt 𝒥D 𝒥Z (isQuotient_rowMap qZ qD) qZ.basePointΩ
  rw [rowPull, AbelianVariety.Hom.baseChange_comp, hpull]
  refine Standard.hom_eq_one_of_pow_eq_one (Fintype.card_pos (α := rowDeck qZ χ)) ?_
  calc _ = (rowPullbackΩ qZ 𝒥Z qD 𝒥D ≫
        𝒥Z.pushforwardAt 𝒥D Ω (baseChangeMap (rowMap qZ qD) Ω) qZ.basePointΩ) ≫
        AbelianVariety.End.toHom (deckNorm qD 𝒥D M) ≫ rowPullbackΩ qZ 𝒥Z qD 𝒥D ≫
          AbelianVariety.Hom.baseChange (imageProj qZ 𝒥Z W) Ω := by
        rw [hsq, npow_comp, Category.id_comp]
    _ = rowPullbackΩ qZ 𝒥Z qD 𝒥D ≫ (AbelianVariety.End.toHom SE ≫
        𝒥Z.pushforwardAt 𝒥D Ω (baseChangeMap (rowMap qZ qD) Ω) qZ.basePointΩ ≫
          rowPullbackΩ qZ 𝒥Z qD 𝒥D) ≫ AbelianVariety.Hom.baseChange (imageProj qZ 𝒥Z W) Ω := by
        rw [← reassoc_of% hnorm]
        simp only [Category.assoc]
    _ = rowPullbackΩ qZ 𝒥Z qD 𝒥D ≫ ((AbelianVariety.End.toHom SE ≫
        AbelianVariety.Hom.baseChange (imageProj qZ 𝒥Z W) Ω) ^ Fintype.card (rowDeck qZ χ)) := by
        rw [hqs, hSG, npow_comp]
    _ = 1 := by rw [hSa, one_pow, AbelianVariety.Hom.comp_one]

/-- If `rowSubgroup χ` is stable under `Aut(Ω/k)`, Galois conjugation by `σ ∈ Aut(Ω/k)` fixes
`q_χ^*`. It fixes `q_χ*`, which is defined over `k`, and permutes the deck group `G` of `q_χ`, so
it fixes `q_χ^* ∘ q_χ* = Σ_{τ ∈ G} τ_*`. Composing with `q_χ^*`, `q_χ* ∘ q_χ^* = |G|` gives
`|G| σ(q_χ^*) = |G| q_χ^*`, and the group of homomorphisms is torsion-free. -/
theorem galoisConjHomAV_rowPullbackΩ [CharZero k] [Finite (levelQuot 𝒥 z 𝒢 hV p b n)]
    (qZ : ZQuotient 𝒥 z 𝒢 Ω hV p b n) (𝒥Z : qZ.curve.AbelJacobiSystem) {χ : Row 𝒢 hV p b n}
    (qD : CoverQuotient 𝒥 z Ω (p ^ n) (rowSubgroup χ)) (𝒥D : qD.curve.AbelJacobiSystem)
    (hH : ∀ σ : Ω ≃ₐ[k] Ω, (rowSubgroup χ).map (torsionGalois 𝒥 σ (p ^ n)) ≤ rowSubgroup χ)
    (σ : Ω ≃ₐ[k] Ω) :
    galoisConjHomAV σ (rowPullbackΩ qZ 𝒥Z qD 𝒥D) = rowPullbackΩ qZ 𝒥Z qD 𝒥D := by
  classical
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  have := finite_rowDeck qZ χ
  let := Fintype.ofFinite (rowDeck qZ χ)
  let P := rowPullbackΩ qZ 𝒥Z qD 𝒥D
  let Q := 𝒥Z.pushforwardAt 𝒥D Ω (baseChangeMap (rowMap qZ qD) Ω) qZ.basePointΩ
  let Nm := ∏ τ : rowDeck qZ χ, 𝒥Z.pushforwardAt 𝒥Z Ω τ.val.hom qZ.basePointΩ
  have hqs : Q ≫ P = Nm := pushforwardAt_comp_pullbackAt 𝒥D 𝒥Z (isQuotient_rowMap qZ qD) _
  have hsq : P ≫ Q = 𝟙 _ ^ Fintype.card (rowDeck qZ χ) :=
    pullbackAt_comp_pushforwardAt 𝒥D 𝒥Z (isQuotient_rowMap qZ qD) _
  have hQ : galoisConjHomAV σ Q = Q := by
    simp only [Q]
    rw [← baseChange_pushforward 𝒥Z 𝒥D (rowMap qZ qD) Ω qZ.basePointΩ,
      galoisConjHomAV_baseChange]
  have hG (σ : Ω ≃ₐ[k] Ω) (τ) (hτ : τ ∈ rowDeck qZ χ) :
      galoisConjAut σ qZ.curve.toOver τ ∈ rowDeck qZ χ := by
    obtain ⟨s, hs, rfl⟩ := exists_of_mem_rowDeck qZ hτ
    rw [galoisConjAut_deck]
    exact deck_mem_rowDeck qZ (hH σ (AddSubgroup.mem_map_of_mem _ hs))
  have hNm : galoisConjHomAV σ Nm = Nm := by
    change galoisConjHomAV σ (∏ τ : rowDeck qZ χ,
        AbelianVariety.End.toHom (𝒥Z.autAction Ω qZ.basePointΩ τ.val)) =
      ∏ τ : rowDeck qZ χ, AbelianVariety.End.toHom (𝒥Z.autAction Ω qZ.basePointΩ τ.val)
    rw [← toHom_finsetSum, ← toHom_galoisConjEnd, ← galoisConjEndRing_apply, map_sum]
    simp_rw [galoisConjEndRing_apply, ← autAction_galoisConjAut]
    congr 1
    exact Fintype.sum_equiv (galoisConjSubgroup σ (rowDeck qZ χ) hG).toEquiv _ _ fun τ ↦ rfl
  have h₁ : Q ≫ galoisConjHomAV σ P = Q ≫ P := by
    calc Q ≫ galoisConjHomAV σ P = galoisConjHomAV σ (Q ≫ P) := by
          rw [galoisConjHomAV_comp, hQ]
      _ = Q ≫ P := by rw [hqs, hNm]
  have h₂ : galoisConjHomAV σ P ^ Fintype.card (rowDeck qZ χ) =
      P ^ Fintype.card (rowDeck qZ χ) := by
    have h := congrArg (P ≫ ·) h₁
    simp only [← Category.assoc, hsq, npow_comp, Category.id_comp] at h
    exact h
  refine div_eq_one.mp
    (Standard.hom_eq_one_of_pow_eq_one (Fintype.card_pos (α := rowDeck qZ χ)) ?_)
  rw [div_pow, h₂, div_self']

/-- **`q_χ^*` is defined over `k`** (`hq` of `splitisog`; splitlocal.tex l.106–113 and
l.161–163, where `s_χ = a_n q_χ^*` is a homomorphism over `k`): if `rowSubgroup χ` is stable
under `Aut(Ω/k)`, the pullback `rowPullbackΩ` along `q_χ : Z_n → D_{χ,n}` over `Ω` is the base
change of a homomorphism `J_{D_{χ,n}} → J'_n` over `k`.

Why it is true: `q_χ` and the base point of `Z_n` are defined over `k`, and `σ ∈ Aut(Ω/k)`
conjugates the deck transformation of `Z_n` by `t` to that by `σ t`
(`CoverQuotient.galoisConjAut_deck`); `σ` maps `rowSubgroup χ` onto itself, so it preserves the
deck group `rowDeck qZ χ` of `q_χ`, and hence fixes `q_χ^*`, which is characterized by
`π(y) ↦ Σ_{τ ∈ rowDeck} [τ y] - Σ_{τ ∈ rowDeck} [τ y₀]`. A homomorphism of abelian varieties
over the algebraically closed field `Ω ⊇ k` of characteristic `0` between base changes from `k`
that is fixed by `Aut(Ω/k)` is defined over `k` (rigidity and Galois descent, as in
`exists_smallE_descent`, which does this for endomorphisms).
Proof: from `galoisConjHomAV_rowPullbackΩ` and `exists_hom_of_galoisTensorHom_injective`. -/
theorem exists_baseChange_eq_rowPullbackΩ [CharZero k] [IsAlgClosed Ω]
    [Finite (levelQuot 𝒥 z 𝒢 hV p b n)] (qZ : ZQuotient 𝒥 z 𝒢 Ω hV p b n)
    (𝒥Z : qZ.curve.AbelJacobiSystem) {χ : Row 𝒢 hV p b n}
    (qD : CoverQuotient 𝒥 z Ω (p ^ n) (rowSubgroup χ)) (𝒥D : qD.curve.AbelJacobiSystem)
    (hH : ∀ σ : Ω ≃ₐ[k] Ω, (rowSubgroup χ).map (torsionGalois 𝒥 σ (p ^ n)) ≤ rowSubgroup χ) :
    ∃ g : 𝒥D.J ⟶ 𝒥Z.J, AbelianVariety.Hom.baseChange g Ω = rowPullbackΩ qZ 𝒥Z qD 𝒥D :=
  exists_hom_of_galoisTensorHom_injective (Standard.galoisTensorHom_injective k Ω) _
    (galoisConjHomAV_rowPullbackΩ qZ 𝒥Z qD 𝒥D hH)

end Setting

/-! ### Orbit representatives of rows -/

/-- Every finite group of rows has a set of representatives of the unit orbits of the rows selected
by `W'`: take one row in each orbit `(ℤ/p^b)ˣ χ` of a selected row `χ`. -/
theorem exists_isOrbitReps {A : Type*} [AddCommGroup A] [Finite A] {p : ℕ} [Fact p.Prime]
    {b : ℕ} (W' : AddSubgroup A) :
    ∃ R : Finset (A →+ ZMod (p ^ b)), RowCharacters.IsOrbitReps W' R := by
  classical
  have : NeZero (p ^ b) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have : Finite (A →+ ZMod (p ^ b)) :=
    Finite.of_injective (fun χ : A →+ ZMod (p ^ b) ↦ (χ : A → ZMod (p ^ b)))
      DFunLike.coe_injective
  let := Fintype.ofFinite (A →+ ZMod (p ^ b))
  let s : Setoid (A →+ ZMod (p ^ b)) :=
    { r := fun χ χ' ↦ ∃ u : (ZMod (p ^ b))ˣ, ∀ a, χ' a = u * χ a
      iseqv := ⟨fun _ ↦ ⟨1, fun _ ↦ (one_mul _).symm⟩,
        fun ⟨u, hu⟩ ↦ ⟨u⁻¹, fun a ↦ by rw [hu, ← mul_assoc, Units.inv_mul, one_mul]⟩,
        fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ⟨v * u, fun a ↦ by rw [hv, hu, Units.val_mul, mul_assoc]⟩⟩ }
  have hsel {χ χ' : A →+ ZMod (p ^ b)} (h : s.r χ χ') (hχ : RowCharacters.IsSelected W' χ) :
      RowCharacters.IsSelected W' χ' := by
    obtain ⟨u, hu⟩ := h
    obtain ⟨w, hw, hχw⟩ := hχ
    exact ⟨w, hw, by rw [hu]; exact fun h0 ↦ hχw ((Units.mul_right_eq_zero u).mp h0)⟩
  refine ⟨(Finset.univ.filter (RowCharacters.IsSelected W')).image
    (fun χ ↦ (Quotient.mk s χ).out), ⟨?_, ?_, ?_⟩⟩
  · intro χ₀ hχ₀
    obtain ⟨χ, hχ, rfl⟩ := Finset.mem_image.mp hχ₀
    exact hsel (s.iseqv.symm (Quotient.mk_out (s := s) χ)) (Finset.mem_filter.mp hχ).2
  · intro χ hχ
    exact ⟨(Quotient.mk s χ).out, Finset.mem_image.mpr
      ⟨χ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hχ⟩, rfl⟩, Quotient.mk_out (s := s) χ⟩
  · intro χ₀ hχ₀ χ₁ hχ₁ u hu
    obtain ⟨α, -, rfl⟩ := Finset.mem_image.mp hχ₀
    obtain ⟨β, -, rfl⟩ := Finset.mem_image.mp hχ₁
    have h : Quotient.mk s (Quotient.mk s α).out = Quotient.mk s (Quotient.mk s β).out :=
      Quotient.sound ⟨u, hu⟩
    rw [Quotient.out_eq, Quotient.out_eq] at h
    rw [h]

/-! ### The split isogeny with chosen rows -/

section Rows

variable {k : Type} [Field k] [CharZero k] {X : SmoothProjCurve k} {𝒥 : X.AbelJacobiSystem}
  {z : X.Point k} {O : ValuationSubring k} {𝒢 : GoodModels 𝒥 z O}
  {Ω : Type} [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] {V : ValuationSubring Ω}
  {hV : V.comap (algebraMap k Ω) = O} {p : ℕ} [Fact p.Prime] {b n : ℕ}

/-- **The split isogeny with chosen rows** (splitlocal.tex l.157–177): when `Aut(Ω/k)` acts
trivially on `T/p^b T` and preserves `L` and `W`, there are a set `R` of representatives of the
unit orbits of the selected rows and covers `D_{χ,n}` over `k` with
`Σ_{χ ∈ R} s_χ t_χ = [|A|/p^b · |W_{b,n}|]` on `B_n` (`splitisog`). -/
theorem exists_rows_sum_eq [Finite (levelQuot 𝒥 z 𝒢 hV p b n)] (hb : 1 ≤ b)
    (qZ : ZQuotient 𝒥 z 𝒢 Ω hV p b n) (𝒥Z : qZ.curve.AbelJacobiSystem)
    (W : Submodule ℤ_[p] (tate 𝒥 Ω p)) (hWL : W ≤ connected 𝒥 z 𝒢 hV p)
    (hL : ∀ σ : Ω ≃ₐ[k] Ω, ∀ t ∈ connected 𝒥 z 𝒢 hV p,
      galoisTate 𝒥 p σ t ∈ connected 𝒥 z 𝒢 hV p)
    (hW : ∀ σ : Ω ≃ₐ[k] Ω, ∀ w ∈ W, galoisTate 𝒥 p σ w ∈ W)
    (hsplit : ∀ σ : Ω ≃ₐ[k] Ω, ∀ t : tate 𝒥 Ω p,
      galoisTate 𝒥 p σ t - t ∈ ((p : ℤ_[p]) ^ b) • (⊤ : Submodule ℤ_[p] (tate 𝒥 Ω p))) :
    ∃ (R : Finset (Row 𝒢 hV p b n))
      (_ : ∀ χ ∈ R, RowCharacters.IsSelected (wSel 𝒢 hV p b n W) χ)
      (qD : ∀ χ : R, CoverQuotient 𝒥 z Ω (p ^ n) (rowSubgroup χ.1))
      (𝒥D : ∀ χ : R, (qD χ).curve.AbelJacobiSystem),
      ∑ χ : R, AbelianVariety.End.ofHom
          (rowPush qZ 𝒥Z W (qD χ) (𝒥D χ) ≫ rowPull qZ 𝒥Z W (qD χ) (𝒥D χ)) =
        ((Nat.card (connQuot 𝒢 hV p b n) / p ^ b * Nat.card (wImage 𝒢 hV p b n W) : ℕ) :
          AbelianVariety.End (imageAV qZ 𝒥Z W)) := by
  obtain ⟨R, hR⟩ := exists_isOrbitReps (p := p) (b := b) (wSel 𝒢 hV p b n W)
  have hH (χ : Row 𝒢 hV p b n) (σ : Ω ≃ₐ[k] Ω) :
      (rowSubgroup χ).map (torsionGalois 𝒥 σ (p ^ n)) ≤ rowSubgroup χ :=
    map_rowSubgroup_le σ (hL σ) (hsplit σ) χ
  let qD : ∀ χ : R, CoverQuotient 𝒥 z Ω (p ^ n) (rowSubgroup χ.1) := fun χ ↦
    (exists_coverQuotient 𝒥 z (pow_pos (Fact.out : p.Prime).pos n) (rowSubgroup χ.1)
      (hH χ.1)).some
  let 𝒥D : ∀ χ : R, (qD χ).curve.AbelJacobiSystem := fun χ ↦
    (exists_abelJacobiSystem (qD χ).curve).some
  exact ⟨R, hR.selected, qD, 𝒥D, splitisog hb qZ 𝒥Z W hWL (deckQuot_faithful qZ) R hR qD 𝒥D
    (exists_smallE_descent qZ 𝒥Z W hL hW)
    fun χ ↦ exists_baseChange_eq_rowPullbackΩ qZ 𝒥Z (qD χ) (𝒥D χ) (hH χ.1)⟩

end Rows

/-! ### Assembling special factorizations -/

/-- A finite family of factorizations of maps `u_c, v_c` with `Σ_c v_c u_c = p^a` combines into a
special factorization, indexed by the disjoint union of the index sets. -/
theorem hasSpecialFactorization_of_sum {K : Type} [Field K] {A : SAV.AbVar K}
    {O : ValuationSubring K} (𝒜 : A.GoodModel O) (p a : ℕ) {t : ℕ}
    (Y : Fin t → SAV.AbVar (AlgebraicClosure (IsLocalRing.ResidueField O)))
    {I : Type} [Fintype I] (r : I → ℕ) (l : ∀ c, Fin (r c) → Fin t)
    (h : ∀ (R : Type) [CommRing R] (f : AlgebraicClosure (IsLocalRing.ResidueField O) →+* R),
      ∃ (u : ∀ c, 𝒜.PointOf (f.comp (specialGeometric O)) →+
          (∀ i, Additive (specOver f ⟶ (Y (l c i)).sch)))
        (v : ∀ c, (∀ i, Additive (specOver f ⟶ (Y (l c i)).sch)) →+
          𝒜.PointOf (f.comp (specialGeometric O))),
        (∀ x, ∑ c, v c (u c x) = p ^ a • x) ∧
        ∀ (g : R →+* R) x, 𝒜.pointMap g rfl x = 0 →
          ∀ c i, Additive.ofMul (specOverMap g rfl ≫ (u c x i).toMul) = 0) :
    HasSpecialFactorization 𝒜 p a Y := by
  classical
  let e := Fintype.equivFin (Σ c, Fin (r c))
  refine ⟨Fintype.card (Σ c, Fin (r c)), fun j ↦ l (e.symm j).1 (e.symm j).2, fun R _ f ↦ ?_⟩
  obtain ⟨u, v, huv, hker⟩ := h R f
  let E := LinearEquiv.piCongrLeft' ℤ
    (fun x : Σ c, Fin (r c) ↦ Additive (specOver f ⟶ (Y (l x.1 x.2)).sch)) e
  let u₀ : 𝒜.PointOf (f.comp (specialGeometric O)) →+
      (∀ x : Σ c, Fin (r c), Additive (specOver f ⟶ (Y (l x.1 x.2)).sch)) :=
    AddMonoidHom.pi fun x ↦ (Pi.evalAddMonoidHom _ x.2).comp (u x.1)
  let v₀ : (∀ x : Σ c, Fin (r c), Additive (specOver f ⟶ (Y (l x.1 x.2)).sch)) →+
      𝒜.PointOf (f.comp (specialGeometric O)) :=
    ∑ c, (v c).comp (AddMonoidHom.pi fun i ↦
      Pi.evalAddMonoidHom (fun x : Σ c, Fin (r c) ↦ Additive (specOver f ⟶ (Y (l x.1 x.2)).sch))
        ⟨c, i⟩)
  refine ⟨E.toAddMonoidHom.comp u₀, v₀.comp E.symm.toAddMonoidHom, fun x ↦ ?_,
    fun g x hx j ↦ hker g x hx (e.symm j).1 (e.symm j).2⟩
  have hc (c : I) : ((v c).comp (AddMonoidHom.pi fun i ↦
      Pi.evalAddMonoidHom (fun x : Σ c, Fin (r c) ↦ Additive (specOver f ⟶ (Y (l x.1 x.2)).sch))
        ⟨c, i⟩)) (u₀ x) = v c (u c x) := rfl
  change v₀ (E.symm (E (u₀ x))) = p ^ a • x
  rw [LinearEquiv.symm_apply_apply, AddMonoidHom.finsetSum_apply]
  exact (Finset.sum_congr rfl fun c _ ↦ hc c).trans (huv x)

/-- Composition with a homomorphism of models commutes with base change of points. -/
theorem pointMap_pointHom {K : Type} [Field K] {A D : SAV.AbVar K} {O : ValuationSubring K}
    (𝒜 : A.GoodModel O) (𝒟 : D.GoodModel O) (F : 𝒜.sch ⟶ 𝒟.sch) [IsMonHom F]
    {S S' : Type} [CommRing S] [CommRing S'] {f : O →+* S} {f' : O →+* S'} (g : S →+* S')
    (h : g.comp f = f') (x : 𝒜.PointOf f) :
    𝒟.pointMap g h (𝒜.pointHom 𝒟 f F x) = 𝒜.pointHom 𝒟 f' F (𝒜.pointMap g h x) := by
  change Additive.ofMul (specOverMap g h ≫ Additive.toMul x ≫ F) =
    Additive.ofMul ((specOverMap g h ≫ Additive.toMul x) ≫ F)
  rw [Category.assoc]

/-- `Σ_c G_c F_c = [m]` on a model gives `Σ_c G_c (F_c x) = m x` on its points. -/
theorem sum_pointHom_pointHom {K : Type} [Field K] {A : SAV.AbVar K} {O : ValuationSubring K}
    (𝒜 : A.GoodModel O) {I : Type} [Fintype I] {D : I → SAV.AbVar K}
    (𝒟 : ∀ c, (D c).GoodModel O) (F : ∀ c, 𝒜.sch ⟶ (𝒟 c).sch) (G : ∀ c, (𝒟 c).sch ⟶ 𝒜.sch)
    [∀ c, IsMonHom (F c)] [∀ c, IsMonHom (G c)] {m : ℕ} (h : ∏ c, (F c ≫ G c) = 𝟙 𝒜.sch ^ m)
    {S : Type} [CommRing S] (g : O →+* S) (x : 𝒜.PointOf g) :
    ∑ c, (𝒟 c).pointHom 𝒜 g (G c) (𝒜.pointHom (𝒟 c) g (F c) x) = m • x := by
  have h' : Additive.ofMul (Additive.toMul x ≫ ∏ c, (F c ≫ G c)) = m • x := by
    rw [h, comp_monPow, Category.comp_id, ofMul_pow]; rfl
  rw [← h', SmoothProjCurve.comp_prod, ofMul_prod]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  change Additive.ofMul ((Additive.toMul x ≫ F c) ≫ G c) = _
  rw [Category.assoc]

/-- **Special factorization from splittings of the factors** (splitlocal.tex l.179–183). Let
`F_c : 𝒜 → 𝒟_c` and `G_c : 𝒟_c → 𝒜` be homomorphisms of models with `Σ_c G_c F_c = [p^a]`. If the
points of each `𝒟_c` over the geometric special fibre split as `ι_Z π_Z + π_C`, where `π_Z` maps
to a product of the `Y_j`, kills the points reducing to zero, and `G_c` kills the image of `π_C`,
then `u_c = π_Z F_c` and `v_c = G_c ι_Z` make a special factorization of `𝒜`. -/
theorem hasSpecialFactorization_of_splitting {K : Type} [Field K] {A : SAV.AbVar K}
    {O : ValuationSubring K} (𝒜 : A.GoodModel O) (p a : ℕ) {t : ℕ}
    (Y : Fin t → SAV.AbVar (AlgebraicClosure (IsLocalRing.ResidueField O)))
    {I : Type} [Fintype I] {D : I → SAV.AbVar K} (𝒟 : ∀ c, (D c).GoodModel O)
    (F : ∀ c, 𝒜.sch ⟶ (𝒟 c).sch) (G : ∀ c, (𝒟 c).sch ⟶ 𝒜.sch) [∀ c, IsMonHom (F c)]
    [∀ c, IsMonHom (G c)] (hFG : ∏ c, (F c ≫ G c) = 𝟙 𝒜.sch ^ (p ^ a))
    (r : I → ℕ) (l : ∀ c, Fin (r c) → Fin t)
    (h : ∀ (R : Type) [CommRing R] (f : AlgebraicClosure (IsLocalRing.ResidueField O) →+* R)
      (c : I), ∃ (πZ : (𝒟 c).PointOf (f.comp (specialGeometric O)) →+
          (∀ i, Additive (specOver f ⟶ (Y (l c i)).sch)))
        (ιZ : (∀ i, Additive (specOver f ⟶ (Y (l c i)).sch)) →+
          (𝒟 c).PointOf (f.comp (specialGeometric O)))
        (πC : (𝒟 c).PointOf (f.comp (specialGeometric O)) →+
          (𝒟 c).PointOf (f.comp (specialGeometric O))),
        (∀ x, ιZ (πZ x) + πC x = x) ∧
        (∀ (g : R →+* R) x, (𝒟 c).pointMap g rfl x = 0 →
          ∀ i, Additive.ofMul (specOverMap g rfl ≫ (πZ x i).toMul) = 0) ∧
        ∀ x, Additive.ofMul (Additive.toMul (πC x) ≫ G c) = 0) :
    HasSpecialFactorization 𝒜 p a Y := by
  refine hasSpecialFactorization_of_sum 𝒜 p a Y r l fun R _ f ↦ ?_
  choose πZ ιZ πC hsx hker hcen using h R f
  refine ⟨fun c ↦ (πZ c).comp (𝒜.pointHom (𝒟 c) _ (F c)),
    fun c ↦ ((𝒟 c).pointHom 𝒜 _ (G c)).comp (ιZ c), fun x ↦ ?_, fun g x hx c i ↦ ?_⟩
  · rw [← sum_pointHom_pointHom 𝒜 𝒟 F G hFG _ x]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp only [AddMonoidHom.comp_apply]
    rw [eq_sub_of_add_eq (hsx c _), map_sub]
    exact sub_eq_self.mpr (hcen c _)
  · refine hker c g _ ?_ i
    rw [pointMap_pointHom, hx, map_zero]

/-- **Extending a split isogeny to good models** (splitlocal.tex l.181–183): if
`Σ_c s_c t_c = [m]` on `B`, with `m > 0`, and each `D_c` has a good model `𝒟_c` over `O ⊆ L`,
then so has `B_L` (`Standard.hasGoodReduction_of_sum_comp_eq`), and the extensions `F_c`, `G_c`
of `t_c`, `s_c` satisfy `Σ_c G_c F_c = [m]` on the model, by uniqueness of extensions. -/
theorem exists_goodModel_prod_eq {K : Type} [Field K] {L : Type} [Field L] [Algebra K L]
    {O : ValuationSubring L} [IsDiscreteValuationRing O] {B : AbelianVariety K} {I : Type}
    [Fintype I] {D : I → AbelianVariety K} (t : ∀ c, B ⟶ D c) (s : ∀ c, D c ⟶ B) {m : ℕ}
    (hm : 0 < m) (h : ∑ c, AbelianVariety.End.ofHom (t c ≫ s c) = (m : AbelianVariety.End B))
    (𝒟 : ∀ c, (ofTC ((D c).baseChange L)).GoodModel O) :
    ∃ (𝒜 : (ofTC (B.baseChange L)).GoodModel O) (F : ∀ c, 𝒜.sch ⟶ (𝒟 c).sch)
      (G : ∀ c, (𝒟 c).sch ⟶ 𝒜.sch), (∀ c, IsMonHom (F c)) ∧
      (∀ c, (𝒟 c).IsExtension 𝒜 (AbelianVariety.Hom.baseChange (s c) L) (G c)) ∧
      ∏ c, (F c ≫ G c) = 𝟙 𝒜.sch ^ m := by
  have hL : ∑ c, AbelianVariety.End.ofHom (AbelianVariety.Hom.baseChange (t c) L ≫
      AbelianVariety.Hom.baseChange (s c) L) = (m : AbelianVariety.End (B.baseChange L)) := by
    have h' := congrArg (AbelianVariety.End.baseChange B L) h
    rw [map_sum, map_natCast] at h'
    simpa only [AbelianVariety.End.baseChange_ofHom, AbelianVariety.Hom.baseChange_comp] using h'
  obtain ⟨𝒜⟩ := Standard.hasGoodReduction_of_sum_comp_eq O
    (fun c ↦ AbelianVariety.Hom.baseChange (t c) L)
    (fun c ↦ AbelianVariety.Hom.baseChange (s c) L) hm hL fun c ↦ ⟨𝒟 c⟩
  choose F hF _ using fun c ↦
    𝒜.existsUnique_isExtension (𝒟 c) (AbelianVariety.Hom.baseChange (t c) L)
  choose G hG _ using fun c ↦
    (𝒟 c).existsUnique_isExtension 𝒜 (AbelianVariety.Hom.baseChange (s c) L)
  refine ⟨𝒜, F, G, fun c ↦ (hF c).1, hG, ?_⟩
  have h1 := SAV.AbVar.GoodModel.IsExtension.prod Finset.univ fun c ↦ (hF c).comp (hG c)
  have h3 : ∏ c, (AbelianVariety.Hom.baseChange (t c) L ≫ AbelianVariety.Hom.baseChange (s c) L) =
      𝟙 (B.baseChange L) ^ m := by
    have h := congrArg AbelianVariety.End.toHom hL
    simpa only [toHom_finsetSum, AbelianVariety.End.toHom_ofHom,
      AbelianVariety.End.toHom_natCast] using h
  have h1' : 𝒜.IsExtension 𝒜 (𝟙 (B.baseChange L) ^ m) (∏ c, (F c ≫ G c)) :=
    Eq.subst (motive := fun f ↦ 𝒜.IsExtension 𝒜 f (∏ c, (F c ≫ G c))) h3 h1
  exact h1'.unique (𝒜.isExtension_id.pow m)

open scoped CategoryTheory.Obj in
/-- **Transport along an isomorphism** (splitlocal.tex l.115–117, passing to the common field of
definition): for fields `k ⊆ K ⊆ E` and an isomorphism `B' ≅ B_K`, a good model of `B'_E` with a
special factorization is one of `B_E`, through `B'_E ≅ (B_K)_E ≅ B_E`. -/
theorem exists_hasSpecialFactorization_of_iso {k K E : Type} [Field k] [Field K] [Field E]
    [Algebra k K] [Algebra K E] [Algebra k E] [IsScalarTower k K E] {O : ValuationSubring E}
    {B : AbelianVariety k} {B' : AbelianVariety K} (φ : B' ≅ B.baseChange K) {p a t : ℕ}
    {Y : Fin t → SAV.AbVar (AlgebraicClosure (IsLocalRing.ResidueField O))}
    (𝒜' : (ofTC (B'.baseChange E)).GoodModel O) (h : HasSpecialFactorization 𝒜' p a Y) :
    ∃ 𝒜 : ((ofTC B).baseChange E).GoodModel O, HasSpecialFactorization 𝒜 p a Y := by
  let ψ : B'.baseChange E ≅ B.baseChange E :=
    (AbelianVariety.baseChangeFunctor E).mapIso φ ≪≫ avTowerIso K E B
  let 𝒜 : ((ofTC B).baseChange E).GoodModel O :=
    { sch := 𝒜'.sch
      generic := 𝒜'.generic ≪≫ AbelianVariety.Hom.toOverFunctor.mapIso ψ
      isMonHom_generic := by
        let g : (ofTC (B'.baseChange E)).sch ⟶ ((ofTC B).baseChange E).sch :=
          AbelianVariety.Hom.toOverHom ψ.hom
        have : IsMonHom g := (inferInstance : IsMonHom (AbelianVariety.Hom.toOverHom ψ.hom))
        change IsMonHom (𝒜'.generic.hom ≫ g)
        infer_instance }
  exact ⟨𝒜, h⟩

/-! ### The pieces over `ℂ_p` -/

section Padic

variable (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [CharZero k] [Algebra ℚ_[p] k]
  [FiniteDimensional ℚ_[p] k] [Algebra k ℂ_[p]] [IsScalarTower ℚ_[p] k ℂ_[p]]

/-- **The norm of `L_n` is defined over `K`** (splitlocal.tex l.150–153 and l.179–181): on a
quotient `D = C_n / H` over `K ⊆ ℂ_p`, the norm `Σ_{t ∈ L_n} [t]` on `(J_D)_{ℂ_p}` is the base
change of an endomorphism of `J_D`.

Proof: `σ ∈ Aut(ℂ_p/K)` conjugates `[t]` to `[σ t]` (`galoisConjAut_deck`,
`autAction_galoisConjAut`) and permutes `L_n`, since `L` is Galois stable
(`GoodModel.map_mem_connectedTate_padic`). So the norm is Galois invariant, and it descends
(`exists_end_of_galoisTensorHom_injective`). -/
theorem exists_baseChange_eq_deckNorm (K : IntermediateField k ℂ_[p]) [FiniteDimensional k K]
    {X : SmoothProjCurve K} {𝒥 : X.AbelJacobiSystem} {z : X.Point K}
    (𝒢 : GoodModels 𝒥 z (placeSubring p (algebraMap K ℂ_[p]))) (n : ℕ)
    {H : AddSubgroup (Torsion 𝒥 ℂ_[p] (p ^ n))} (qD : CoverQuotient 𝒥 z ℂ_[p] (p ^ n) H)
    (𝒥D : qD.curve.AbelJacobiSystem) :
    ∃ ν : AbelianVariety.End 𝒥D.J, AbelianVariety.End.baseChange 𝒥D.J ℂ_[p] ν =
      deckNorm qD 𝒥D (subgroupOf 𝒥 p (connected 𝒥 z 𝒢 (comap_padicComplexInt p) p) n) := by
  have : IsScalarTower ℚ_[p] K ℂ_[p] := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : FiniteDimensional ℚ_[p] K := Module.Finite.trans k K
  set M := subgroupOf 𝒥 p (connected 𝒥 z 𝒢 (comap_padicComplexInt p) p) n
  -- `M` is stable under `Aut(ℂ_p/K)`, since `L` is
  have hM (σ : ℂ_[p] ≃ₐ[K] ℂ_[p]) {t : Torsion 𝒥 ℂ_[p] (p ^ n)} (ht : t ∈ M) :
      torsionGalois 𝒥 σ (p ^ n) t ∈ M := by
    obtain ⟨l, hl, rfl⟩ := ht
    exact ⟨galoisTate 𝒥 p σ l,
      𝒢.jac.map_mem_connectedTate_padic p (comap_padicComplexInt p) σ hl,
      torsionPoint_galoisTate σ l⟩
  have hinv (σ : ℂ_[p] ≃ₐ[K] ℂ_[p]) (t : Torsion 𝒥 ℂ_[p] (p ^ n)) :
      torsionGalois 𝒥 σ.symm (p ^ n) (torsionGalois 𝒥 σ (p ^ n) t) = t := by
    apply Subtype.ext
    change (ofTC 𝒥.J).map _ ((ofTC 𝒥.J).map _ (t : (ofTC 𝒥.J).Point ℂ_[p])) =
      (t : (ofTC 𝒥.J).Point ℂ_[p])
    rw [← SAV.AbVar.map_comp, show (AlgHom.restrictScalars K (σ.symm : ℂ_[p] →ₐ[K] ℂ_[p])).comp
      (AlgHom.restrictScalars K (σ : ℂ_[p] →ₐ[K] ℂ_[p])) = AlgHom.id K ℂ_[p] from
        AlgHom.ext σ.symm_apply_apply, SAV.AbVar.map_id]
  refine exists_end_of_galoisTensorHom_injective (Standard.galoisTensorHom_injective K ℂ_[p])
    𝒥D.J _ fun σ ↦ ?_
  -- `σ` permutes the deck translations by `M`
  let e : M → M := fun t ↦ ⟨torsionGalois 𝒥 σ (p ^ n) t, hM σ t.2⟩
  let e' : M → M := fun t ↦ ⟨torsionGalois 𝒥 σ.symm (p ^ n) t, hM σ.symm t.2⟩
  have hinv' (t : Torsion 𝒥 ℂ_[p] (p ^ n)) :
      torsionGalois 𝒥 σ (p ^ n) (torsionGalois 𝒥 σ.symm (p ^ n) t) = t := by
    simpa using hinv σ.symm t
  have he : Function.Bijective e := Function.bijective_iff_has_inverse.mpr
    ⟨e', fun t ↦ Subtype.ext (hinv σ t), fun t ↦ Subtype.ext (hinv' t)⟩
  rw [deckNorm, AddEquivClass.map_finsum]
  refine finsum_eq_of_bijective e he fun t ↦ ?_
  rw [galoisConjEndRing_apply, ← SmoothProjCurve.AbelJacobiSystem.autAction_galoisConjAut,
    galoisConjAut_deck]

omit [CharZero k] in
open CpExt in
open scoped CategoryTheory.Obj in
/-- **Moving a splitting to a longer list, with `ε [|M|] = Ν₀ ε`** (the step from one row to all
rows in `exists_specialFibre_splitting`): let the geometric special fibre `𝒟₀` of a good model `𝒟`
of `J_E` split through a list `Y`, with homomorphisms `φ_i`, `ψ_i` and `Σ_i ψ_i φ_i + ε = 1`, such
that `ε [d] = Ν₀ ρ` for some `d > 0` and `ρ` whenever `Ν` extends `ν_E` and `ν` has base change the
norm `Σ_{t ∈ M} [t]`. Then `𝒟₀` splits in the same way through every list `Y'` that contains `Y`
(`Y' (c i) = Y i`), now with `ε [|M|] = Ν₀ ε` (`pow_comp_eq_comp_of_deckNorm`; `ε` is a
homomorphism by `GoodModel.isMonHom_of_prod_mul_eq_id`). -/
theorem exists_splitting_of_exists_splitting {K E : IntermediateField k ℂ_[p]}
    [FiniteDimensional k E] [Algebra K E] {X : SmoothProjCurve K} {𝒥 : X.AbelJacobiSystem}
    {z : X.Point K} {N : ℕ} {H : AddSubgroup (Torsion 𝒥 ℂ_[p] N)}
    {qD : CoverQuotient 𝒥 z ℂ_[p] N H} {𝒥D : qD.curve.AbelJacobiSystem}
    {M : AddSubgroup (Torsion 𝒥 ℂ_[p] N)} [Finite M] {t T : ℕ}
    {Y : Fin t → SAV.AbVar (AlgebraicClosure (IsLocalRing.ResidueField (intSubring p E)))}
    {Y' : Fin T → SAV.AbVar (AlgebraicClosure (IsLocalRing.ResidueField (intSubring p E)))}
    (c : Fin t → Fin T) (hc : ∀ i, Y' (c i) = Y i)
    (h : ∃ (𝒟 : (ofTC (𝒥D.J.baseChange E)).GoodModel (intSubring p E)) (r : ℕ)
      (l : Fin r → Fin t) (φ : ∀ i, 𝒟.specialFibre ⟶ (Y (l i)).sch)
      (ψ : ∀ i, (Y (l i)).sch ⟶ 𝒟.specialFibre) (ε : 𝒟.specialFibre ⟶ 𝒟.specialFibre),
      (∀ i, IsMonHom (φ i)) ∧ (∀ i, IsMonHom (ψ i)) ∧ (∏ i, φ i ≫ ψ i) * ε = 𝟙 _ ∧
      ∀ ν : AbelianVariety.End 𝒥D.J,
        AbelianVariety.End.baseChange 𝒥D.J ℂ_[p] ν = deckNorm qD 𝒥D M →
        ∀ Ν : 𝒟.sch ⟶ 𝒟.sch,
          𝒟.IsExtension 𝒟 (AbelianVariety.Hom.baseChange (AbelianVariety.End.toHom ν) E) Ν →
          ∃ (ρ : 𝒟.specialFibre ⟶ 𝒟.specialFibre) (d : ℕ), 0 < d ∧
            ((𝟙 𝒟.specialFibre) ^ d) ≫ ε =
              ρ ≫ (Over.pullback (specialPoint (intSubring p E))).map Ν) :
    ∃ (𝒟 : (ofTC (𝒥D.J.baseChange E)).GoodModel (intSubring p E)) (r : ℕ)
      (l : Fin r → Fin T) (φ : ∀ i, 𝒟.specialFibre ⟶ (Y' (l i)).sch)
      (ψ : ∀ i, (Y' (l i)).sch ⟶ 𝒟.specialFibre) (ε : 𝒟.specialFibre ⟶ 𝒟.specialFibre),
      (∀ i, IsMonHom (φ i)) ∧ (∀ i, IsMonHom (ψ i)) ∧ (∏ i, φ i ≫ ψ i) * ε = 𝟙 _ ∧
      ∀ ν : AbelianVariety.End 𝒥D.J,
        AbelianVariety.End.baseChange 𝒥D.J ℂ_[p] ν = deckNorm qD 𝒥D M →
        ∀ Ν : 𝒟.sch ⟶ 𝒟.sch,
          𝒟.IsExtension 𝒟 (AbelianVariety.Hom.baseChange (AbelianVariety.End.toHom ν) E) Ν →
          ∃ m, 0 < m ∧ ((𝟙 𝒟.specialFibre) ^ m) ≫ ε =
            ε ≫ (Over.pullback (specialPoint (intSubring p E))).map Ν := by
  have := isDiscreteValuationRing_intSubring_of_finiteDimensional p E
  choose 𝒟 r l φ ψ ε hφ hψ h hN using h
  -- move the factors along `Y (l i) = Y' (c (l i))`
  have htr (A B : SAV.AbVar (AlgebraicClosure (IsLocalRing.ResidueField (intSubring p E))))
      (hAB : A = B) :
      ∃ (f : A.sch ⟶ B.sch) (g : B.sch ⟶ A.sch), IsMonHom f ∧ IsMonHom g ∧ f ≫ g = 𝟙 _ := by
    subst hAB
    exact ⟨𝟙 _, 𝟙 _, inferInstance, inferInstance, Category.id_comp _⟩
  choose f g hf hg hfg using fun i ↦ htr _ _ (hc (l i)).symm
  have := 𝒟.isMonHom_of_prod_mul_eq_id Finset.univ (fun i ↦ by
    have := hφ i
    have := hψ i
    infer_instance) h
  refine ⟨𝒟, r, fun i ↦ c (l i), fun i ↦ φ i ≫ f i, fun i ↦ g i ≫ ψ i, ε,
    fun i ↦ ?_, fun i ↦ ?_, ?_, fun ν hν Ν hΝ ↦ ?_⟩
  · have := hφ i
    have := hf i
    infer_instance
  · have := hψ i
    have := hg i
    infer_instance
  · have hi (i : Fin r) : (φ i ≫ f i) ≫ g i ≫ ψ i = φ i ≫ ψ i :=
      (Category.assoc (φ i) (f i) (g i ≫ ψ i)).trans (congrArg (φ i ≫ ·)
        ((Category.assoc (f i) (g i) (ψ i)).symm.trans
          ((congrArg (· ≫ ψ i) (hfg i)).trans (Category.id_comp (ψ i)))))
    exact (congrArg (· * ε) (Finset.prod_congr rfl fun i _ ↦ hi i)).trans h
  · choose ρ d hd hρ using hN ν hν Ν hΝ
    exact ⟨_, @Nat.card_pos _ ⟨0⟩ _, pow_comp_eq_comp_of_deckNorm hν hΝ hd hρ⟩

open MonoidalCategory in
/-- **Regrouping a splitting of a commutative group scheme over `κ = κ̄`** (step (e) of #1977).
Let `D` carry homomorphisms `φ_i : D → B_i` and `ψ_i : B_i → D` to abelian varieties, with
`Σ_i ψ_i φ_i = 1`, where every `B_i` other than `B_{i₀}` is one of the `Y_l`. Then `D` splits
as `ε + Σ_a ψ'_a φ'_a = 1` with factors among the `Y_l` and `ε = ψ_{i₀} φ_{i₀}`. If an
endomorphism `N` of `D` satisfies `N ψ_{i₀} = m ψ_{i₀}` with `m ≠ 0`, then every `κ`-point of
the image of `ε` is the image under `N` of a `κ`-point: write `φ_{i₀} x = m x'` in the divisible
group `B_{i₀}(κ)`; then `ε x = m ψ_{i₀} x' = N ψ_{i₀} x'`. -/
theorem exists_regroup_splitting {κ' : Type} [Field κ'] [IsAlgClosed κ']
    {D : Over (Spec (.of κ'))} {_ : MonObj D} {_ : IsCommMonObj D} {I : Type} [Fintype I]
    (i₀ : I) (B : I → SAV.AbVar κ') {t : ℕ} (Y : Fin t → SAV.AbVar κ')
    (hB : ∀ i, i ≠ i₀ → ∃ l, B i = Y l) (φ : ∀ i, D ⟶ (B i).sch) (ψ : ∀ i, (B i).sch ⟶ D)
    (hφ : ∀ i, IsMonHom (φ i)) (hψ : ∀ i, IsMonHom (ψ i)) (hprod : ∏ i, (φ i ≫ ψ i) = 𝟙 _) :
    ∃ (r : ℕ) (l : Fin r → Fin t) (φ' : ∀ a, D ⟶ (Y (l a)).sch) (ψ' : ∀ a, (Y (l a)).sch ⟶ D)
      (ε : D ⟶ D), (∀ a, IsMonHom (φ' a)) ∧ (∀ a, IsMonHom (ψ' a)) ∧
      (∏ a, φ' a ≫ ψ' a) * ε = 𝟙 _ ∧
      ∀ m : ℕ, m ≠ 0 → ∀ N : D ⟶ D, ψ i₀ ≫ N = ψ i₀ ^ m →
        ∀ x : 𝟙_ (Over (Spec (.of κ'))) ⟶ D, ∃ y : 𝟙_ (Over (Spec (.of κ'))) ⟶ D,
          x ≫ ε = y ≫ N := by
  classical
  let I' := {i : I // i ≠ i₀}
  let e' : Fin (Fintype.card I') ≃ I' := (Fintype.equivFin I').symm
  choose l hl using fun i' : I' ↦ hB i'.1 i'.2
  have htr (A A' : SAV.AbVar κ') (hAA : A = A') :
      ∃ (f : A.sch ⟶ A'.sch) (g : A'.sch ⟶ A.sch), IsMonHom f ∧ IsMonHom g ∧ f ≫ g = 𝟙 _ := by
    subst hAA
    exact ⟨𝟙 _, 𝟙 _, inferInstance, inferInstance, Category.id_comp _⟩
  choose f g hf hg hfg using fun a ↦ htr _ _ (hl (e' a))
  refine ⟨Fintype.card I', fun a ↦ l (e' a), fun a ↦ φ (e' a).1 ≫ f a,
    fun a ↦ g a ≫ ψ (e' a).1, φ i₀ ≫ ψ i₀, fun a ↦ ?_, fun a ↦ ?_, ?_, ?_⟩
  · have := hφ (e' a).1
    have := hf a
    infer_instance
  · have := hψ (e' a).1
    have := hg a
    infer_instance
  · have hi (a : Fin (Fintype.card I')) :
        (φ (e' a).1 ≫ f a) ≫ g a ≫ ψ (e' a).1 = φ (e' a).1 ≫ ψ (e' a).1 := by
      rw [Category.assoc, ← Category.assoc (f a), hfg a, Category.id_comp]
    rw [Finset.prod_congr rfl (fun a _ ↦ hi a),
      Equiv.prod_comp e' (fun i' : I' ↦ φ i'.1 ≫ ψ i'.1), ← hprod,
      ← Fintype.prod_subtype_mul_prod_subtype (fun i : I ↦ i ≠ i₀)]
    congr 1
    exact (Fintype.prod_eq_single (f := fun i : {i : I // ¬ i ≠ i₀} ↦ φ i.1 ≫ ψ i.1)
      ⟨i₀, not_not.mpr rfl⟩ (fun x hx ↦ absurd (Subtype.ext (not_not.mp x.2)) hx)).symm
  · intro m hm N hψN x
    let eS : SAV.spec κ' κ' ≅ 𝟙_ (Over (Spec (.of κ'))) := Over.isoMk (Iso.refl _) (by simp)
    obtain ⟨y, hy⟩ := (B i₀).nsmul_surjective_of_isAlgClosed hm
      (Additive.ofMul (eS.hom ≫ x ≫ φ i₀))
    let y₁ : SAV.spec κ' κ' ⟶ (B i₀).sch := y
    have hy' : y₁ ^ m = eS.hom ≫ x ≫ φ i₀ := hy
    have := hψ i₀
    refine ⟨eS.inv ≫ y₁ ≫ ψ i₀, ?_⟩
    calc x ≫ φ i₀ ≫ ψ i₀ = eS.inv ≫ (eS.hom ≫ x ≫ φ i₀) ≫ ψ i₀ := by simp
      _ = eS.inv ≫ y₁ ≫ ψ i₀ ^ m := by
        rw [← hy', MonObj.pow_comp, comp_monPow y₁ (ψ i₀)]
      _ = (eS.inv ≫ y₁ ≫ ψ i₀) ≫ N := by simp only [Category.assoc, hψN]

set_option maxHeartbeats 400000 in
open CpExt MonoidalCategory in
open scoped CategoryTheory.Obj in
/-- **S1 and step (e) for one cover** (assembly of #1977). For one quotient
`D = C_n / H` over `K`, valuations `ws` of its function field `F` over `ℂ_p` as produced by
`exists_residueValuations_of_isPullback`, with central `w₀`, and curves `C_w` over `κ̄_E` with
function fields `κ(w)` whose Jacobians are among `Y` for `w ≠ w₀`: S1
(`Standard.exists_goodModel_specialFibre_splitting`) gives the good model of `J_{D,E}` and the
splitting of its special fibre, and the norm over `L_n` has the central factor in its image. -/
theorem exists_specialFibre_splitting_of_residueCurves (K : IntermediateField k ℂ_[p])
    [FiniteDimensional k K] {X : SmoothProjCurve K} (𝒥 : X.AbelJacobiSystem) (z : X.Point K)
    (𝒢 : GoodModels 𝒥 z (placeSubring p (algebraMap K ℂ_[p]))) {n : ℕ}
    {H : AddSubgroup (Torsion 𝒥 ℂ_[p] (p ^ n))} (qD : CoverQuotient 𝒥 z ℂ_[p] (p ^ n) H)
    (𝒥D : qD.curve.AbelJacobiSystem) (E : IntermediateField k ℂ_[p]) [FiniteDimensional k E]
    [Algebra K E] [IsScalarTower K E ℂ_[p]]
    {FK : Type} [Field FK] [Algebra K FK] (hFK : IsCurveFunctionField K FK)
    (ηK : SAV.spec K FK ⟶ qD.curve.toOver) (hηK : Flat ηK.left ∧ Mono ηK.left)
    {F : Type} [Field F] [Algebra ℂ_[p] F] [Algebra FK F] [IsScalarTower K FK F]
    (hF : IsCurveFunctionField ℂ_[p] F)
    (hgen : IntermediateField.adjoin ℂ_[p] (Set.range (algebraMap FK F)) = ⊤)
    (ηΩ : SAV.spec ℂ_[p] F ⟶ qD.curve.baseChange ℂ_[p]) (hηΩ : Flat ηΩ.left ∧ Mono ηΩ.left)
    (hηΩη : ηΩ.left ≫ Limits.pullback.fst _ _ =
      Spec.map (CommRingCat.ofHom (algebraMap FK F)) ≫ ηK.left)
    {FE : Type} [Field FE] [Algebra E FE] [Algebra FE F] [IsScalarTower E FE F]
    (hFE : Set.range (algebraMap FE F) =
      (Subfield.closure (Set.range (algebraMap FK F) ∪ Set.range (algebraMap E F)) : Set F))
    (ws : Finset (OverInt p F)) (w₀ : OverInt p F) (hw₀ : w₀ ∈ ws)
    (hwκ : ∀ w ∈ ws, TauCeti.IsFunctionField (κ p) (IsLocalRing.ResidueField w.1))
    (hgenus : ∑ w ∈ ws, TauCeti.genus (κ p) (IsLocalRing.ResidueField w.1) =
      TauCeti.genus ℂ_[p] F)
    (hgF : 2 ≤ TauCeti.genus ℂ_[p] F) (hdef : ∀ w ∈ ws, Standard.IsDefinedOver E FE w.1 w.2)
    (hdeck : ∀ t ∈ subgroupOf 𝒥 p (connected 𝒥 z 𝒢 (comap_padicComplexInt p) p) n,
      ∃ τF : F ≃ₐ[ℂ_[p]] F,
        ηΩ ≫ (qD.deck (Multiplicative.ofAdd t)).hom = SAV.specMap τF.toAlgHom ≫ ηΩ ∧
        w₀.1.comap (τF : F →+* F) = w₀.1 ∧ ∀ x ∈ w₀.1, w₀.1.valuation (τF x - x) < 1)
    (j : AlgebraicClosure (IsLocalRing.ResidueField (intSubring p E)) →+*
      IsLocalRing.ResidueField (PadicComplexInt p))
    (hj : j.comp (specialGeometric (intSubring p E)) =
      residueMap (Standard.comap_padicComplexInt_intSubring E))
    (C : {w // w ∈ ws} → SmoothProjCurve (AlgebraicClosure (IsLocalRing.ResidueField
      (intSubring p E))))
    (𝒥C : ∀ i, (C i).AbelJacobiSystem)
    (ηC : ∀ i : {w // w ∈ ws},
        letI : Algebra (AlgebraicClosure (IsLocalRing.ResidueField (intSubring p E)))
            (IsLocalRing.ResidueField i.1.1) :=
          ((algebraMap (κ p) (IsLocalRing.ResidueField i.1.1)).comp j).toAlgebra
        SAV.spec (AlgebraicClosure (IsLocalRing.ResidueField (intSubring p E)))
          (IsLocalRing.ResidueField i.1.1) ⟶ (C i).toOver)
    (hηC : ∀ i, Flat (ηC i).left ∧ Mono (ηC i).left) {t : ℕ}
    (Y : Fin t → SAV.AbVar (AlgebraicClosure (IsLocalRing.ResidueField (intSubring p E))))
    (hB : ∀ i : {w // w ∈ ws}, i ≠ ⟨w₀, hw₀⟩ → ∃ l, ofTC (𝒥C i).J = Y l) :
    ∃ (𝒟 : (ofTC (𝒥D.J.baseChange E)).GoodModel (intSubring p E)) (r : ℕ)
      (l : Fin r → Fin t) (φ : ∀ i, 𝒟.specialFibre ⟶ (Y (l i)).sch)
      (ψ : ∀ i, (Y (l i)).sch ⟶ 𝒟.specialFibre) (ε : 𝒟.specialFibre ⟶ 𝒟.specialFibre),
      (∀ i, IsMonHom (φ i)) ∧ (∀ i, IsMonHom (ψ i)) ∧ (∏ i, φ i ≫ ψ i) * ε = 𝟙 _ ∧
      ∀ ν : AbelianVariety.End 𝒥D.J, AbelianVariety.End.baseChange 𝒥D.J ℂ_[p] ν =
          deckNorm qD 𝒥D (subgroupOf 𝒥 p (connected 𝒥 z 𝒢 (comap_padicComplexInt p) p) n) →
        ∀ Ν : 𝒟.sch ⟶ 𝒟.sch, 𝒟.IsExtension 𝒟
            (AbelianVariety.Hom.baseChange (AbelianVariety.End.toHom ν) E) Ν →
          ∀ x : 𝟙_ (Over (Spec (.of (AlgebraicClosure
              (IsLocalRing.ResidueField (intSubring p E)))))) ⟶ 𝒟.specialFibre,
            ∃ y : 𝟙_ (Over (Spec (.of (AlgebraicClosure
                (IsLocalRing.ResidueField (intSubring p E)))))) ⟶ 𝒟.specialFibre,
              x ≫ ε = y ≫ (Over.pullback (specialPoint (intSubring p E))).map Ν := by
  let i₀ : {w // w ∈ ws} := ⟨w₀, hw₀⟩
  -- S1 for the valuations `ws`
  have hgenus' : ∑ i : {w // w ∈ ws}, (letI := Standard.residueAlgebra i.1.2
      TauCeti.genus (IsLocalRing.ResidueField (PadicComplexInt p))
        (IsLocalRing.ResidueField i.1.1)) = TauCeti.genus ℂ_[p] F :=
    (Finset.sum_coe_sort ws _).trans hgenus
  obtain ⟨𝒜, φ, ψ, hφ, hψ, hprod, hN⟩ :=
    Standard.exists_goodModel_specialFibre_splitting (p := p) (k := k) (K₀ := K) E 𝒥D hFK ηK
      hηK hF hgen ηΩ hηΩ hηΩη hFE (fun i : {w // w ∈ ws} ↦ i.1.1)
      (fun a b hab ↦ Subtype.ext (Subtype.ext hab)) (fun i ↦ i.1.2) (fun i ↦ hwκ i.1 i.2)
      hgenus' hgF (fun i ↦ hdef i.1 i.2) j hj C 𝒥C ηC hηC
  obtain ⟨r, l, φ', ψ', ε, hφ', hψ', hprod', hε⟩ :=
    exists_regroup_splitting i₀ (fun i ↦ ofTC (𝒥C i).J) Y hB φ ψ
      hφ hψ hprod
  refine ⟨𝒜, r, l, φ', ψ', ε, hφ', hψ', hprod', fun ν hν Ν hΝ x ↦ ?_⟩
  -- step (e): the deck translations fix `w₀` and act trivially on `κ(w₀)`
  let M := subgroupOf 𝒥 p (connected 𝒥 z 𝒢 (comap_padicComplexInt p) p) n
  choose τF hτF using fun s : M ↦ hdeck s.1 s.2
  obtain ⟨-, hψN⟩ := hN M (fun s ↦ qD.deck (Multiplicative.ofAdd (s : Torsion 𝒥 ℂ_[p] (p ^ n))))
    τF (fun s ↦ (hτF s).1) i₀ (fun s ↦ (hτF s).2.1) (fun s ↦ (hτF s).2.2) qD.basePointΩ ν hν
    Ν hΝ
  obtain ⟨r₀, hr₀⟩ := AV.tate_card (ofTC 𝒥.J) ℂ_[p] p
  have : Finite (Torsion 𝒥 ℂ_[p] (p ^ n)) :=
    Nat.finite_of_card_ne_zero (by
      rw [show Nat.card (Torsion 𝒥 ℂ_[p] (p ^ n)) = (p ^ n) ^ r₀ from hr₀ n]
      exact pow_ne_zero _ (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))
  exact hε _ (@Nat.card_pos M ⟨0⟩ _).ne' _ hψN x

set_option maxHeartbeats 400000 in
open CpExt MonoidalCategory in
open scoped CategoryTheory.Obj in
/-- **The special fibres of the covers of one row, given `D_χ`** (splitlocal.tex l.115–156). Let
`K ⊆ ℂ_p` be finite over `k` such that `Aut(ℂ_p/K)` acts trivially on `T/p^b T`, `χ₀ : L → ℤ/p^b`
a row, `χ' : J[p^b](ℂ_p) → ℤ/p^b` an extension of `χ₀` and `D_χ = C_b / ker χ'` its cyclic cover
of `X` (l.99–104). There is a finite extension `E₀` of `k` such that for every finite extension
`E ⊇ K, E₀` of `k` inside `ℂ_p` there is a finite list `Y` of abelian varieties of `p`-rank `0`
over `κ̄_E` with the following property, for all `n ≥ b`, all rows `χ` of `A = L/p^b L ⊆ T_{b,n}`
that restrict to `χ₀` and are selected by `W = T_mult + pL`, and all quotients
`D_{χ,n} = C_n / rowSubgroup χ` and `Y_n = C_n / L_n` with `D_{χ,n} = D_χ ×_X Y_n` (l.104–113).
The Jacobian of `D_{χ,n}` has a good model `𝒟` over `O_E` whose geometric special fibre `𝒟₀`
splits as `J_central × Π_i Y (l i)` (l.144–151): there are homomorphisms `φ_i : 𝒟₀ → Y (l i)` and
`ψ_i : Y (l i) → 𝒟₀` and an endomorphism `ε` of `𝒟₀` (the projection to `J_central`) with
`Σ_i ψ_i φ_i + ε = 1`. Moreover the central factor lies in the image of the norm
`N = Σ_{t ∈ L_n} [t]` ("Pullback from `J_{Y_n}` on the special fibre has image the central
factor", l.151–156): if `ν` over `K` has base change `N` and `Ν` extends `ν_E` to `𝒟`, then for
every `κ̄_E`-point `x` of `𝒟₀` there is a `κ̄_E`-point `y` with `ε x = Ν₀ y`.

Why it is true: choose `E₀` giving a regular semistable model of `D_χ` that maps to the good model
`𝒳` of `X` (l.115–123; Q. Liu, *Algebraic Geometry and Arithmetic Curves*, §10.3–10.4).
Everything below is compatible with base change to a finite `E ⊇ E₀`: apply the results on Néron
models below over `E₀`, then base change the good Jacobian and its maps; `κ̄_E` is also an
algebraic closure of `κ_{E₀}`. `Y` lists the Jacobians of the noncentral components of the model
of `D_χ`, base changed to `κ̄_E`. If a row restricting to `χ₀` is selected, then `χ₀` takes a unit
value and so is onto, and by §3 the geometric special fibre of that model is a tree with one
central component, purely inseparable of degree `p^b` over `X_0`; the other components map to
points and have Jacobians of `p`-rank `0` (l.125–134). Pulling back along the finite étale
`𝒴_n → 𝒳` gives a regular semistable model of `D_{χ,n} = D_χ ×_X Y_n` whose central component is
one smooth curve, purely inseparable over `(Y_n)_0`, and whose noncentral trees are copies of
those of `D_χ`, so its graph is a tree (l.136–146). Hence the Jacobian has good reduction, with
special fibre the product of the Jacobians of the components (S. Bosch, W. Lütkebohmert,
M. Raynaud, *Néron Models*, §9.2, Example 8, and §9.5, Theorem 4). For `q : D_{χ,n} → Y_n` one
has `N = |rowSubgroup χ| q^* q_*`, as `rowSubgroup χ ⊆ L_n` acts trivially on `D_{χ,n}`. On the
special fibre `q^*` has image the central factor: pullback between the two smooth central curves
is onto on Jacobians by norm and equality of genera, and it is constant on the other components
(l.151–156). Also `q_*` is onto, as `q_* q^* = [p^b]`. So `N₀` has image the central factor,
which is the image of `ε`. The case `n = b` is included; for rows that are not selected the
statement is vacuous.

Proof, in the language of valuations (the split of #1977):
`exists_residueValuations_of_isPullback` (steps (b)–(c)) gives the valuations `ws` of the
function field of `D_{χ,n}` over `ℂ_p`, with a central `w₀` fixed by the deck translations, and
the other residue fields among those of a list `ws_N` fixed before `n`.
`Standard.exists_smoothProjCurve_forall_algEquiv` gives curves over `κ̄_E` with these function
fields; `Y` lists the Jacobians for `ws_N`. S1 (`Standard.exists_goodModel_specialFibre_splitting`,
the main difficulty) gives the good model and the splitting, and
`exists_specialFibre_splitting_of_residueCurves` regroups it and proves step (e). -/
theorem exists_specialFibre_splitting_of_isPullback (K : IntermediateField k ℂ_[p])
    [FiniteDimensional k K] {X : SmoothProjCurve K} (𝒥 : X.AbelJacobiSystem) (z : X.Point K)
    (hg : 2 ≤ (ofTC 𝒥.J).dimNat) (hp : 2 * (ofTC 𝒥.J).dimNat < p)
    (𝒢 : GoodModels 𝒥 z (placeSubring p (algebraMap K ℂ_[p]))) (hf : 0 < 𝒢.jac.pRank p)
    {b : ℕ} (hb : 1 ≤ b)
    (hsplit : ∀ σ : ℂ_[p] ≃ₐ[K] ℂ_[p], ∀ t : tate 𝒥 ℂ_[p] p,
      galoisTate 𝒥 p σ t - t ∈ ((p : ℤ_[p]) ^ b) • (⊤ : Submodule ℤ_[p] (tate 𝒥 ℂ_[p] p)))
    (χ₀ : connected 𝒥 z 𝒢 (comap_padicComplexInt p) p →+ ZMod (p ^ b))
    (χ' : Torsion 𝒥 ℂ_[p] (p ^ b) →+ ZMod (p ^ b))
    (hχ' : ∀ x : connected 𝒥 z 𝒢 (comap_padicComplexInt p) p,
      χ' (torsionPoint 𝒥 p b x) = χ₀ x)
    (qχ : CoverQuotient 𝒥 z ℂ_[p] (p ^ b) χ'.ker) :
    ∃ E₀ : IntermediateField k ℂ_[p], FiniteDimensional k E₀ ∧
      ∀ (E : IntermediateField k ℂ_[p]) (_ : FiniteDimensional k E) (_ : Algebra K E)
        (_ : IsScalarTower K E ℂ_[p]), E₀ ≤ E →
      ∃ (t : ℕ)
        (Y : Fin t → SAV.AbVar (AlgebraicClosure (IsLocalRing.ResidueField (intSubring p E)))),
        (∀ i (x : (Y i).Point (AlgebraicClosure (IsLocalRing.ResidueField (intSubring p E)))),
          p • x = 0 → x = 0) ∧
        ∀ n (hn : b ≤ n) (χ : Row 𝒢 (comap_padicComplexInt p) p b n),
          (∀ x : connected 𝒥 z 𝒢 (comap_padicComplexInt p) p,
            χ ⟨(levelSubmodule 𝒥 z 𝒢 (comap_padicComplexInt p) p b n).mkQ x,
              Submodule.mem_map_of_mem x.2⟩ = χ₀ x) →
          RowCharacters.IsSelected (wSel 𝒢 (comap_padicComplexInt p) p b n
            (Standard.multTate (ofTC 𝒥.J) (PadicComplexInt p) p ⊔
              (p : ℤ_[p]) • connected 𝒥 z 𝒢 (comap_padicComplexInt p) p)) χ →
          ∀ (qD : CoverQuotient 𝒥 z ℂ_[p] (p ^ n) (rowSubgroup χ))
            (𝒥D : qD.curve.AbelJacobiSystem)
            (qY : YQuotient 𝒥 z 𝒢 ℂ_[p] (comap_padicComplexInt p) p n)
            (h₁ : (rowSubgroup χ).map (torsionMap 𝒥 (mul_one (p ^ n)).symm) ≤
              subgroupOf 𝒥 p (connected 𝒥 z 𝒢 (comap_padicComplexInt p) p) n)
            (h₂ : (rowSubgroup χ).map (torsionMap 𝒥 (pow_mul_pow_sub p hn).symm) ≤ χ'.ker),
            IsPullback (qD.map qY (mul_one (p ^ n)).symm h₁)
              (qD.map qχ (pow_mul_pow_sub p hn).symm h₂) qY.toCurve qχ.toCurve →
          ∃ (𝒟 : (ofTC (𝒥D.J.baseChange E)).GoodModel (intSubring p E)) (r : ℕ)
            (l : Fin r → Fin t) (φ : ∀ i, 𝒟.specialFibre ⟶ (Y (l i)).sch)
            (ψ : ∀ i, (Y (l i)).sch ⟶ 𝒟.specialFibre) (ε : 𝒟.specialFibre ⟶ 𝒟.specialFibre),
            (∀ i, IsMonHom (φ i)) ∧ (∀ i, IsMonHom (ψ i)) ∧ (∏ i, φ i ≫ ψ i) * ε = 𝟙 _ ∧
            ∀ ν : AbelianVariety.End 𝒥D.J, AbelianVariety.End.baseChange 𝒥D.J ℂ_[p] ν =
                deckNorm qD 𝒥D
                  (subgroupOf 𝒥 p (connected 𝒥 z 𝒢 (comap_padicComplexInt p) p) n) →
              ∀ Ν : 𝒟.sch ⟶ 𝒟.sch, 𝒟.IsExtension 𝒟
                  (AbelianVariety.Hom.baseChange (AbelianVariety.End.toHom ν) E) Ν →
                ∀ x : 𝟙_ (Over (Spec (.of (AlgebraicClosure
                    (IsLocalRing.ResidueField (intSubring p E)))))) ⟶ 𝒟.specialFibre,
                  ∃ y : 𝟙_ (Over (Spec (.of (AlgebraicClosure
                      (IsLocalRing.ResidueField (intSubring p E)))))) ⟶ 𝒟.specialFibre,
                    x ≫ ε = y ≫ (Over.pullback (specialPoint (intSubring p E))).map Ν := by
  classical
  obtain ⟨-, -, -, FDχ, _, _, -, -, ηχ, -, -, -, -, -, hηχ, -⟩ :=
    qχ.curve.exists_functionField_baseChange ℂ_[p]
  obtain ⟨E₀, hE₀, wsN, hwsN, hwsN0, hR⟩ :=
    exists_residueValuations_of_isPullback p K 𝒥 z hg hp 𝒢 hf hb hsplit χ₀ χ' hχ' qχ ηχ
      hηχ
  refine ⟨E₀, hE₀, fun E hE _ _ hle ↦ ?_⟩
  have hW := Standard.comap_padicComplexInt_intSubring (p := p) E
  obtain ⟨j, hj⟩ := @exists_residueMap_factor E _ (intSubring p E) ℂ_[p] _ _
    (PadicComplexInt p) (PadicComplex.isAlgClosed p) hW
  have hjb := Standard.bijective_of_comp_specialGeometric hW j hj
  -- the list `Y`: Jacobians of curves over `κ̄_E` with the function fields `κ(v)`, `v ∈ wsN`
  have hCv (v : wsN) :=
    Standard.exists_smoothProjCurve_forall_algEquiv (p := p) j hjb (hwsN v.1 v.2)
  choose Cv hgv htors using hCv
  let 𝒥v : ∀ v : wsN, (Cv v).AbelJacobiSystem := fun v ↦ (Cv v).exists_abelJacobiSystem.some
  let eN : Fin wsN.card ≃ wsN := wsN.equivFin.symm
  refine ⟨wsN.card, fun i ↦ ofTC (𝒥v (eN i)).J,
    fun i x hx ↦ htors (eN i) (hwsN0 _ (eN i).2 _) (𝒥v (eN i)) x hx, ?_⟩
  intro n hn χ hres hsel qD 𝒥D qY h₁ h₂ hpb
  -- function fields of `D_{χ,n}` over `K`, `ℂ_p` and `E`
  obtain ⟨FK, _, _, F, _, _, _, ηK, ηΩ, hFK, hF, hcomp, hgen, hηK, hηΩ, hηΩη⟩ :=
    qD.curve.exists_functionField_baseChange ℂ_[p]
  have : IsScalarTower K FK F := IsScalarTower.of_algebraMap_eq' hcomp.symm
  let S : Subfield F :=
    Subfield.closure (Set.range (algebraMap FK F) ∪ Set.range (algebraMap E F))
  let : Algebra E S := (RingHom.codRestrict (algebraMap E F) S
    (fun x ↦ Subfield.subset_closure (Or.inr ⟨x, rfl⟩))).toAlgebra
  have : IsScalarTower E S F := IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)
  have hFE : Set.range (algebraMap S F) =
      (Subfield.closure (Set.range (algebraMap FK F) ∪ Set.range (algebraMap E F)) : Set F) :=
    Subtype.range_coe
  obtain ⟨ws, w₀, hw₀, hwκ, hgenus, hgF, hdef, hiso, hdeck⟩ :=
    hR E hE ‹Algebra K E› ‹IsScalarTower K E ℂ_[p]› hle n hn χ hres hsel qD qY h₁ h₂ hpb hFK ηK
      hηK hF hgen ηΩ hηΩ hηΩη hFE
  -- the curves `C_w` over `κ̄_E`: from `κ(w₀)` for the central `w₀`, and `C_v` for the others
  let i₀ : {w // w ∈ ws} := ⟨w₀, hw₀⟩
  have hCw (i : {w // w ∈ ws}) :=
    Standard.exists_smoothProjCurve_forall_algEquiv (p := p) j hjb (hwκ i.1 i.2)
  choose Cw hgw _ using hCw
  choose vOf hvOf heOf using hiso
  have hC (i : {w // w ∈ ws}) : ∃ (C : SmoothProjCurve (AlgebraicClosure (IsLocalRing.ResidueField
      (intSubring p E)))) (𝒥C : C.AbelJacobiSystem)
      (ηx :
        letI : Algebra (AlgebraicClosure (IsLocalRing.ResidueField (intSubring p E)))
            (IsLocalRing.ResidueField i.1.1) :=
          ((algebraMap (κ p) (IsLocalRing.ResidueField i.1.1)).comp j).toAlgebra
        SAV.spec (AlgebraicClosure (IsLocalRing.ResidueField (intSubring p E)))
          (IsLocalRing.ResidueField i.1.1) ⟶ C.toOver),
      (Flat ηx.left ∧ Mono ηx.left) ∧ (i.1 ≠ w₀ → ∃ v : wsN, ofTC 𝒥C.J = ofTC (𝒥v v).J) := by
    by_cases h : i.1 = w₀
    · have hη := hgw i (IsLocalRing.ResidueField i.1.1) ⟨AlgEquiv.refl⟩
      exact ⟨Cw i, (Cw i).exists_abelJacobiSystem.some, hη.choose, hη.choose_spec,
        fun h' ↦ absurd h h'⟩
    · have hη := hgv ⟨vOf i.1 i.2 h, hvOf i.1 i.2 h⟩ (IsLocalRing.ResidueField i.1.1)
        (heOf i.1 i.2 h)
      exact ⟨Cv _, 𝒥v _, hη.choose, hη.choose_spec, fun _ ↦ ⟨_, rfl⟩⟩
  choose C 𝒥C ηC hηC hY using hC
  have hB (i : {w // w ∈ ws}) (h : i ≠ ⟨w₀, hw₀⟩) :
      ∃ l, ofTC (𝒥C i).J = ofTC (𝒥v (eN l)).J := by
    obtain ⟨v, hv⟩ := hY i (fun h' ↦ h (Subtype.ext h'))
    exact ⟨eN.symm v, by rw [Equiv.apply_symm_apply]; exact hv⟩
  exact exists_specialFibre_splitting_of_residueCurves p K 𝒥 z 𝒢 qD 𝒥D E hFK ηK hηK hF hgen
    ηΩ hηΩ hηΩη hFE ws w₀ hw₀ hwκ hgenus hgF hdef hdeck j hj C 𝒥C ηC hηC _ hB

open CpExt in
open scoped CategoryTheory.Obj in
/-- **The geometric special fibres of the covers of one row split** (splitlocal.tex l.98–156, for
one row). Let `K ⊆ ℂ_p` be finite over `k` such that `Aut(ℂ_p/K)` acts trivially on `T/p^b T`,
and let `χ₀ : L → ℤ/p^b` be a row. There is a finite extension `E₀` of `k` such that for every
finite extension `E ⊇ K, E₀` of `k` inside `ℂ_p` there is a finite list `Y` of abelian varieties
of `p`-rank `0` over `κ̄_E` with the following property, for all `n ≥ b`, all rows `χ` of
`A = L/p^b L ⊆ T_{b,n}` that restrict to `χ₀` on `L` and are selected by `W = T_mult + pL`, and
all quotients `D_{χ,n} = C_n / rowSubgroup χ`. The Jacobian of `D_{χ,n}` has a good model `𝒟`
over `O_E` whose geometric special fibre `𝒟₀` splits as `J_central × Π_i Y (l i)` (l.144–151):
there are homomorphisms `φ_i : 𝒟₀ → Y (l i)` and `ψ_i : Y (l i) → 𝒟₀` and an endomorphism `ε` of
`𝒟₀` (the projection to `J_central`) with `Σ_i ψ_i φ_i + ε = 1`. Moreover the central factor lies,
up to isogeny, in the image of the norm `N = Σ_{t ∈ L_n} [t]` ("Pullback from `J_{Y_n}` on the
special fibre has image the central factor", l.151–156): if `ν` over `K` has base change `N` and
`Ν` extends `ν_E` to `𝒟`, then `ε [d] = Ν₀ ρ` for some `d > 0` and some endomorphism `ρ` of `𝒟₀`.

Why it is true: `χ₀` kills `p^b L`; extended to `T_b` it gives one cyclic cover `D_χ → X`,
defined over `K` (l.99–104), and `D_{χ,n} = D_χ ×_X Y_n` (l.106–113). Choose `E₀` giving a
regular semistable model of `D_χ` that maps to the good model `𝒳` of `X` (l.115–123; Q. Liu,
*Algebraic Geometry and Arithmetic Curves*, §10.3–10.4). Everything below is compatible with
base change to a finite `E ⊇ E₀` (good models, their special fibres and the maps between them;
`κ̄_E` is an algebraic closure of `κ̄_{E₀}`), and `Y` lists the Jacobians of the noncentral
components of the model of `D_χ`, base changed to `κ̄_E`. If `χ` is selected, by §3 the geometric
special fibre of that model is a tree with one central component, purely inseparable of degree
`p^b` over `X_0`; the other components map to points and have Jacobians of `p`-rank `0`
(l.125–134). Pulling back along the finite étale `𝒴_n → 𝒳` gives a regular semistable model of
`D_{χ,n}` whose central component is one smooth curve, purely inseparable over `(Y_n)_0`, and
whose noncentral trees are copies of those of `D_χ`, so its graph is a tree (l.136–146). Hence
the Jacobian has good reduction, with special fibre the product of the Jacobians of the
components (S. Bosch, W. Lütkebohmert, M. Raynaud, *Néron Models*, §9.2, Example 8, and §9.5,
Theorem 4). For `q : D_{χ,n} → Y_n` one has `N = |rowSubgroup χ| q^* q_*`, as
`rowSubgroup χ ⊆ L_n` acts trivially on `D_{χ,n}`. On the special fibre `q^*` has image the
central factor and `q_*` is onto (l.151–156), so `N₀` has image the central factor too, and
`ε [d]` factors through `N₀` for some `d > 0` by Poincaré reducibility. The case `n = b` is
included; for rows that are not selected the statement is vacuous.

Proof: from `exists_row_extension`, `exists_coverQuotient` (for `D_χ` and `Y_n`),
`isPullback_rowCover`, `exists_specialFibre_splitting_of_isPullback` and
`GoodModel.exists_pow_comp_eq_comp_of_points` (`Standard.exists_pow_comp_eq_comp_of_points`). -/
theorem exists_specialFibre_splitting_row (K : IntermediateField k ℂ_[p])
    [FiniteDimensional k K] {X : SmoothProjCurve K} (𝒥 : X.AbelJacobiSystem) (z : X.Point K)
    (hg : 2 ≤ (ofTC 𝒥.J).dimNat) (hp : 2 * (ofTC 𝒥.J).dimNat < p)
    (𝒢 : GoodModels 𝒥 z (placeSubring p (algebraMap K ℂ_[p]))) (hf : 0 < 𝒢.jac.pRank p)
    {b : ℕ} (hb : 1 ≤ b)
    (hsplit : ∀ σ : ℂ_[p] ≃ₐ[K] ℂ_[p], ∀ t : tate 𝒥 ℂ_[p] p,
      galoisTate 𝒥 p σ t - t ∈ ((p : ℤ_[p]) ^ b) • (⊤ : Submodule ℤ_[p] (tate 𝒥 ℂ_[p] p)))
    (χ₀ : connected 𝒥 z 𝒢 (comap_padicComplexInt p) p →+ ZMod (p ^ b)) :
    ∃ E₀ : IntermediateField k ℂ_[p], FiniteDimensional k E₀ ∧
      ∀ (E : IntermediateField k ℂ_[p]) (_ : FiniteDimensional k E) (_ : Algebra K E)
        (_ : IsScalarTower K E ℂ_[p]), E₀ ≤ E →
      ∃ (t : ℕ)
        (Y : Fin t → SAV.AbVar (AlgebraicClosure (IsLocalRing.ResidueField (intSubring p E)))),
        (∀ i (x : (Y i).Point (AlgebraicClosure (IsLocalRing.ResidueField (intSubring p E)))),
          p • x = 0 → x = 0) ∧
        ∀ n, b ≤ n → ∀ χ : Row 𝒢 (comap_padicComplexInt p) p b n,
          (∀ x : connected 𝒥 z 𝒢 (comap_padicComplexInt p) p,
            χ ⟨(levelSubmodule 𝒥 z 𝒢 (comap_padicComplexInt p) p b n).mkQ x,
              Submodule.mem_map_of_mem x.2⟩ = χ₀ x) →
          RowCharacters.IsSelected (wSel 𝒢 (comap_padicComplexInt p) p b n
            (Standard.multTate (ofTC 𝒥.J) (PadicComplexInt p) p ⊔
              (p : ℤ_[p]) • connected 𝒥 z 𝒢 (comap_padicComplexInt p) p)) χ →
          ∀ (qD : CoverQuotient 𝒥 z ℂ_[p] (p ^ n) (rowSubgroup χ))
            (𝒥D : qD.curve.AbelJacobiSystem),
          ∃ (𝒟 : (ofTC (𝒥D.J.baseChange E)).GoodModel (intSubring p E)) (r : ℕ)
            (l : Fin r → Fin t) (φ : ∀ i, 𝒟.specialFibre ⟶ (Y (l i)).sch)
            (ψ : ∀ i, (Y (l i)).sch ⟶ 𝒟.specialFibre) (ε : 𝒟.specialFibre ⟶ 𝒟.specialFibre),
            (∀ i, IsMonHom (φ i)) ∧ (∀ i, IsMonHom (ψ i)) ∧ (∏ i, φ i ≫ ψ i) * ε = 𝟙 _ ∧
            ∀ ν : AbelianVariety.End 𝒥D.J, AbelianVariety.End.baseChange 𝒥D.J ℂ_[p] ν =
                deckNorm qD 𝒥D
                  (subgroupOf 𝒥 p (connected 𝒥 z 𝒢 (comap_padicComplexInt p) p) n) →
              ∀ Ν : 𝒟.sch ⟶ 𝒟.sch, 𝒟.IsExtension 𝒟
                  (AbelianVariety.Hom.baseChange (AbelianVariety.End.toHom ν) E) Ν →
                ∃ (ρ : 𝒟.specialFibre ⟶ 𝒟.specialFibre) (d : ℕ), 0 < d ∧
                  ((𝟙 𝒟.specialFibre) ^ d) ≫ ε =
                    ρ ≫ (Over.pullback (specialPoint (intSubring p E))).map Ν := by
  have hp' : 0 < p := (Fact.out : p.Prime).pos
  have : IsScalarTower ℚ_[p] K ℂ_[p] := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : FiniteDimensional ℚ_[p] K := Module.Finite.trans k K
  -- `Aut(ℂ_p/K)` fixes `J[p^b](ℂ_p) = T/p^bT`, and it preserves `L`
  have hfix (σ : ℂ_[p] ≃ₐ[K] ℂ_[p]) (t : Torsion 𝒥 ℂ_[p] (p ^ b)) :
      torsionGalois 𝒥 σ (p ^ b) t = t := by
    obtain ⟨s, rfl⟩ := torsionPoint_surjective (𝒥 := 𝒥) (Ω := ℂ_[p]) (p := p) b t
    obtain ⟨u, -, hu⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp (hsplit σ s)
    rw [← torsionPoint_galoisTate, ← sub_eq_zero, ← map_sub, ← hu, torsionPoint_pow_smul]
  have hL (m : ℕ) (σ : ℂ_[p] ≃ₐ[K] ℂ_[p]) :
      (subgroupOf 𝒥 p (connected 𝒥 z 𝒢 (comap_padicComplexInt p) p) m).map
        (torsionGalois 𝒥 σ (p ^ m)) ≤
          subgroupOf 𝒥 p (connected 𝒥 z 𝒢 (comap_padicComplexInt p) p) m := by
    rintro _ ⟨_, ⟨l, hl, rfl⟩, rfl⟩
    exact ⟨galoisTate 𝒥 p σ l,
      𝒢.jac.map_mem_connectedTate_padic p (comap_padicComplexInt p) σ hl,
      torsionPoint_galoisTate σ l⟩
  -- the row `χ₀` extends to `χ' : J[p^b](ℂ_p) → ℤ/p^b`, with cyclic cover `D_χ = C_b / ker χ'`
  refine (exists_row_extension χ₀).elim fun χ' hχ' ↦ ?_
  have hstab (σ : ℂ_[p] ≃ₐ[K] ℂ_[p]) : χ'.ker.map (torsionGalois 𝒥 σ (p ^ b)) ≤ χ'.ker := by
    rintro _ ⟨t, ht, rfl⟩
    rw [hfix σ t]
    exact ht
  refine (exists_coverQuotient 𝒥 z (pow_pos hp' b) χ'.ker hstab).elim fun qχ ↦ ?_
  refine (exists_specialFibre_splitting_of_isPullback p K 𝒥 z hg hp 𝒢 hf hb hsplit χ₀ χ' hχ'
    qχ).imp fun E₀ hE₀ ↦ ⟨hE₀.1, fun E hE iKE hKE hE₀E ↦ ?_⟩
  refine (hE₀.2 E hE iKE hKE hE₀E).imp fun t hY ↦ hY.imp fun Y hY ↦
    ⟨hY.1, fun n hn χ hχ hsel qD 𝒥D ↦ ?_⟩
  -- `Y_n = C_n / L_n`, and `D_{χ,n} = D_χ ×_X Y_n`
  refine (exists_coverQuotient 𝒥 z (pow_pos hp' n) _ (hL n)).elim fun qY ↦ ?_
  have h₁ := map_rowSubgroup_le_subgroupOf χ
  have h₂ := map_rowSubgroup_le_ker hn hχ' hχ
  refine (hY.2 n hn χ hχ hsel qD 𝒥D qY h₁ h₂
    (isPullback_rowCover p K hn hχ' hχ hsel qD qχ qY h₁ h₂)).imp fun 𝒟 h ↦
      h.imp fun r h ↦ h.imp fun l h ↦ h.imp fun φ h ↦ h.imp fun ψ h ↦ h.imp fun ε h ↦
        ⟨h.1, h.2.1, h.2.2.1, fun ν hν Ν hΝ ↦ ?_⟩
  -- `ε` has image in that of `Ν₀`, so `ε [d]` factors through `Ν₀` (Poincaré reducibility)
  have := hΝ.1
  exact 𝒟.exists_pow_comp_eq_comp_of_points Finset.univ (fun i ↦ by
    have := h.1 i
    have := h.2.1 i
    infer_instance) h.2.2.1 (h.2.2.2 ν hν Ν hΝ)

open CpExt in
open scoped CategoryTheory.Obj in
/-- **The geometric special fibres of the row covers split** (splitlocal.tex l.115–156). Let
`K ⊆ ℂ_p` be finite over `k` such that `Aut(ℂ_p/K)` acts trivially on `T/p^b T`. There are a
finite extension `E ⊇ K` of `k` and a finite list `Y` of abelian varieties of `p`-rank `0` over
`κ̄_E` with the following property, for all `n ≥ b`, all rows `χ` selected by `W = T_mult + pL`
and all quotients `D_{χ,n} = C_n / rowSubgroup χ`. The Jacobian of `D_{χ,n}` has a good model
`𝒟` over `O_E` whose geometric special fibre `𝒟₀` splits as `J_central × Π_i Y (l i)`
(l.146–150): there are homomorphisms `φ_i : 𝒟₀ → Y (l i)` and `ψ_i : Y (l i) → 𝒟₀` (the
projections to and inclusions of the factors) and an endomorphism `ε` of `𝒟₀` (the projection to
`J_central`) with `Σ_i ψ_i φ_i + ε = 1`. Moreover the norm `N = Σ_{t ∈ L_n} [t]` acts on
`J_central` as multiplication by some `m > 0`: if `ν` over `K` has base change `N` and `Ν`
extends `ν_E` to `𝒟`, then `Ν₀ ε = ε [m]` (compare l.151–156: on the special fibre the pullback
from `J_{Y_n}` has image `J_central`).

Why it is true: choose `E` defining the finitely many cyclic covers `D_χ → X` of degree `p^b`,
for the selected rows extended to `T/p^b T`, and giving regular semistable models of them which
map to the good model `𝒳` of `X` (l.98–123; semistable reduction, Q. Liu, *Algebraic Geometry
and Arithmetic Curves*, §10.3–10.4). By §3 the geometric special fibre of each is a tree with
one central component, purely inseparable of degree `p^b` over `X_0`; the other components map
to points of `X_0` and have Jacobians of `p`-rank `0` (l.125–134), and these Jacobians form `Y`.
As `D_{χ,n} = D_χ ×_X Y_n` (l.106–113), pulling back along the finite étale `𝒴_n → 𝒳` gives a
regular semistable model of `D_{χ,n}`: its central component is one smooth curve, purely
inseparable over `(Y_n)_0`, and its noncentral trees are copies of those of `D_χ`, so its graph
is a tree (l.136–146). A semistable curve whose graph is a tree has a Jacobian with good
reduction, with special fibre the product of the Jacobians of the components (S. Bosch,
W. Lütkebohmert, M. Raynaud, *Néron Models*, §9.2, Example 8, and §9.5, Theorem 4). The deck
transformations of `D_{χ,n} → Y_n` come from those of `D_χ → X`; on the model they act over
`(Y_n)_0`, hence trivially on the central component, which is purely inseparable over `(Y_n)_0`.
Restriction of line bundles to components commutes with pullback (l.154–156), so each `[t]`,
`t ∈ L_n`, acts trivially on the factor `J_central`, and `N` acts on it as `[|L_n|]`.

Proof: from `exists_specialFibre_splitting_row` for each of the finitely many rows `L → ℤ/p^b`
(`finite_addMonoidHom_connected`), over one `E` containing all their fields and with the lists `Y`
concatenated; `ε [|L_n|] = Ν₀ ε` follows from `ε [d] = Ν₀ ρ` since `N² = |L_n| N`
(`exists_finiteDimensional_forall_le`, `exists_fin_sigma` and
`exists_splitting_of_exists_splitting`). -/
theorem exists_specialFibre_splitting (K : IntermediateField k ℂ_[p]) [FiniteDimensional k K]
    {X : SmoothProjCurve K} (𝒥 : X.AbelJacobiSystem) (z : X.Point K)
    (hg : 2 ≤ (ofTC 𝒥.J).dimNat) (hp : 2 * (ofTC 𝒥.J).dimNat < p)
    (𝒢 : GoodModels 𝒥 z (placeSubring p (algebraMap K ℂ_[p]))) (hf : 0 < 𝒢.jac.pRank p)
    {b : ℕ} (hb : 1 ≤ b)
    (hsplit : ∀ σ : ℂ_[p] ≃ₐ[K] ℂ_[p], ∀ t : tate 𝒥 ℂ_[p] p,
      galoisTate 𝒥 p σ t - t ∈ ((p : ℤ_[p]) ^ b) • (⊤ : Submodule ℤ_[p] (tate 𝒥 ℂ_[p] p))) :
    ∃ (E : IntermediateField k ℂ_[p]) (_ : FiniteDimensional k E) (_ : Algebra K E)
      (_ : IsScalarTower K E ℂ_[p]) (t : ℕ)
      (Y : Fin t → SAV.AbVar (AlgebraicClosure (IsLocalRing.ResidueField (intSubring p E)))),
      (∀ i (x : (Y i).Point (AlgebraicClosure (IsLocalRing.ResidueField (intSubring p E)))),
        p • x = 0 → x = 0) ∧
      ∀ n, b ≤ n → ∀ χ : Row 𝒢 (comap_padicComplexInt p) p b n,
        RowCharacters.IsSelected (wSel 𝒢 (comap_padicComplexInt p) p b n
          (Standard.multTate (ofTC 𝒥.J) (PadicComplexInt p) p ⊔
            (p : ℤ_[p]) • connected 𝒥 z 𝒢 (comap_padicComplexInt p) p)) χ →
        ∀ (qD : CoverQuotient 𝒥 z ℂ_[p] (p ^ n) (rowSubgroup χ))
          (𝒥D : qD.curve.AbelJacobiSystem),
        ∃ (𝒟 : (ofTC (𝒥D.J.baseChange E)).GoodModel (intSubring p E)) (r : ℕ)
          (l : Fin r → Fin t) (φ : ∀ i, 𝒟.specialFibre ⟶ (Y (l i)).sch)
          (ψ : ∀ i, (Y (l i)).sch ⟶ 𝒟.specialFibre) (ε : 𝒟.specialFibre ⟶ 𝒟.specialFibre),
          (∀ i, IsMonHom (φ i)) ∧ (∀ i, IsMonHom (ψ i)) ∧ (∏ i, φ i ≫ ψ i) * ε = 𝟙 _ ∧
          ∀ ν : AbelianVariety.End 𝒥D.J, AbelianVariety.End.baseChange 𝒥D.J ℂ_[p] ν =
              deckNorm qD 𝒥D (subgroupOf 𝒥 p (connected 𝒥 z 𝒢 (comap_padicComplexInt p) p) n) →
            ∀ Ν : 𝒟.sch ⟶ 𝒟.sch,
              𝒟.IsExtension 𝒟 (AbelianVariety.Hom.baseChange (AbelianVariety.End.toHom ν) E) Ν →
              ∃ m, 0 < m ∧ ((𝟙 𝒟.specialFibre) ^ m) ≫ ε =
                ε ≫ (Over.pullback (specialPoint (intSubring p E))).map Ν := by
  classical
  -- `J[p^m](ℂ_p)` is finite, so there are finitely many rows `L → ℤ/p^b`
  choose r₀ hr₀ using AV.tate_card (ofTC 𝒥.J) ℂ_[p] p
  have hfin (m : ℕ) : Finite (Torsion 𝒥 ℂ_[p] (p ^ m)) :=
    Nat.finite_of_card_ne_zero (by
      rw [show Nat.card (Torsion 𝒥 ℂ_[p] (p ^ m)) = (p ^ m) ^ r₀ from hr₀ m]
      exact pow_ne_zero _ (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))
  have := hfin b
  have : Finite (connected 𝒥 z 𝒢 (comap_padicComplexInt p) p →+ ZMod (p ^ b)) :=
    finite_addMonoidHom_connected
  -- a field `E₀ χ₀` for each row `χ₀`, a common finite extension `E`, and one list `Y'`
  choose E₀ hE₀ hrow using fun χ₀ ↦
    exists_specialFibre_splitting_row p K 𝒥 z hg hp 𝒢 hf hb hsplit χ₀
  choose E hE iKE hKE hE₀E using exists_finiteDimensional_forall_le K E₀ hE₀
  choose t Y hY hS using fun χ₀ ↦ hrow χ₀ E hE iKE hKE (hE₀E χ₀)
  choose T Y' c hcY hY' using exists_fin_sigma t Y
  refine ⟨E, hE, iKE, hKE, T, Y', fun j ↦ ?_, fun n hn χ hχ qD 𝒥D ↦ ?_⟩
  · choose a i h using hY' j
    rw [h]
    exact hY a i
  -- the row `χ₀ : L → ℤ/p^b` of `χ`
  have hχ' : ∃ χ₀ : connected 𝒥 z 𝒢 (comap_padicComplexInt p) p →+ ZMod (p ^ b),
      ∀ x : connected 𝒥 z 𝒢 (comap_padicComplexInt p) p,
        χ ⟨(levelSubmodule 𝒥 z 𝒢 (comap_padicComplexInt p) p b n).mkQ x,
          Submodule.mem_map_of_mem x.2⟩ = χ₀ x := by
    let π := LinearMap.codRestrict (connQuot 𝒢 (comap_padicComplexInt p) p b n)
      ((levelSubmodule 𝒥 z 𝒢 (comap_padicComplexInt p) p b n).mkQ ∘ₗ
        (connected 𝒥 z 𝒢 (comap_padicComplexInt p) p).subtype)
      fun x ↦ Submodule.mem_map_of_mem x.2
    refine ⟨χ.comp π.toAddMonoidHom, fun x ↦ ?_⟩
    rw [AddMonoidHom.comp_apply]
    rfl
  choose χ₀ hχ₀ using hχ'
  have := hfin n
  exact exists_splitting_of_exists_splitting p (c χ₀) (hcY χ₀) (hS χ₀ n hn χ hχ₀ hχ qD 𝒥D)

open CpExt in
/-- **Piece 2: the special fibres of the row covers** (splitlocal.tex l.115–156 and l.179–181).
Let `K ⊆ ℂ_p` be finite over `k` such that `Aut(ℂ_p/K)` acts trivially on `T/p^b T`, so that the
cyclic data of the rows are defined over `K`. There are a finite extension `E ⊇ K` of `k` and a
finite list `Y` of abelian varieties of `p`-rank `0` over `κ̄_E` such that for all `n ≥ b` and all
rows `χ` selected by `W = T_mult + pL`, the Jacobian of `D_{χ,n}` has good reduction over `E` and
its geometric special fibre splits as `J_central × Π_i Y (l i)` ("The Jacobian has good reduction
over `E'` with geometric special fibre `J_central × Z^0_{χ,n}`, where `Z^0_{χ,n}` is a product
from a fixed finite list of `p`-rank zero Jacobians", l.146–150). On points over every
`κ̄_E`-algebra `R` this gives `x = ι_Z (π_Z x) + π_C x`; `π_Z` preserves the kernels of changes of
scalars (it comes from a morphism of schemes); and the central part `π_C x` is killed by the
extension `G` to good models of every homomorphism `s : J_{D_{χ,n}} → B` over `K` that kills the
norm `Σ_{t ∈ L_n} [t]` ("Pullback from `J_{Y_n}` on the special fibre has image the central
factor", l.150–153; "On the good special fibres `s_χ` therefore kills the central factor",
l.180–181).

Why it is true: choose `E` giving regular semistable models of the finitely many cyclic covers
`D_χ` at level `b` (l.115–123). By §3 the special fibre of each is a tree with one central
component, purely inseparable of degree `p^b` over `X_0`, and noncentral components of `p`-rank
`0` (l.125–134). Pulling back along the finite étale `𝒴_n → 𝒳` gives a regular semistable model
of `D_{χ,n} = D_χ ×_X Y_n` whose graph is still a tree, the noncentral trees being copied
(l.136–146). A semistable curve whose graph is a tree has a Jacobian with good reduction, and its
special fibre is the product of the Jacobians of the components (S. Bosch, W. Lütkebohmert,
M. Raynaud, *Néron Models*, §9.2, Example 8, and §9.5, Theorem 4). The image of the norm of `L`
is the pullback of `J_{Y_n}`, since the norm is `|rowSubgroup χ| q^* q_*` for `q : D_{χ,n} → Y_n`.
Its special fibre has image `J_central`, so `G` kills `J_central` when `s` kills the norm.

Proof: from `exists_specialFibre_splitting`, `exists_baseChange_eq_deckNorm`,
`GoodModel.exists_pointSplitting` and `GoodModel.comp_map_eq_one_of_pow_comp`. -/
theorem exists_special_splitting (K : IntermediateField k ℂ_[p]) [FiniteDimensional k K]
    {X : SmoothProjCurve K} (𝒥 : X.AbelJacobiSystem) (z : X.Point K)
    (hg : 2 ≤ (ofTC 𝒥.J).dimNat) (hp : 2 * (ofTC 𝒥.J).dimNat < p)
    (𝒢 : GoodModels 𝒥 z (placeSubring p (algebraMap K ℂ_[p]))) (hf : 0 < 𝒢.jac.pRank p)
    {b : ℕ} (hb : 1 ≤ b)
    (hsplit : ∀ σ : ℂ_[p] ≃ₐ[K] ℂ_[p], ∀ t : tate 𝒥 ℂ_[p] p,
      galoisTate 𝒥 p σ t - t ∈ ((p : ℤ_[p]) ^ b) • (⊤ : Submodule ℤ_[p] (tate 𝒥 ℂ_[p] p))) :
    ∃ (E : IntermediateField k ℂ_[p]) (_ : FiniteDimensional k E) (_ : Algebra K E)
      (_ : IsScalarTower K E ℂ_[p]) (t : ℕ)
      (Y : Fin t → SAV.AbVar (AlgebraicClosure (IsLocalRing.ResidueField (intSubring p E)))),
      (∀ i (x : (Y i).Point (AlgebraicClosure (IsLocalRing.ResidueField (intSubring p E)))),
        p • x = 0 → x = 0) ∧
      ∀ n, b ≤ n → ∀ χ : Row 𝒢 (comap_padicComplexInt p) p b n,
        RowCharacters.IsSelected (wSel 𝒢 (comap_padicComplexInt p) p b n
          (Standard.multTate (ofTC 𝒥.J) (PadicComplexInt p) p ⊔
            (p : ℤ_[p]) • connected 𝒥 z 𝒢 (comap_padicComplexInt p) p)) χ →
        ∀ (qD : CoverQuotient 𝒥 z ℂ_[p] (p ^ n) (rowSubgroup χ))
          (𝒥D : qD.curve.AbelJacobiSystem),
        ∃ 𝒟 : (ofTC (𝒥D.J.baseChange E)).GoodModel (intSubring p E),
          ∃ (r : ℕ) (l : Fin r → Fin t),
            ∀ (R : Type) [CommRing R]
              (f : AlgebraicClosure (IsLocalRing.ResidueField (intSubring p E)) →+* R),
              ∃ (πZ : 𝒟.PointOf (f.comp (specialGeometric (intSubring p E))) →+
                  (∀ i, Additive (specOver f ⟶ (Y (l i)).sch)))
                (ιZ : (∀ i, Additive (specOver f ⟶ (Y (l i)).sch)) →+
                  𝒟.PointOf (f.comp (specialGeometric (intSubring p E))))
                (πC : 𝒟.PointOf (f.comp (specialGeometric (intSubring p E))) →+
                  𝒟.PointOf (f.comp (specialGeometric (intSubring p E)))),
                (∀ x, ιZ (πZ x) + πC x = x) ∧
                (∀ (g : R →+* R) x, 𝒟.pointMap g rfl x = 0 →
                  ∀ i, Additive.ofMul (specOverMap g rfl ≫ (πZ x i).toMul) = 0) ∧
                ∀ (B : AbelianVariety K) (s : 𝒥D.J ⟶ B),
                  AbelianVariety.End.toHom (deckNorm qD 𝒥D
                      (subgroupOf 𝒥 p (connected 𝒥 z 𝒢 (comap_padicComplexInt p) p) n)) ≫
                    AbelianVariety.Hom.baseChange s ℂ_[p] = 1 →
                  ∀ (ℬ : (ofTC (B.baseChange E)).GoodModel (intSubring p E))
                    (G : 𝒟.sch ⟶ ℬ.sch), 𝒟.IsExtension ℬ (AbelianVariety.Hom.baseChange s E) G →
                  ∀ x, Additive.ofMul (Additive.toMul (πC x) ≫ G) = 0 := by
  have hS := exists_specialFibre_splitting p K 𝒥 z hg hp 𝒢 hf hb hsplit
  obtain ⟨E, hE, iKE, hKE, t, Y, hY, hS⟩ := hS
  have := isDiscreteValuationRing_intSubring_of_finiteDimensional p E
  refine ⟨E, hE, iKE, hKE, t, Y, hY, fun n hn χ hχ qD 𝒥D ↦ ?_⟩
  have hD := hS n hn χ hχ qD 𝒥D
  obtain ⟨𝒟, r, l, φ, ψ, ε, hφ, hψ, h, hc⟩ := hD
  -- the norm `ν` over `K`, its extension `Ν` to `𝒟`, and `Ν₀ ε = ε [m]`
  have hν := exists_baseChange_eq_deckNorm p K 𝒢 n qD 𝒥D
  obtain ⟨ν, hν⟩ := hν
  have hΝ := 𝒟.existsUnique_isExtension 𝒟
    (AbelianVariety.Hom.baseChange (AbelianVariety.End.toHom ν) E)
  obtain ⟨Ν, hΝ, -⟩ := hΝ
  have hm := hc ν hν Ν hΝ
  obtain ⟨m, hm, hmε⟩ := hm
  refine ⟨𝒟, r, l, fun R _ f ↦ ?_⟩
  have hspl := 𝒟.exists_pointSplitting φ ψ ε h R f
  obtain ⟨πZ, ιZ, πC, h1, h2, h3⟩ := hspl
  refine ⟨πZ, ιZ, πC, h1, h2, fun B s hs ℬ G hG ↦ ?_⟩
  have := hG.1
  -- `s ν = 0` over `K`, as it holds over `ℂ_p`
  have hνs : AbelianVariety.End.toHom ν ≫ s = 1 := by
    apply AbelianVariety.baseChange_injective (L := ℂ_[p])
    rw [AbelianVariety.Hom.baseChange_comp, ← AbelianVariety.End.toHom_baseChange, hν, hs,
      AbelianVariety.Hom.baseChange_one]
  refine h3 ℬ G (SAV.AbVar.GoodModel.comp_map_eq_one_of_pow_comp ?_ hΝ hG hm hmε)
  rw [← AbelianVariety.Hom.baseChange_comp, hνs, AbelianVariety.Hom.baseChange_one]

open CpExt in
/-- **Piece 1: passing to a field over which `J[p^b]` is rational** (splitlocal.tex l.99–103 and
l.115–117: the rows are extended to `T_b` and "a common finite extension `E'/k` defining the fixed
cyclic data" is chosen). There is a finite extension `K ⊆ ℂ_p` of `k` such that `Aut(ℂ_p/K)` acts
trivially on `T/p^b T`, with the data of `exists_split_factors` over `K`: a curve `X'` with
Jacobian `𝒥'`, a point `z'` and good models `𝒢'` over `O_K`, with the same dimension and
`p`-rank. Every abelian variety `B_n` built over `k` from `Z_n = C_n / (p^b L)` and
`W = T_mult + pL` becomes over `K` the `B_n` built from `𝒥'`.

Why it is true: take `K = k(J[p^b](ℂ_p))`, finite over `k` since `J[p^b]` is finite étale in
characteristic `0`, and `X' = X_K`, `𝒥' = 𝒥_K` (`AbelJacobiSystem.baseChange`), `z' = z_K`, `𝒢'`
the base change of `𝒢` to `O_K`. Then `σ ∈ Aut(ℂ_p/K)` fixes `J[p^b](ℂ_p)`, so `σ t - t` lies in
the kernel `p^b T` of `T → J[p^b]`. Dimension and `p`-rank do not change under base change. Under
`J_K(ℂ_p) = J(ℂ_p)` the connected Tate module `L` is unchanged, and so is `T_mult`: inertia of
`K` acts on `T_mult(k)` by the cyclotomic character, so `T_mult(k) ⊆ T_mult(K)`, and both are
saturated of rank `f` (`Standard.finrank_multTate`). Hence `Z_n`, `|W| E`, the projector `smallE`
and its image are the base changes to `K` of those over `k` (quotients by finite groups and
images commute with flat base change, and `smallE` is determined by its base change to `ℂ_p`). -/
theorem exists_splitting_field_setup {X : SmoothProjCurve k} (𝒥 : X.AbelJacobiSystem)
    (z : X.Point k) (hg : 2 ≤ (ofTC 𝒥.J).dimNat) (hp : 2 * (ofTC 𝒥.J).dimNat < p)
    (𝒢 : GoodModels 𝒥 z (placeSubring p (algebraMap k ℂ_[p]))) (hf : 0 < 𝒢.jac.pRank p)
    (b : ℕ) :
    ∃ (K : IntermediateField k ℂ_[p]) (_ : FiniteDimensional k K) (X' : SmoothProjCurve K)
      (𝒥' : X'.AbelJacobiSystem) (z' : X'.Point K)
      (𝒢' : GoodModels 𝒥' z' (placeSubring p (algebraMap K ℂ_[p]))),
      2 ≤ (ofTC 𝒥'.J).dimNat ∧ 2 * (ofTC 𝒥'.J).dimNat < p ∧ 0 < 𝒢'.jac.pRank p ∧
      (∀ σ : ℂ_[p] ≃ₐ[K] ℂ_[p], ∀ t : tate 𝒥' ℂ_[p] p,
        galoisTate 𝒥' p σ t - t ∈ ((p : ℤ_[p]) ^ b) • (⊤ : Submodule ℤ_[p] (tate 𝒥' ℂ_[p] p))) ∧
      ∀ n, b ≤ n → ∀ (qZ : ZQuotient 𝒥 z 𝒢 ℂ_[p] (comap_padicComplexInt p) p b n)
        (𝒥Z : qZ.curve.AbelJacobiSystem),
        ∃ (qZ' : ZQuotient 𝒥' z' 𝒢' ℂ_[p] (comap_padicComplexInt p) p b n)
          (𝒥Z' : qZ'.curve.AbelJacobiSystem),
          Nonempty (imageAV qZ' 𝒥Z' (Standard.multTate (ofTC 𝒥'.J) (PadicComplexInt p) p ⊔
              (p : ℤ_[p]) • connected 𝒥' z' 𝒢' (comap_padicComplexInt p) p) ≅
            (imageAV qZ 𝒥Z (Standard.multTate (ofTC 𝒥.J) (PadicComplexInt p) p ⊔
              (p : ℤ_[p]) • connected 𝒥 z 𝒢 (comap_padicComplexInt p) p)).baseChange K) := by
  obtain ⟨K, hK, hfix⟩ := exists_torsion_splitting_field (Ω := ℂ_[p]) (ofTC 𝒥.J)
    (N := p ^ b) (pow_pos (Fact.out : p.Prime).pos _)
  have hdim := SAVGoodModel.dimNat_baseChange_jacobian (k := K) 𝒥
  refine ⟨K, hK, X.baseChangeCurve K, 𝒥.baseChange K, baseChangeLocalPoint K z,
    baseChangeLocalGoodModels p K 𝒢, ?_, ?_, ?_,
    galoisTate_sub_mem_of_fixed (𝒥.baseChange K) (baseChange_torsion_fixed p K b 𝒥 hfix), ?_⟩
  · rwa [hdim]
  · rwa [hdim]
  · rwa [baseChangeLocalGoodModels_pRank]
  · intro n _ q 𝒥Z
    exact exists_imageAV_baseChange p 𝒢 K (map_connected_baseChange p K 𝒢) q 𝒥Z

open CpExt in
/-- **The assembly over `K`** (splitlocal.tex l.157–183): `exists_split_factors` over a field
`K ⊆ ℂ_p` finite over `k` on which `Aut(ℂ_p/K)` acts trivially on `T/p^b T`, with `E ⊇ K` finite
over `k`. Here `hL` and `hW` are the stability of `L` and the properties of `W` from §3
(`galoisTate_mem_connected_padic`, `wSub_spec`).

Proof: for `n ≥ b`, take a set `R` of representatives of the unit orbits of the selected rows,
and for `χ ∈ R` the cover `D_{χ,n}` (`exists_coverQuotient`). Then `Σ_χ s_χ t_χ = [p^a]` on `B_n`
(`splitisog`), where `a = (c-1)b + f` does not depend on `n` (`card_connQuot`). Base change to
`E` and `Standard.hasGoodReduction_of_sum_comp_eq` give a good model `𝒜` of `B_n` over `O_E`, and
the extensions `F_χ`, `G_χ` of `t_χ`, `s_χ` to the good models of piece 2 satisfy
`Σ_χ G_χ F_χ = [p^a]` by uniqueness of extensions. On points, `u_χ = π_Z ∘ F_χ` and
`v_χ = G_χ ∘ ι_Z` give `Σ_χ v_χ u_χ = [p^a]`, since `G_χ` kills `π_C` by piece 2 and piece 3. -/
theorem exists_split_factors_of_setup
    (hk : ∀ x : k, x ≠ 0 → ∃ m : ℤ, ‖algebraMap k ℂ_[p] x‖ = (p : ℝ) ^ m)
    (K : IntermediateField k ℂ_[p]) [FiniteDimensional k K]
    {X : SmoothProjCurve K} (𝒥 : X.AbelJacobiSystem) (z : X.Point K)
    (hg : 2 ≤ (ofTC 𝒥.J).dimNat) (hp : 2 * (ofTC 𝒥.J).dimNat < p)
    (𝒢 : GoodModels 𝒥 z (placeSubring p (algebraMap K ℂ_[p]))) (hf : 0 < 𝒢.jac.pRank p)
    {b : ℕ} (hb : 1 ≤ b)
    (hsplit : ∀ σ : ℂ_[p] ≃ₐ[K] ℂ_[p], ∀ t : tate 𝒥 ℂ_[p] p,
      galoisTate 𝒥 p σ t - t ∈ ((p : ℤ_[p]) ^ b) • (⊤ : Submodule ℤ_[p] (tate 𝒥 ℂ_[p] p)))
    (hL : ∀ σ : ℂ_[p] ≃ₐ[K] ℂ_[p], ∀ t ∈ connected 𝒥 z 𝒢 (comap_padicComplexInt p) p,
      galoisTate 𝒥 p σ t ∈ connected 𝒥 z 𝒢 (comap_padicComplexInt p) p)
    (hW : Standard.multTate (ofTC 𝒥.J) (PadicComplexInt p) p ⊔
          (p : ℤ_[p]) • connected 𝒥 z 𝒢 (comap_padicComplexInt p) p ≤
        connected 𝒥 z 𝒢 (comap_padicComplexInt p) p ∧
      (∀ σ : ℂ_[p] ≃ₐ[K] ℂ_[p], ∀ w ∈ Standard.multTate (ofTC 𝒥.J) (PadicComplexInt p) p ⊔
          (p : ℤ_[p]) • connected 𝒥 z 𝒢 (comap_padicComplexInt p) p,
        galoisTate 𝒥 p σ w ∈ Standard.multTate (ofTC 𝒥.J) (PadicComplexInt p) p ⊔
          (p : ℤ_[p]) • connected 𝒥 z 𝒢 (comap_padicComplexInt p) p) ∧
      Nat.card (↥(Standard.multTate (ofTC 𝒥.J) (PadicComplexInt p) p ⊔
          (p : ℤ_[p]) • connected 𝒥 z 𝒢 (comap_padicComplexInt p) p) ⧸
        ((p : ℤ_[p]) • connected 𝒥 z 𝒢 (comap_padicComplexInt p) p).comap
          (Standard.multTate (ofTC 𝒥.J) (PadicComplexInt p) p ⊔
            (p : ℤ_[p]) • connected 𝒥 z 𝒢 (comap_padicComplexInt p) p).subtype) =
        p ^ 𝒢.jac.pRank p) :
    ∃ (E : IntermediateField k ℂ_[p]) (_ : FiniteDimensional k E) (_ : Algebra K E)
      (_ : IsScalarTower K E ℂ_[p]) (a t : ℕ)
      (Y : Fin t → SAV.AbVar (AlgebraicClosure (IsLocalRing.ResidueField (intSubring p E)))),
      (∀ i (x : (Y i).Point (AlgebraicClosure (IsLocalRing.ResidueField (intSubring p E)))),
        p • x = 0 → x = 0) ∧
      ∀ n, b ≤ n → ∀ (qZ : ZQuotient 𝒥 z 𝒢 ℂ_[p] (comap_padicComplexInt p) p b n)
        (𝒥Z : qZ.curve.AbelJacobiSystem),
        ∃ 𝒜 : (ofTC ((imageAV qZ 𝒥Z (Standard.multTate (ofTC 𝒥.J) (PadicComplexInt p) p ⊔
            (p : ℤ_[p]) • connected 𝒥 z 𝒢 (comap_padicComplexInt p) p)).baseChange E)).GoodModel
            (intSubring p E),
          HasSpecialFactorization 𝒜 p a Y := by
  obtain ⟨hWL, hWσ, hWcard⟩ := hW
  obtain ⟨E, hE, _, _, t, Y, hY, hspl⟩ := exists_special_splitting p K 𝒥 z hg hp 𝒢 hf hb hsplit
  have := isDiscreteValuationRing_intSubring hk E
  -- `J[p^m](ℂ_p)` is finite
  obtain ⟨r₀, hr₀⟩ := AV.tate_card (ofTC 𝒥.J) ℂ_[p] p
  have hfin (m : ℕ) : Finite (Torsion 𝒥 ℂ_[p] (p ^ m)) :=
    Nat.finite_of_card_ne_zero (by
      rw [show Nat.card (Torsion 𝒥 ℂ_[p] (p ^ m)) = (p ^ m) ^ r₀ from hr₀ m]
      exact pow_ne_zero _ (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))
  obtain ⟨a, ha⟩ := exists_card_div_mul_card_eq_pow hfin hb hWL hf hWcard
  refine ⟨E, hE, ‹_›, ‹_›, a, t, Y, hY, fun n hn qZ 𝒥Z ↦ ?_⟩
  have := hfin n
  have : Finite (levelQuot 𝒥 z 𝒢 (comap_padicComplexInt p) p b n) := finite_levelQuot
  -- `Σ_χ s_χ t_χ = [p^a]` on `B_n`
  obtain ⟨R, hR, qD, 𝒥D, hsum⟩ := exists_rows_sum_eq hb qZ 𝒥Z _ hWL hL hWσ hsplit
  rw [ha n hn] at hsum
  -- piece 2 for the chosen rows, and the good model of `B_n`
  choose 𝒟 r l hspl using fun χ : R ↦ hspl n hn χ.1 (hR χ.1 χ.2) (qD χ) (𝒥D χ)
  obtain ⟨𝒜, F, G, hF, hG, hFG⟩ :=
    exists_goodModel_prod_eq _ _ (pow_pos (Fact.out : p.Prime).pos a) hsum 𝒟
  have := fun χ ↦ (hG χ).1
  have hE := exists_smallE_descent qZ 𝒥Z _ hL hWσ
  -- piece 3: the norm of `L_n` kills `s_χ`, so `G_χ` kills the image of `π_C`
  refine ⟨𝒜, hasSpecialFactorization_of_splitting 𝒜 p a Y 𝒟 F G hFG r l fun R' _ f χ ↦
    (hspl χ R' f).imp fun _ ↦ Exists.imp fun _ ↦ Exists.imp fun _ h ↦ ⟨h.1, h.2.1,
      h.2.2 _ _ (toHom_deckNorm_comp_rowPull qZ 𝒥Z _ hWL (qD χ) (𝒥D χ) hE) 𝒜 (G χ) (hG χ)⟩⟩

end Padic

end SplitPieces

end SectionConjecture
