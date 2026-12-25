import SectionConjecture.PartI.UnramifiedLift
import OAI.NumberTheory.Transcendence.Geo.An.SmoothLift
import OAI.NumberTheory.Transcendence.Geo.Smooth.NilLift
import OAI.NumberTheory.Transcendence.Modularity.LLC.BBranch

/-!
# Lifting along an étale map of good models (#1763, #1766)

Draft §4, `splitlocal.tex` l.266–271: the residue on `𝒴_n` supplied by `P` chooses a lift along
the étale map `𝒴_n → 𝒴_b` of the disk `Spec R → 𝒴_b`, `R = O_E[[w]]`, by henselianity, and a
lift over `O_{K'_0}` of the image of `Q`. Both lifts are henselian lifts along a smooth morphism,
and the values over `O_{ℂ_p}` are compared by the uniqueness of lifts along an étale morphism.

* `SmoothProjCurve.GoodModel.toModel`: a point `x ∈ X(D)` as a morphism `Spec D → 𝒳` to a good
  model. Points of `X` are the morphisms to `𝒳` over `O → K → D`.
* `SplitLocal.hom_ext_of_valuationSubring`, `SplitLocal.exists_lift_of_valuationSubring`: the
  valuative criterion, for a scheme separated over an affine base and for a proper scheme over `O`.
* `SplitLocal.evalInt`, `SplitLocal.residue_evalInt`: an evaluation of `O_E[[w]]` at a point of the
  open unit disk of `ℂ_p` has the residue of the constant term.
* `CpExt.range_residueFieldToCp_subset_maxUnramified`: the residue field of a finite `L/k` is that
  of its maximal unramified subextension `L₀`.
* `SplitLocal.exists_powerSeries_lift_of_etale`, `SplitLocal.exists_lift_of_etale_of_residue`: the
  two lifts.

The lifting is openai/math's `AlgebraicGeometry.Scheme.Hom.SmoothAt.exists_lift_henselian`
(EGA IV₄, Théorème 18.5.17), the uniqueness is openai/math's
`AlgebraicGeometry.Scheme.Hom.EtaleAt.ext_local`, and `O_E[[w]]` is henselian by openai/math's
`PowerSeries.henselian`, since `O_E` is (`CpExt.henselianLocalRing_intSubring`).
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

namespace SectionConjecture

/-! ### Points of a good model -/

namespace SmoothProjCurve.GoodModel

variable {K : Type} [Field K] {O : ValuationSubring K} {X : SmoothProjCurve K}
  (𝒳 : X.GoodModel O) {D : Type} [CommRing D] [Algebra K D]

/-- The morphism `Spec D → 𝒳` of a point `x ∈ X(D)`: `x` followed by `X ≅ 𝒳_K → 𝒳`. -/
def toModel (x : SAV.spec K D ⟶ X.toOver) : Spec (.of D) ⟶ 𝒳.sch.left :=
  x.left ≫ 𝒳.generic.inv.left ≫ pullback.fst _ _

/-- The morphism of a point lies over `O → K → D`. -/
theorem toModel_comp_hom (x : SAV.spec K D ⟶ X.toOver) :
    𝒳.toModel x ≫ 𝒳.sch.hom =
      Spec.map (CommRingCat.ofHom ((algebraMap K D).comp (algebraMap O K))) := by
  have h1 := Over.w 𝒳.generic.inv
  have h2 := Over.w x
  simp only [Over.mk_hom] at h2
  unfold toModel
  rw [Category.assoc, Category.assoc, pullback.condition]
  change x.left ≫ 𝒳.generic.inv.left ≫ ((genericFibre O).obj 𝒳.sch).hom ≫ _ = _
  rw [reassoc_of% h1, reassoc_of% h2, CommRingCat.ofHom_comp, Spec.map_comp]

/-- The morphism of the image of a point under `Spec D' → Spec D`. -/
theorem toModel_specMap {D' : Type} [CommRing D'] [Algebra K D'] (f : D →ₐ[K] D')
    (x : SAV.spec K D ⟶ X.toOver) :
    𝒳.toModel (SAV.specMap f ≫ x) = Spec.map (CommRingCat.ofHom f.toRingHom) ≫ 𝒳.toModel x :=
  rfl

/-- A point is determined by its morphism to the model. -/
theorem toModel_injective {x₁ x₂ : SAV.spec K D ⟶ X.toOver} (h : 𝒳.toModel x₁ = 𝒳.toModel x₂) :
    x₁ = x₂ := by
  rw [← cancel_mono 𝒳.generic.inv]
  ext1
  refine pullback.hom_ext ?_ ?_
  · simpa only [toModel, Over.comp_left, Category.assoc] using h
  · exact (Over.w (x₁ ≫ 𝒳.generic.inv)).trans (Over.w (x₂ ≫ 𝒳.generic.inv)).symm

/-- Every morphism `Spec D → 𝒳` over `O → K → D` is the morphism of a point of `X`. -/
theorem exists_toModel_eq (g : Spec (.of D) ⟶ 𝒳.sch.left)
    (hg : g ≫ 𝒳.sch.hom =
      Spec.map (CommRingCat.ofHom ((algebraMap K D).comp (algebraMap O K)))) :
    ∃ x : SAV.spec K D ⟶ X.toOver, 𝒳.toModel x = g := by
  let l : SAV.spec K D ⟶ (genericFibre O).obj 𝒳.sch :=
    Over.homMk (pullback.lift g (SAV.spec K D).hom (by
      rw [hg, CommRingCat.ofHom_comp, Spec.map_comp]; rfl)) (pullback.lift_snd _ _ _)
  refine ⟨l ≫ 𝒳.generic.hom, ?_⟩
  unfold toModel
  rw [← Over.comp_left_assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  exact pullback.lift_fst _ _ _

/-- The morphism of the image of a point under the generic fibre of `τ : 𝒳 → 𝒴`. -/
theorem toModel_map {Y : SmoothProjCurve K} (𝒴 : Y.GoodModel O) (τ : 𝒳.sch ⟶ 𝒴.sch)
    (x : SAV.spec K D ⟶ X.toOver) :
    𝒴.toModel (x ≫ 𝒳.generic.inv ≫ (genericFibre O).map τ ≫ 𝒴.generic.hom) =
      𝒳.toModel x ≫ τ.left := by
  have hi : 𝒴.generic.hom.left ≫ 𝒴.generic.inv.left = 𝟙 _ := by
    rw [← Over.comp_left, Iso.hom_inv_id, Over.id_left]
  have hf : ((genericFibre O).map τ).left ≫ pullback.fst _ _ = pullback.fst _ _ ≫ τ.left :=
    pullback.lift_fst _ _ _
  unfold toModel
  simp only [Over.comp_left, Category.assoc, reassoc_of% hi, hf]

end SmoothProjCurve.GoodModel

namespace SplitLocal

/-! ### The valuative criterion -/

/-- **Uniqueness in the valuative criterion.** Two morphisms `Spec W → X` to a scheme separated
over an affine scheme agree if they agree on `Spec F`, for a valuation subring `W` of a field `F`.
Their maps to the affine base agree since `W → F` is injective. -/
theorem hom_ext_of_valuationSubring {A : Type} [CommRing A] {X : Scheme.{0}}
    (f : X ⟶ Spec (.of A)) [IsSeparated f] {F : Type} [Field F] (W : ValuationSubring F)
    {l₁ l₂ : Spec (.of W) ⟶ X}
    (h : Spec.map (CommRingCat.ofHom (algebraMap W F)) ≫ l₁ =
      Spec.map (CommRingCat.ofHom (algebraMap W F)) ≫ l₂) : l₁ = l₂ := by
  have hf : l₁ ≫ f = l₂ ≫ f := by
    obtain ⟨u₁, hu₁⟩ := Spec.map_surjective (l₁ ≫ f)
    obtain ⟨u₂, hu₂⟩ := Spec.map_surjective (l₂ ≫ f)
    have h' : Spec.map (u₁ ≫ CommRingCat.ofHom (algebraMap W F)) =
        Spec.map (u₂ ≫ CommRingCat.ofHom (algebraMap W F)) := by
      rw [Spec.map_comp, Spec.map_comp, hu₁, hu₂, reassoc_of% h]
    have h'' := Spec.map_injective h'
    rw [← hu₁, ← hu₂]
    congr 1
    ext a
    exact congrArg (fun φ => φ.hom a) h''
  have hu : ValuativeCriterion.Uniqueness f := IsSeparated.valuativeCriterion f
  let sq : ValuativeCommSq f :=
    { R := W
      K := F
      i₁ := Spec.map (CommRingCat.ofHom (algebraMap W F)) ≫ l₁
      i₂ := l₁ ≫ f
      commSq := ⟨by rw [Category.assoc]⟩ }
  have := hu sq
  have e := Subsingleton.elim (α := sq.commSq.LiftStruct) ⟨l₁, rfl, rfl⟩ ⟨l₂, h.symm, hf.symm⟩
  exact congrArg CommSq.LiftStruct.l e

/-- **Existence in the valuative criterion.** A morphism `Spec F → X` to a proper scheme `X` over
`O`, compatible with `O → K → F`, extends to `Spec W` for a valuation subring `W` of `F` over
`O`. -/
theorem exists_lift_of_valuationSubring {K : Type} [Field K] {O : ValuationSubring K}
    (X : Over (Spec (.of O))) [IsProper X.hom] {F : Type} [Field F] [Algebra K F]
    {W : ValuationSubring F} (hW : W.comap (algebraMap K F) = O) (g : Spec (.of F) ⟶ X.left)
    (hg : g ≫ X.hom = Spec.map (CommRingCat.ofHom ((algebraMap K F).comp (algebraMap O K)))) :
    ∃ l : Spec (.of W) ⟶ X.left, l ≫ X.hom = Spec.map (CommRingCat.ofHom (integralMap hW)) ∧
      Spec.map (CommRingCat.ofHom (algebraMap W F)) ≫ l = g := by
  have hp : ValuativeCriterion X.hom := by
    have h : IsProper X.hom := inferInstance
    rw [IsProper.eq_valuativeCriterion] at h
    exact h.1.1.1
  let sq : ValuativeCommSq X.hom :=
    { R := W
      K := F
      i₁ := g
      i₂ := Spec.map (CommRingCat.ofHom (integralMap hW))
      commSq := ⟨by rw [hg, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
        algebraMap_comp_integralMap]⟩ }
  obtain ⟨l, hl, hb⟩ := (hp.existence sq).exists_lift
  exact ⟨l, hb, hl⟩

/-- `Spec` of a composite of ring maps. -/
@[reassoc]
theorem specMap_ofHom_comp {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (f : A →+* B)
    (g : B →+* C) :
    Spec.map (CommRingCat.ofHom g) ≫ Spec.map (CommRingCat.ofHom f) =
      Spec.map (CommRingCat.ofHom (g.comp f)) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]

/-- `Spec g ≫ Spec f = Spec g' ≫ Spec f'` when `g ∘ f = g' ∘ f'`. -/
@[reassoc]
theorem specMap_ofHom_comp_eq {A B B' C : Type} [CommRing A] [CommRing B] [CommRing B']
    [CommRing C] {f : A →+* B} {g : B →+* C} {f' : A →+* B'} {g' : B' →+* C}
    (h : g.comp f = g'.comp f') :
    Spec.map (CommRingCat.ofHom g) ≫ Spec.map (CommRingCat.ofHom f) =
      Spec.map (CommRingCat.ofHom g') ≫ Spec.map (CommRingCat.ofHom f') := by
  rw [specMap_ofHom_comp, specMap_ofHom_comp, h]

/-! ### The disk `Spec O_E[[w]]` and its evaluations -/

section PowerSeries

open CpExt

variable (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [Algebra k ℂ_[p]]
  (E : IntermediateField k ℂ_[p])

/-- The residue map `O_E[[w]] → κ_E`, `f ↦ f(0) mod 𝔪_E`. -/
abbrev powerSeriesResidue : PowerSeries (intSubring p E) →+* ResidueField (intSubring p E) :=
  (residue _).comp PowerSeries.constantCoeff

/-- The residue map of `O_E[[w]]` is surjective. -/
theorem powerSeriesResidue_surjective : Function.Surjective (powerSeriesResidue p E) := by
  intro c
  obtain ⟨a, rfl⟩ := residue_surjective c
  exact ⟨PowerSeries.C a, by simp⟩

variable {E} {D : Type} [CommRing D] [Algebra E D]

/-- The evaluation `O_E[[w]] → O_{ℂ_p}` of an `E`-algebra map `e : D → ℂ_p` with
`‖e(i(r))‖ ≤ 1` for all `r`. -/
def evalInt (i : PowerSeries (intSubring p E) →+* D) (e : D →ₐ[E] ℂ_[p])
    (he : ∀ r, ‖e (i r)‖ ≤ 1) : PowerSeries (intSubring p E) →+* PadicComplexInt p :=
  ((e : D →+* ℂ_[p]).comp i).codRestrict (PadicComplexInt p).toSubring fun r =>
    (Standard.mem_padicComplexInt_iff _).mpr (he r)

/-- `evalInt` followed by `O_{ℂ_p} → ℂ_p` is `e ∘ i`. -/
theorem algebraMap_comp_evalInt (i : PowerSeries (intSubring p E) →+* D) (e : D →ₐ[E] ℂ_[p])
    (he : ∀ r, ‖e (i r)‖ ≤ 1) :
    (algebraMap (PadicComplexInt p) ℂ_[p]).comp (evalInt p i e he) = (e : D →+* ℂ_[p]).comp i :=
  rfl

/-- **An evaluation at a point of the open unit disk is local on `O_E[[w]]`**: its residue is that
of the constant term, for `i : O_E[[w]] → D` that is `O_E → E → D` on constants. -/
theorem residue_evalInt (i : PowerSeries (intSubring p E) →+* D)
    (hiC : ∀ a, i (PowerSeries.C a) = algebraMap E D a) (e : D →ₐ[E] ℂ_[p])
    (he : ∀ r, ‖e (i r)‖ ≤ 1) (hX : ‖e (i PowerSeries.X)‖ < 1)
    (r : PowerSeries (intSubring p E)) :
    residue _ (evalInt p i e he r) = residueFieldToCp p E (powerSeriesResidue p E r) := by
  rw [RingHom.comp_apply, residueFieldToCp_residue]
  refine (Ideal.Quotient.eq).mpr ?_
  obtain ⟨s, hs⟩ : PowerSeries.X ∣ r - PowerSeries.C (PowerSeries.constantCoeff r) := by
    rw [PowerSeries.X_dvd_iff]
    simp
  have hC : evalInt p i e he (PowerSeries.C (PowerSeries.constantCoeff r)) =
      LocalCover.intSubringToPadicComplexInt p E (PowerSeries.constantCoeff r) := by
    apply Subtype.ext
    change e (i _) = _
    rw [hiC, AlgHom.commutes]
    rfl
  rw [← hC, ← map_sub, hs, map_mul, MetroLevels.mem_maximalIdeal_iff]
  change ‖e (i PowerSeries.X) * e (i s)‖ < 1
  rw [norm_mul]
  calc ‖e (i PowerSeries.X)‖ * ‖e (i s)‖ ≤ ‖e (i PowerSeries.X)‖ * 1 :=
        mul_le_mul_of_nonneg_left (he s) (norm_nonneg _)
    _ < 1 := by rwa [mul_one]

end PowerSeries

end SplitLocal

/-! ### The residue field of `L₀` -/

namespace CpExt

variable (p : ℕ) [Fact p.Prime]

/-- Every nonzero element `c` of the residue field `F̄_p` of `ℂ_p` is a root of unity of an order
`m` with `m = -1` in `F̄_p`: `c` lies in a finite field `F_q`, and `m = q - 1`. -/
theorem exists_pow_eq_one_residueField {c : ResidueField (PadicComplexInt p)} (hc : c ≠ 0) :
    ∃ m : ℕ, 0 < m ∧ (m : ResidueField (PadicComplexInt p)) = -1 ∧ c ^ m = 1 := by
  have : CharP (ResidueField (PadicComplexInt p)) p := MetroLevels.charP_residueField
  let : Algebra (ZMod p) (ResidueField (PadicComplexInt p)) :=
    (ZMod.castHom (dvd_refl p) _).toAlgebra
  have := Standard.isAlgebraic_padicComplexResidue p
  let F := IntermediateField.adjoin (ZMod p) {c}
  have : FiniteDimensional (ZMod p) F :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic c).isIntegral
  have : Finite F := Module.finite_of_finite (ZMod p)
  have : Fintype F := Fintype.ofFinite F
  have hcF : c ∈ F := IntermediateField.mem_adjoin_simple_self _ _
  have hq1 : 1 < Fintype.card F := Fintype.one_lt_card
  have h0 : ((Fintype.card F : ℕ) : F) = 0 := FiniteField.cast_card_eq_zero F
  have h0' : ((Fintype.card F : ℕ) : ResidueField (PadicComplexInt p)) = 0 :=
    (map_natCast F.val _).symm.trans (by rw [h0, map_zero])
  have h1 := FiniteField.pow_card_sub_one_eq_one (⟨c, hcF⟩ : F) fun h => hc (congrArg Subtype.val h)
  refine ⟨Fintype.card F - 1, by omega, ?_, ?_⟩
  · rw [Nat.cast_sub hq1.le, h0', Nat.cast_one, zero_sub]
  · simpa using congrArg Subtype.val h1

variable {k : Type} [Field k] [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] [Algebra k ℂ_[p]]
  [IsScalarTower ℚ_[p] k ℂ_[p]]

/-- **The residue field of `L` is that of `L₀`** (draft §4 l.266–269, `κ_{K'} = κ_{K'_0}`): inside
the residue field of `ℂ_p`, the residue field of `O_L` lies in that of `O_{L₀}`, for the maximal
unramified subextension `L₀` of `L/k`. A nonzero residue class of `L` is a root of unity of an
order `m` prime to `p` (`exists_pow_eq_one_residueField`), and Hensel's lemma in `O_L` lifts it to
an `m`-th root of unity in `L`, which lies in `L₀`. -/
theorem range_residueFieldToCp_subset_maxUnramified (L : IntermediateField k ℂ_[p])
    (hL : FiniteDimensional k L) :
    Set.range (residueFieldToCp p L) ⊆ Set.range (residueFieldToCp p (maxUnramified p k L)) := by
  rintro _ ⟨c₀, rfl⟩
  by_cases hc₀ : c₀ = 0
  · exact ⟨0, by rw [hc₀, map_zero, map_zero]⟩
  have hc : residueFieldToCp p L c₀ ≠ 0 := (map_ne_zero _).mpr hc₀
  obtain ⟨m, hm0, hmκ, hcm⟩ := exists_pow_eq_one_residueField p hc
  have hc₀m : c₀ ^ m = 1 :=
    (residueFieldToCp p L).injective (by rw [map_pow, hcm, _root_.map_one])
  have hmL : IsUnit ((m : ℕ) : intSubring p L) := by
    rw [← residue_ne_zero_iff_isUnit, map_natCast]
    intro h
    have h' := congrArg (residueFieldToCp p L) h
    rw [map_natCast, map_zero, hmκ] at h'
    exact neg_ne_zero.mpr one_ne_zero h'
  have : CharP (ResidueField (PadicComplexInt p)) p := MetroLevels.charP_residueField
  have hcop : m.Coprime p := by
    refine Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd Fact.out).mpr ?_)
    rintro ⟨d, hd⟩
    rw [hd, Nat.cast_mul, CharP.cast_eq_zero, zero_mul] at hmκ
    exact neg_ne_zero.mpr one_ne_zero hmκ.symm
  have := henselianLocalRing_intSubring p L hL
  obtain ⟨w, hw, hwc⟩ := exists_pow_eq_one_residue_eq hmL hm0.ne' hc₀m
  have hwμ : ((w : L) : ℂ_[p]) ∈ primeToPRootsOfUnity p := ⟨m, hm0, hcop, by
    simpa using congrArg (fun z : intSubring p L => ((z : L) : ℂ_[p])) hw⟩
  have hw₀ : ((w : L) : ℂ_[p]) ∈ maxUnramified p k L :=
    IntermediateField.subset_adjoin k _ ⟨(w : L).2, hwμ⟩
  refine ⟨residue _ (⟨⟨_, hw₀⟩, w.2⟩ : intSubring p (maxUnramified p k L)), ?_⟩
  rw [residueFieldToCp_residue, ← hwc, residueFieldToCp_residue]
  rfl

end CpExt

/-! ### Lifting along an étale morphism -/

namespace SplitLocal

open CpExt

variable (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [Algebra ℚ_[p] k]
  [FiniteDimensional ℚ_[p] k] [Algebra k ℂ_[p]] [IsScalarTower ℚ_[p] k ℂ_[p]]

/-- **A disk lifts along an étale morphism through a point** (draft §4, `splitlocal.tex`
l.266–271). Let `τ : Y → Y'` be étale, `E/k` finite, `R = O_E[[w]]`, and `ε : R → O_{ℂ_p}` with
the residue of the constant term (an evaluation at a point of the open unit disk,
`residue_evalInt`). Let `δ : Spec R → Y'` and `a : Spec O_E → Y` with `δ ∘ ε = τ ∘ a` over
`O_{ℂ_p}`. Then `δ = τ ∘ δ'` for a `δ' : Spec R → Y` with `δ' ∘ ε = a` over `O_{ℂ_p}`.

Proof: `R` is henselian (openai/math's `PowerSeries.henselian`), with residue field `κ_E`. The
closed point of `δ` is the image of the reduction `r` of `a`: both give the reduction of
`δ ∘ ε = τ ∘ a`, and `κ_E → F̄_p` is injective. As `τ` is smooth, `δ` lifts to `δ'` with closed
point `r` (openai/math's `AlgebraicGeometry.Scheme.Hom.SmoothAt.exists_lift_henselian`). Then
`δ' ∘ ε` and `a` over `O_{ℂ_p}` lie over the same point of `Y'` and have the same reduction, so
they agree since `τ` is étale (openai/math's `AlgebraicGeometry.Scheme.Hom.EtaleAt.ext_local`). -/
theorem exists_powerSeries_lift_of_etale {Y Y' : Scheme.{0}} (τ : Y ⟶ Y') [Etale τ]
    (E : IntermediateField k ℂ_[p]) (hE : FiniteDimensional k E)
    (ε : PowerSeries (intSubring p E) →+* PadicComplexInt p)
    (hε : ∀ r, residue _ (ε r) = residueFieldToCp p E (powerSeriesResidue p E r))
    (δ : Spec (.of (PowerSeries (intSubring p E))) ⟶ Y') (a : Spec (.of (intSubring p E)) ⟶ Y)
    (h : Spec.map (CommRingCat.ofHom ε) ≫ δ =
      Spec.map (CommRingCat.ofHom (LocalCover.intSubringToPadicComplexInt p E)) ≫ a ≫ τ) :
    ∃ δ' : Spec (.of (PowerSeries (intSubring p E))) ⟶ Y, δ' ≫ τ = δ ∧
      Spec.map (CommRingCat.ofHom ε) ≫ δ' =
        Spec.map (CommRingCat.ofHom (LocalCover.intSubringToPadicComplexInt p E)) ≫ a := by
  have := henselianLocalRing_intSubring p E hE
  have : HenselianLocalRing (PowerSeries (intSubring p E)) := PowerSeries.henselian
  set ι := LocalCover.intSubringToPadicComplexInt p E
  set j := residueFieldToCp p E
  set pR := powerSeriesResidue p E
  have h1 : (residue (PadicComplexInt p)).comp ε = j.comp pR := RingHom.ext hε
  have h2 : (residue (PadicComplexInt p)).comp ι = j.comp (residue _) :=
    RingHom.ext fun z => (residueFieldToCp_residue p E z).symm
  have hpR : IsLocalHom pR := IsLocalHom.of_surjective pR (powerSeriesResidue_surjective p E)
  -- the reduction of `a` lies over the closed point of `δ`
  let x : Y.pt (ResidueField (intSubring p E)) := ⟨Spec.map (CommRingCat.ofHom (residue _)) ≫ a⟩
  have hx : τ.pt x = (⟨δ⟩ : Y'.pt _).map pR := by
    apply Scheme.pt.ext
    apply spec_comp_injective j j.injective
    change Spec.map (CommRingCat.ofHom j) ≫ Spec.map (CommRingCat.ofHom (residue _)) ≫ a ≫ τ =
      Spec.map (CommRingCat.ofHom j) ≫ Spec.map (CommRingCat.ofHom pR) ≫ δ
    rw [specMap_ofHom_comp_assoc, specMap_ofHom_comp_assoc, ← h1, ← h2,
      ← specMap_ofHom_comp_assoc, ← specMap_ofHom_comp_assoc, h]
  -- the henselian lift
  obtain ⟨z, hz, hzτ⟩ := (Scheme.Hom.smoothAt τ x.support).exists_lift_henselian
    (powerSeriesResidue_surjective p E) hx
  have hzτ' : z.hom ≫ τ = δ := congrArg Scheme.pt.hom hzτ
  refine ⟨z.hom, hzτ', ?_⟩
  have hz' : Spec.map (CommRingCat.ofHom pR) ≫ z.hom =
      Spec.map (CommRingCat.ofHom (residue _)) ≫ a := congrArg Scheme.pt.hom hz
  -- its value at `ε` is `a`
  have e := (Scheme.Hom.etaleAt τ _).ext_local (p := residue (PadicComplexInt p))
    (a := ⟨Spec.map (CommRingCat.ofHom ε) ≫ z.hom⟩)
    (b := ⟨Spec.map (CommRingCat.ofHom ι) ≫ a⟩) rfl ?_ ?_
  · exact congrArg Scheme.pt.hom e
  · apply Scheme.pt.ext
    change Spec.map (CommRingCat.ofHom (residue _)) ≫ Spec.map (CommRingCat.ofHom ε) ≫ z.hom =
      Spec.map (CommRingCat.ofHom (residue _)) ≫ Spec.map (CommRingCat.ofHom ι) ≫ a
    rw [specMap_ofHom_comp_assoc, specMap_ofHom_comp_assoc, h1, h2,
      ← specMap_ofHom_comp_assoc pR j, hz', specMap_ofHom_comp_assoc]
  · apply Scheme.pt.ext
    change (Spec.map (CommRingCat.ofHom ε) ≫ z.hom) ≫ τ =
      (Spec.map (CommRingCat.ofHom ι) ≫ a) ≫ τ
    rw [Category.assoc, Category.assoc, hzτ']
    exact h

/-- **A point lifts along an étale morphism over a field with the same residue field** (draft §4,
`splitlocal.tex` l.266–269). Let `τ : Y → Y'` be étale, `L₀/k` finite with the residue field of
`L` contained in that of `L₀`. Let `b : Spec O_{ℂ_p} → Y` have the reduction of `a : Spec O_L → Y`,
and let `τ ∘ b` be a `q : Spec O_{L₀} → Y'` over `O_{ℂ_p}`. Then `q = τ ∘ Q` for a
`Q : Spec O_{L₀} → Y` with `b = Q` over `O_{ℂ_p}`.

Proof: the reduction of `b` is defined over `κ_L`, hence over `κ_{L₀}`
(`AlgebraicGeometry.Scheme.pt.exists_map_field_iff`), as a point `r` over the reduction of `q`.
`O_{L₀}` is henselian (`CpExt.henselianLocalRing_intSubring`), so `q` lifts to `Q` with
reduction `r` (openai/math's `AlgebraicGeometry.Scheme.Hom.SmoothAt.exists_lift_henselian`). Then
`b` and `Q` over `O_{ℂ_p}` lie over the same point of `Y'` and have the same reduction, so they
agree since `τ` is étale (openai/math's `AlgebraicGeometry.Scheme.Hom.EtaleAt.ext_local`). -/
theorem exists_lift_of_etale_of_residue {Y Y' : Scheme.{0}} (τ : Y ⟶ Y') [Etale τ]
    {L L₀ : IntermediateField k ℂ_[p]} (hL₀ : FiniteDimensional k L₀)
    (hres : Set.range (residueFieldToCp p L) ⊆ Set.range (residueFieldToCp p L₀))
    (b : Spec (.of (PadicComplexInt p)) ⟶ Y) (a : Spec (.of (intSubring p L)) ⟶ Y)
    (hab : Spec.map (CommRingCat.ofHom (residue _)) ≫ b =
      Spec.map (CommRingCat.ofHom (residue _)) ≫
        Spec.map (CommRingCat.ofHom (LocalCover.intSubringToPadicComplexInt p L)) ≫ a)
    (q : Spec (.of (intSubring p L₀)) ⟶ Y')
    (hq : b ≫ τ = Spec.map (CommRingCat.ofHom (LocalCover.intSubringToPadicComplexInt p L₀)) ≫ q) :
    ∃ Q : Spec (.of (intSubring p L₀)) ⟶ Y, Q ≫ τ = q ∧
      b = Spec.map (CommRingCat.ofHom (LocalCover.intSubringToPadicComplexInt p L₀)) ≫ Q := by
  have := henselianLocalRing_intSubring p L₀ hL₀
  set ι := LocalCover.intSubringToPadicComplexInt p L
  set ι₀ := LocalCover.intSubringToPadicComplexInt p L₀
  set j := residueFieldToCp p L
  set j₀ := residueFieldToCp p L₀
  have h2 : (residue (PadicComplexInt p)).comp ι = j.comp (residue _) :=
    RingHom.ext fun z => (residueFieldToCp_residue p L z).symm
  have h2₀ : (residue (PadicComplexInt p)).comp ι₀ = j₀.comp (residue _) :=
    RingHom.ext fun z => (residueFieldToCp_residue p L₀ z).symm
  -- the reduction `s` of `b` is that of `a`, defined over `κ_L`, hence over `κ_{L₀}`
  let s : Y.pt (ResidueField (PadicComplexInt p)) :=
    ⟨Spec.map (CommRingCat.ofHom (residue _)) ≫ b⟩
  have hs : (⟨Spec.map (CommRingCat.ofHom (residue _)) ≫ a⟩ : Y.pt _).map j = s := by
    apply Scheme.pt.ext
    change Spec.map (CommRingCat.ofHom j) ≫ Spec.map (CommRingCat.ofHom (residue _)) ≫ a = _
    rw [specMap_ofHom_comp_assoc, ← h2, ← specMap_ofHom_comp_assoc, ← hab]
  have hsub : Set.range s.eval ⊆ Set.range j₀ :=
    ((Scheme.pt.exists_map_field_iff j s).mp ⟨_, hs⟩).trans hres
  obtain ⟨r, hr⟩ := (Scheme.pt.exists_map_field_iff j₀ s).mpr hsub
  have hr' : Spec.map (CommRingCat.ofHom j₀) ≫ r.hom =
      Spec.map (CommRingCat.ofHom (residue _)) ≫ b := congrArg Scheme.pt.hom hr
  -- `r` lies over the reduction of `q`
  have hx : τ.pt r = (⟨q⟩ : Y'.pt _).map (residue _) := by
    apply Scheme.pt.map_field_injective j₀
    apply Scheme.pt.ext
    change Spec.map (CommRingCat.ofHom j₀) ≫ r.hom ≫ τ =
      Spec.map (CommRingCat.ofHom j₀) ≫ Spec.map (CommRingCat.ofHom (residue _)) ≫ q
    rw [reassoc_of% hr', hq, specMap_ofHom_comp_assoc, specMap_ofHom_comp_assoc, h2₀]
  -- the henselian lift
  obtain ⟨Q, hQ, hQτ⟩ := (Scheme.Hom.smoothAt τ r.support).exists_lift_henselian
    residue_surjective hx
  have hQτ' : Q.hom ≫ τ = q := congrArg Scheme.pt.hom hQτ
  refine ⟨Q.hom, hQτ', ?_⟩
  have hQ' : Spec.map (CommRingCat.ofHom (residue _)) ≫ Q.hom = r.hom :=
    congrArg Scheme.pt.hom hQ
  -- its value over `O_{ℂ_p}` is `b`
  have e := (Scheme.Hom.etaleAt τ _).ext_local (p := residue (PadicComplexInt p))
    (a := ⟨b⟩) (b := ⟨Spec.map (CommRingCat.ofHom ι₀) ≫ Q.hom⟩) rfl ?_ ?_
  · exact congrArg Scheme.pt.hom e
  · apply Scheme.pt.ext
    change Spec.map (CommRingCat.ofHom (residue _)) ≫ b =
      Spec.map (CommRingCat.ofHom (residue _)) ≫ Spec.map (CommRingCat.ofHom ι₀) ≫ Q.hom
    rw [specMap_ofHom_comp_assoc, h2₀, ← specMap_ofHom_comp_assoc, hQ', hr']
  · apply Scheme.pt.ext
    change b ≫ τ = (Spec.map (CommRingCat.ofHom ι₀) ≫ Q.hom) ≫ τ
    rw [Category.assoc, hQτ']
    exact hq

end SplitLocal

end SectionConjecture
