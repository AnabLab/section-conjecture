import SectionConjecture.AbelianVarieties.GoodReductionGalois
import SectionConjecture.Standard.UnramifiedValueGroup
import SectionConjecture.AbelianVarieties.ReductionMod

/-!
# Points over `\widehat{k^{ur}}` modulo `p` (#715)

Draft §2, `intnorms.tex` l.426–427: "two unramified lifts of a reduction agree modulo `p`".
Let `k/ℚ_p` be unramified, so that `|k^×| = p^ℤ`, and let `𝒜` be a good model of `A` over
`O_k`. The ring of integers `O` of `\widehat{k^{ur}}` has maximal ideal `p O`. A point
`y ∈ A(\widehat{k^{ur}})` extends to `𝒜(O)`, and the extension of its image in `A(ℂ_p)` is
the image of that point. So its reduction modulo `p` over `O_{ℂ_p}` factors through
`𝒜(O/p O) = 𝒜(κ)`, and `𝒜(κ) → 𝒜(F̄_p)` is injective.

* `GoodModel.integralPoint_map`: the extension of points over valuation rings is natural.
* `GoodModel.pointMap_injective`: `𝒜(R) → 𝒜(R')` is injective for an injective local
  homomorphism of local rings, since a morphism out of `Spec R` is a point of `𝒜` with a local
  homomorphism out of its stalk (`SpecToEquivOfLocalRing`).
* `CpExt.unramifiedCompletionField`: `\widehat{k^{ur}}` as a subfield of `ℂ_p`.
* `CpExt.exists_norm_eq_zpow`: its value group is `p^ℤ`, by the standard result
  `Standard.exists_norm_eq_of_mem_adjoin_primeToPRootsOfUnity`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace SectionConjecture

/-! ### Naturality of the extension of points -/

section Naturality

variable {k : Type} [Field k] {A : SAV.AbVar k} {O : ValuationSubring k} (𝒜 : A.GoodModel O)
  {Ω Ω' : Type} [Field Ω] [Field Ω'] [Algebra k Ω] [Algebra k Ω'] {W : ValuationSubring Ω}
  {W' : ValuationSubring Ω'}

/-- `GoodModel.pointMap` along equal ring maps. -/
theorem _root_.SAV.AbVar.GoodModel.pointMap_congr {R R' : Type} [CommRing R] [CommRing R']
    {f : O →+* R} {f' : O →+* R'} {u v : R →+* R'} (huv : u = v) (hu : u.comp f = f')
    (hv : v.comp f = f') (x : 𝒜.PointOf f) : 𝒜.pointMap u hu x = 𝒜.pointMap v hv x := by
  subst huv
  rfl

/-- `GoodModel.pointMap` along equal ring maps, transporting the compatibility. -/
theorem _root_.SAV.AbVar.GoodModel.pointMap_congr' {R R' : Type} [CommRing R] [CommRing R']
    {f : O →+* R} {f' : O →+* R'} {u v : R →+* R'} (huv : u = v) (hu : u.comp f = f')
    (x : 𝒜.PointOf f) : 𝒜.pointMap u hu x = 𝒜.pointMap v (huv ▸ hu) x := by
  subst huv
  rfl

theorem algHom_comp_generic (τ : Ω →ₐ[k] Ω') :
    (τ : Ω →+* Ω').comp ((algebraMap k Ω).comp (algebraMap O k)) =
      (algebraMap k Ω').comp (algebraMap O k) :=
  RingHom.ext fun x => τ.commutes (x : k)

/-- `A(Ω) → 𝒜(Ω)` is natural in `Ω`. -/
theorem _root_.SAV.AbVar.GoodModel.genericPoint_algHom (τ : Ω →ₐ[k] Ω') (x : A.Point Ω) :
    𝒜.genericPoint (A.map τ x) =
      𝒜.pointMap (τ : Ω →+* Ω') (algHom_comp_generic τ) (𝒜.genericPoint x) := by
  change Additive.ofMul (SAV.AbVar.GoodModel.specGeneric O Ω' ≫
      ((Over.mapPullbackAdj _).homEquiv _ _).symm
        ((SAV.specMap τ ≫ Additive.toMul x) ≫ 𝒜.generic.inv)) =
    Additive.ofMul (specOverMap _ _ ≫ SAV.AbVar.GoodModel.specGeneric O Ω ≫ _)
  rw [Category.assoc, Adjunction.homEquiv_naturality_left_symm, ← Category.assoc,
    ← Category.assoc]
  congr 2

variable (hW : W.comap (algebraMap k Ω) = O) (hW' : W'.comap (algebraMap k Ω') = O)

theorem comp_integralMap (τ : Ω →ₐ[k] Ω') (τW : W →+* W') (hτW : ∀ w, (τW w : Ω') = τ w) :
    τW.comp (integralMap hW) = integralMap hW' :=
  RingHom.ext fun o => Subtype.ext ((hτW _).trans (τ.commutes (o : k)))

/-- **The extension of points over valuation rings is natural**: for `τ : Ω → Ω'` mapping `W`
into `W'`, the extension to `𝒜(W')` of `τ(x)` is the image of the extension to `𝒜(W)` of `x`. -/
theorem _root_.SAV.AbVar.GoodModel.integralPoint_map (τ : Ω →ₐ[k] Ω') (τW : W →+* W')
    (hτW : ∀ w, (τW w : Ω') = τ w) (x : A.Point Ω) :
    (𝒜.integralPointEquiv hW').symm (𝒜.genericPoint (A.map τ x)) =
      𝒜.pointMap τW (comp_integralMap hW hW' τ τW hτW)
        ((𝒜.integralPointEquiv hW).symm (𝒜.genericPoint x)) := by
  have hres (y : 𝒜.PointOf (integralMap hW)) :
      𝒜.restrictGeneric hW' (𝒜.pointMap τW (comp_integralMap hW hW' τ τW hτW) y) =
        𝒜.pointMap (τ : Ω →+* Ω') (algHom_comp_generic τ) (𝒜.restrictGeneric hW y) := by
    unfold SAV.AbVar.GoodModel.restrictGeneric
    rw [pointMap_pointMap, pointMap_pointMap]
    exact 𝒜.pointMap_congr (RingHom.ext fun w => hτW w) _ _ y
  apply (𝒜.integralPointEquiv hW').injective
  rw [AddEquiv.apply_symm_apply]
  change _ = 𝒜.restrictGeneric hW' _
  rw [hres, 𝒜.genericPoint_algHom]
  congr 1
  exact ((𝒜.integralPointEquiv hW).apply_symm_apply (𝒜.genericPoint x)).symm

end Naturality

/-! ### Points over local rings -/

section Local

variable {R R' : Type} [CommRing R] [CommRing R'] [IsLocalRing R] [IsLocalRing R']

/-- Precomposition with `Spec R' → Spec R` is injective for an injective local homomorphism
`R → R'` of local rings. -/
theorem spec_comp_injective (σ : R →+* R') [IsLocalHom σ] (hσ : Function.Injective σ)
    {X : Scheme.{0}} {u v : Spec (.of R) ⟶ X}
    (h : Spec.map (CommRingCat.ofHom σ) ≫ u = Spec.map (CommRingCat.ofHom σ) ≫ v) : u = v := by
  have key (w : Spec (.of R) ⟶ X) : Spec.map (CommRingCat.ofHom σ) ≫ w =
      (SpecToEquivOfLocalRing X (.of R')).symm
        ⟨_, Scheme.stalkClosedPointTo w ≫ CommRingCat.ofHom σ,
          inferInstanceAs (IsLocalHom (σ.comp (Scheme.stalkClosedPointTo w).hom))⟩ := by
    conv_lhs => rw [← Scheme.Spec_stalkClosedPointTo_fromSpecStalk w]
    rw [SpecToEquivOfLocalRing_symm_apply, Spec.map_comp, Category.assoc]
  rw [key, key] at h
  obtain ⟨e, he⟩ := SpecToEquivOfLocalRing_eq_iff.mp
    ((SpecToEquivOfLocalRing X (.of R')).symm.injective h)
  apply (SpecToEquivOfLocalRing X (.of R)).injective
  refine SpecToEquivOfLocalRing_eq_iff.mpr ⟨e, ?_⟩
  ext a
  apply hσ
  exact congr($(he).hom a)

variable {k : Type} [Field k] {A : SAV.AbVar k} {O : ValuationSubring k} (𝒜 : A.GoodModel O)

/-- `𝒜(R) → 𝒜(R')` is injective for an injective local homomorphism of local rings. -/
theorem _root_.SAV.AbVar.GoodModel.pointMap_injective {f : O →+* R} {f' : O →+* R'}
    (σ : R →+* R') [IsLocalHom σ] (hσ : Function.Injective σ) (h : σ.comp f = f') :
    Function.Injective (𝒜.pointMap σ h) := fun _ _ huv =>
  Additive.toMul.injective (Over.OverMorphism.ext
    (spec_comp_injective σ hσ (congrArg (fun Q => (Additive.toMul Q).left) huv)))

end Local

/-! ### `\widehat{k^{ur}}` and its ring of integers -/

namespace CpExt

variable (p : ℕ) [Fact p.Prime]

theorem mem_padicComplexInt_iff (x : ℂ_[p]) : x ∈ PadicComplexInt p ↔ ‖x‖ ≤ 1 := by
  rw [PadicComplex.norm_eq_norm]
  exact (Valued.toNormedField.norm_le_one_iff (x := x)).symm

theorem norm_natCast_p : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
  have h := PadicComplex.norm_extends' p (p : ℚ_[p])
  rw [Padic.norm_p] at h
  rw [← h]
  congr 1
  exact (map_natCast (algebraMap ℚ_[p] ℂ_[p]) p).symm

theorem norm_eq_one_of_isUnit {u : PadicComplexInt p} (hu : IsUnit u) : ‖(u : ℂ_[p])‖ = 1 := by
  obtain ⟨u, rfl⟩ := hu
  have h1 := (mem_padicComplexInt_iff p _).mp (u : PadicComplexInt p).2
  have h2 := (mem_padicComplexInt_iff p _).mp (↑u⁻¹ : PadicComplexInt p).2
  have h3 : ((u : PadicComplexInt p) : ℂ_[p]) * ((↑u⁻¹ : PadicComplexInt p) : ℂ_[p]) = 1 := by
    rw [← MulMemClass.coe_mul, Units.mul_inv, OneMemClass.coe_one]
  have h4 := congrArg norm h3
  rw [norm_mul, norm_one] at h4
  nlinarith [norm_nonneg ((u : PadicComplexInt p) : ℂ_[p]),
    norm_nonneg ((↑u⁻¹ : PadicComplexInt p) : ℂ_[p])]

theorem natCast_mem_maximalIdeal :
    (p : PadicComplexInt p) ∈ IsLocalRing.maximalIdeal (PadicComplexInt p) := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  have h := norm_eq_one_of_isUnit p hu
  rw [show ((p : PadicComplexInt p) : ℂ_[p]) = (p : ℂ_[p]) from rfl, norm_natCast_p] at h
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  exact absurd h (inv_lt_one_of_one_lt₀ hp).ne

variable (k : Type) [Field k] [Algebra k ℂ_[p]]

theorem adjoin_primeToPRootsOfUnity_eq :
    Algebra.adjoin k (primeToPRootsOfUnity p) =
      (IntermediateField.adjoin k (primeToPRootsOfUnity p)).toSubalgebra := by
  rw [IntermediateField.adjoin_toSubalgebra_of_isAlgebraic]
  rintro x ⟨m, hm, -, hx⟩
  exact ⟨Polynomial.X ^ m - 1, Polynomial.X_pow_sub_C_ne_zero hm 1, by simp [hx]⟩

theorem inv_mem_unramifiedCompletion {x : ℂ_[p]} (hx : x ∈ unramifiedCompletion p k) :
    x⁻¹ ∈ unramifiedCompletion p k := by
  have h : (unramifiedCompletion p k : Set ℂ_[p]) =
      ((IntermediateField.adjoin k (primeToPRootsOfUnity p)).toSubfield.topologicalClosure :
        Set ℂ_[p]) := by
    rw [unramifiedCompletion, Subalgebra.topologicalClosure_coe,
      adjoin_primeToPRootsOfUnity_eq]
    rfl
  rw [← SetLike.mem_coe, h] at hx ⊢
  exact Subfield.inv_mem _ hx

/-- **`\widehat{k^{ur}}` as a subfield of `ℂ_p`**: the closure of a subfield is a subfield. -/
def unramifiedCompletionField : IntermediateField k ℂ_[p] :=
  { unramifiedCompletion p k with inv_mem' := fun _ hx => inv_mem_unramifiedCompletion p k hx }

/-- The identification of `unramifiedCompletion p k` with `unramifiedCompletionField p k`. -/
def toUnramifiedCompletionField :
    unramifiedCompletion p k →ₐ[k] unramifiedCompletionField p k where
  toFun x := ⟨x.1, x.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

theorem map_unramifiedCompletion_val {A : SAV.AbVar k} (y : A.Point (unramifiedCompletion p k)) :
    A.map (unramifiedCompletion p k).val y =
      A.map (unramifiedCompletionField p k).val (A.map (toUnramifiedCompletionField p k) y) := by
  rw [← SAV.AbVar.map_comp]
  rfl

/-- `O_{\widehat{k^{ur}}} → O_{ℂ_p}`. -/
def intSubringToPadicComplexInt :
    intSubring p (unramifiedCompletionField p k) →+* PadicComplexInt p :=
  ((unramifiedCompletionField p k).val.toRingHom.comp
    (intSubring p (unramifiedCompletionField p k)).subtype).codRestrict
      (PadicComplexInt p).toSubring fun w => w.2

variable {k} in
theorem isUnit_of_norm_eq_one {w : intSubring p (unramifiedCompletionField p k)}
    (h1 : ‖((w : unramifiedCompletionField p k) : ℂ_[p])‖ = 1) : IsUnit w := by
  have hw0 : ((w : unramifiedCompletionField p k) : ℂ_[p]) ≠ 0 := by
    intro h
    rw [h, norm_zero] at h1
    exact zero_ne_one h1
  refine IsUnit.of_mul_eq_one ⟨(w : unramifiedCompletionField p k)⁻¹, ?_⟩ (Subtype.ext ?_)
  · change ((w : unramifiedCompletionField p k) : ℂ_[p])⁻¹ ∈ PadicComplexInt p
    rw [mem_padicComplexInt_iff, norm_inv, h1, inv_one]
  · exact mul_inv_cancel₀ fun h => hw0 (by rw [h]; rfl)

instance : IsLocalHom (intSubringToPadicComplexInt p k) where
  map_nonunit _ hw := isUnit_of_norm_eq_one p (norm_eq_one_of_isUnit p hw)

variable {k} [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] [IsScalarTower ℚ_[p] k ℂ_[p]]
  (hk : ∀ x : k, x ≠ 0 → ∃ m : ℤ, ‖algebraMap k ℂ_[p] x‖ = (p : ℝ) ^ m)
include hk

/-- **The value group of `\widehat{k^{ur}}` is `p^ℤ`** when that of `k` is: an element of the
closure of `k^{ur}` has the norm of a nearby element of `k^{ur}`. -/
theorem exists_norm_eq_zpow {x : ℂ_[p]} (hx : x ∈ unramifiedCompletion p k) (hx0 : x ≠ 0) :
    ∃ m : ℤ, ‖x‖ = (p : ℝ) ^ m := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  rw [unramifiedCompletion, ← SetLike.mem_coe, Subalgebra.topologicalClosure_coe,
    Metric.mem_closure_iff] at hx
  obtain ⟨b, hb, hxb⟩ := hx ‖x‖ hpos
  rw [dist_eq_norm] at hxb
  have h1 := PadicComplex.isNonarchimedean p x (b - x)
  have h2 := PadicComplex.isNonarchimedean p b (x - b)
  rw [add_sub_cancel, norm_sub_rev] at h1
  rw [add_sub_cancel] at h2
  have hnb : ‖b‖ = ‖x‖ := by
    refine le_antisymm (h1.trans (max_le le_rfl hxb.le)) ?_
    rcases max_choice ‖b‖ ‖x - b‖ with h | h <;> rw [h] at h2
    · exact h2
    · exact absurd h2 (not_le.mpr hxb)
  have hb0 : b ≠ 0 := by
    rintro rfl
    rw [norm_zero] at hnb
    exact hpos.ne hnb
  obtain ⟨y, hy⟩ := Standard.exists_norm_eq_of_mem_adjoin_primeToPRootsOfUnity p hb hb0
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [map_zero, norm_zero, hnb] at hy
    exact hpos.ne hy
  obtain ⟨m, hm⟩ := hk y hy0
  exact ⟨m, by rw [← hnb, ← hy, hm]⟩

/-- **The maximal ideal of `O_{\widehat{k^{ur}}}` is `p O`** (draft §2 l.426–427). -/
theorem exists_eq_natCast_mul (w : intSubring p (unramifiedCompletionField p k))
    (hw : w ∈ IsLocalRing.maximalIdeal _) : ∃ w', w = p * w' := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  by_cases hw0 : ((w : unramifiedCompletionField p k) : ℂ_[p]) = 0
  · refine ⟨0, Subtype.ext (Subtype.ext ?_)⟩
    rw [mul_zero]
    exact hw0
  have hle := (mem_padicComplexInt_iff p _).mp w.2
  obtain ⟨m, hm⟩ := exists_norm_eq_zpow p hk (w : unramifiedCompletionField p k).2 hw0
  -- `‖w‖ < 1`, since otherwise `w` is a unit
  have hlt : ‖((w : unramifiedCompletionField p k) : ℂ_[p])‖ < 1 :=
    lt_of_le_of_ne hle fun h1 => hw (isUnit_of_norm_eq_one p h1)
  have hm1 : m + 1 ≤ 0 := by
    by_contra h
    have : (1 : ℝ) ≤ (p : ℝ) ^ m := one_le_zpow₀ hp1.le (by omega)
    linarith
  refine ⟨⟨(w : unramifiedCompletionField p k) / (p : unramifiedCompletionField p k), ?_⟩,
    Subtype.ext (Subtype.ext ?_)⟩
  · change ((w : unramifiedCompletionField p k) : ℂ_[p]) / (p : ℂ_[p]) ∈ PadicComplexInt p
    rw [mem_padicComplexInt_iff, norm_div, hm, norm_natCast_p, div_inv_eq_mul,
      ← zpow_add_one₀ (by positivity)]
    exact zpow_le_one_of_nonpos₀ hp1.le hm1
  · push_cast
    rw [mul_div_cancel₀ _ hp0]

end CpExt


/-! ### Unramified points with zero reduction -/

section Reduction

open CpExt

variable (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [Algebra ℚ_[p] k]
  [FiniteDimensional ℚ_[p] k] [Algebra k ℂ_[p]] [IsScalarTower ℚ_[p] k ℂ_[p]] {A : SAV.AbVar k}
  (𝒜 : A.GoodModel (placeSubring p (algebraMap k ℂ_[p])))

omit [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] [IsScalarTower ℚ_[p] k ℂ_[p]] in
theorem comap_intSubring_unramifiedCompletionField :
    (intSubring p (unramifiedCompletionField p k)).comap
        (algebraMap k (unramifiedCompletionField p k)) =
      placeSubring p (algebraMap k ℂ_[p]) :=
  rfl

omit [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] [IsScalarTower ℚ_[p] k ℂ_[p]] in
theorem comap_padicComplexInt' :
    (PadicComplexInt p).comap (algebraMap k ℂ_[p]) = placeSubring p (algebraMap k ℂ_[p]) :=
  rfl

/-- **Two unramified points with the same reduction agree modulo `p`** (draft §2 l.426–427).
If `|k^×| = p^ℤ` and `y ∈ A(\widehat{k^{ur}})` reduces to `0`, then `y` is `0` modulo `p` over
`O_{ℂ_p}`. -/
theorem reductionMod_natCast_eq_zero_of_reduction_eq_zero
    (hk : ∀ x : k, x ≠ 0 → ∃ m : ℤ, ‖algebraMap k ℂ_[p] x‖ = (p : ℝ) ^ m)
    {y : A.Point (unramifiedCompletion p k)}
    (hy : 𝒜.reduction (comap_padicComplexInt' p) (A.map (unramifiedCompletion p k).val y) = 0) :
    𝒜.reductionMod (comap_padicComplexInt' p) (Ideal.span {(p : PadicComplexInt p)})
      (A.map (unramifiedCompletion p k).val y) = 0 := by
  have hW := comap_intSubring_unramifiedCompletionField p (k := k)
  have hC := comap_padicComplexInt' p (k := k)
  set ι := intSubringToPadicComplexInt p k
  set y' := A.map (toUnramifiedCompletionField p k) y
  set yt := (𝒜.integralPointEquiv hW).symm (𝒜.genericPoint y')
  have hnat := 𝒜.integralPoint_map hW hC (unramifiedCompletionField p k).val ι (fun _ => rfl) y'
  rw [map_unramifiedCompletion_val] at hy ⊢
  change 𝒜.pointMap (IsLocalRing.residue _) rfl
    ((𝒜.integralPointEquiv hC).symm (𝒜.genericPoint _)) = 0 at hy
  change 𝒜.pointMap (Ideal.Quotient.mk _) rfl
    ((𝒜.integralPointEquiv hC).symm (𝒜.genericPoint _)) = 0
  rw [hnat, pointMap_pointMap] at hy ⊢
  -- reduction modulo `p` factors through the residue field of `O_{\widehat{k^{ur}}}`
  obtain ⟨j, hj⟩ : ∃ j : IsLocalRing.ResidueField (intSubring p (unramifiedCompletionField p k))
      →+* PadicComplexInt p ⧸ Ideal.span {(p : PadicComplexInt p)},
      j.comp (IsLocalRing.residue _) = (Ideal.Quotient.mk _).comp ι := by
    refine ⟨Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp ι) fun w hw => ?_, rfl⟩
    obtain ⟨w', rfl⟩ := exists_eq_natCast_mul p hk w hw
    rw [RingHom.comp_apply, map_mul, map_natCast, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
  rw [𝒜.pointMap_congr' hj.symm, ← pointMap_pointMap 𝒜 (IsLocalRing.residue _) j rfl
    (RingHom.ext fun o => RingHom.congr_fun hj (integralMap hW o))]
  suffices hz : 𝒜.pointMap (IsLocalRing.residue _) rfl yt = 0 by rw [hz, map_zero]
  -- and `𝒜(κ) → 𝒜(F̄_p)` is injective
  set κ := IsLocalRing.ResidueField.map ι
  have hκ : κ.comp (residueMap hW) = residueMap hC :=
    RingHom.ext fun o => IsLocalRing.ResidueField.map_residue ι (integralMap hW o)
  apply 𝒜.pointMap_injective κ κ.injective hκ
  rw [pointMap_pointMap, map_zero, 𝒜.pointMap_congr' (IsLocalRing.ResidueField.map_comp_residue ι)]
  exact hy

end Reduction

end SectionConjecture
