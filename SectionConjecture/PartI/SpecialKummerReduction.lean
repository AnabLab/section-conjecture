import SectionConjecture.PartI.BaseChangeGenericPoint
import SectionConjecture.PartI.CentreAbel
import SectionConjecture.PartI.DiskSections
import SectionConjecture.PartI.DivisorReduction
import SectionConjecture.PartI.LocalGoodModels
import SectionConjecture.PartI.SplitNear.AlgebraPoints

/-!
# The special divisor class of a Kummer function

Step (F) of `SplitPieces.exists_specialKummerDivisor_of_isUnit` (`SplitKummer.lean`;
`metrodisks.tex` l.28–47 and l.62–73): for a unit `a` at the special fibre valuation with
`div a = p D`, the residue `ā` has divisor `p D̄`, and `D̄` is not principal if the Abel–Jacobi sum
of `D` does not reduce to `0`.

* `SplitPieces.reduction_centreAbel_left`: the reduction of the Abel–Jacobi value at the centre
  of a place, through a section of the model over `𝒪_{ℂ_p}` extending the centre;
* `SplitPieces.reduction_centreAbel_eq_of_inDisk`: it depends only on the residue disk;
* `SplitPieces.exists_specialDivisor_of_reduction_ne_zero`, from these and the residue disks of
  `DiskSections.lean`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing TauCeti.AlgebraicGeometry

namespace SectionConjecture.SplitPieces

open LocalCover SplitLocal SmoothProjCurve

section Centre

variable (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [Algebra k ℂ_[p]]

/-- **The reduction of the Abel–Jacobi value at the centre of a place**, through a section
`s : Spec 𝒪_{ℂ_p} → 𝒳` of the model extending the centre: the reduction of `ι_z(c_Q)` is the
closed point of `s`, followed by the projection to the model over `𝒪_K` and the Abel map of the
models. -/
theorem reduction_centreAbel_left (K : IntermediateField k ℂ_[p])
    {X : SmoothProjCurve K} {𝒥 : X.AbelJacobiSystem} {z : X.Point K}
    (𝒢 : GoodModels 𝒥 z (placeSubring p (algebraMap K ℂ_[p])))
    {FX : Type} [Field FX] [Algebra ℂ_[p] FX] (hFX : TauCeti.IsFunctionField ℂ_[p] FX)
    (ηX : SAV.spec ℂ_[p] FX ⟶ X.baseChange ℂ_[p]) (Q : TauCeti.Place ℂ_[p] FX)
    (s : Spec (.of (PadicComplexInt p)) ⟶ pullback 𝒢.curve.sch.hom
      (Spec.map (CommRingCat.ofHom (GoodModel.comapRingHom (algebraMap K ℂ_[p])
        (comap_padicComplexInt p)))))
    (hs : s ≫ pullback.snd _ _ = 𝟙 _)
    (hsQ : Spec.map (CommRingCat.ofHom (algebraMap (PadicComplexInt p) ℂ_[p])) ≫ s =
      (placeCentre hFX ηX Q).left ≫
        (𝒢.curve.toPadicComplexInt (X.baseChangeCurve ℂ_[p]) (Iso.refl _)).generic.inv.left ≫
          pullback.fst _ _) :
    (Additive.toMul (𝒢.jac.reduction (comap_padicComplexInt p)
        (centreAbel 𝒥 z hFX ηX Q))).left =
      Spec.map (CommRingCat.ofHom (residue (PadicComplexInt p))) ≫ s ≫
        pullback.fst 𝒢.curve.sch.hom
          (Spec.map (CommRingCat.ofHom (GoodModel.comapRingHom (algebraMap K ℂ_[p])
            (comap_padicComplexInt p)))) ≫
        𝒢.abel.left := by
  let a : Spec (.of (PadicComplexInt p)) ⟶ 𝒢.curve.sch.left :=
    s ≫ pullback.fst 𝒢.curve.sch.hom
      (Spec.map (CommRingCat.ofHom (GoodModel.comapRingHom (algebraMap K ℂ_[p])
        (comap_padicComplexInt p))))
  have ha : a ≫ 𝒢.curve.sch.hom =
      Spec.map (CommRingCat.ofHom (integralMap (comap_padicComplexInt p))) := by
    refine (Category.assoc s _ _).trans ?_
    rw [pullback.condition, reassoc_of% hs]
    rfl
  have hay : Spec.map (CommRingCat.ofHom (algebraMap (PadicComplexInt p) ℂ_[p])) ≫ a =
      𝒢.curve.toModel ((toBase (placeCentre hFX ηX Q) ≫ (curveSelfIso (X := X)).inv) ≫
        (curveSelfIso (X := X)).hom) := by
    rw [Category.assoc (toBase _), Iso.inv_hom_id, Category.comp_id]
    have h := GoodModel.genericPoint_toPadicComplexInt_fst 𝒢.curve (X.baseChangeCurve ℂ_[p])
      (Iso.refl _) (placeCentre hFX ηX Q)
    simp only [Iso.refl_inv, Over.id_left, Category.id_comp] at h
    refine (Category.assoc _ s _).symm.trans ?_
    rw [hsQ]
    exact h
  have hP : (𝒢.jac.integralPointEquiv (comap_padicComplexInt p)).symm
      (𝒢.jac.genericPoint (centreAbel 𝒥 z hFX ηX Q)) =
      Additive.ofMul (Over.homMk a ha ≫ 𝒢.abel) := by
    apply (𝒢.jac.integralPointEquiv (comap_padicComplexInt p)).injective
    rw [AddEquiv.apply_symm_apply, ← SAV.AbVar.GoodModel.algebraPoint_eq_genericPoint,
      centreAbel, algebraPoint_abelValue]
    apply Additive.toMul.injective
    apply Over.OverMorphism.ext
    change 𝒢.curve.toModel (_ ≫ (curveSelfIso (X := X)).hom) ≫ 𝒢.abel.left =
      Spec.map (CommRingCat.ofHom (algebraMap (PadicComplexInt p) ℂ_[p])) ≫ a ≫ 𝒢.abel.left
    rw [← hay, Category.assoc]
  show (specOverMap (residue (PadicComplexInt p)) rfl ≫ Additive.toMul
    ((𝒢.jac.integralPointEquiv (comap_padicComplexInt p)).symm
      (𝒢.jac.genericPoint (centreAbel 𝒥 z hFX ηX Q)))).left = _
  rw [hP]
  simp only [Over.comp_left, a]
  rfl

/-- **The reduction of `ι_z(c_Q)` depends only on the residue disk of `Q`**: for places `Q`, `Q'`
in the disk of a closed point `x` of the special fibre, the sections `Spec 𝒪_{ℂ_p} → 𝒳` through
their centres (`exists_section_of_inDisk`) meet the special fibre in the same `κ`-point `x`
(`eq_of_apply_eq_of_isClosed`), and the reductions of the Abel–Jacobi values are the images of
that point under the Abel map of the models (`reduction_centreAbel_left`). -/
theorem reduction_centreAbel_eq_of_inDisk (K : IntermediateField k ℂ_[p])
    {X : SmoothProjCurve K} {𝒥 : X.AbelJacobiSystem} {z : X.Point K}
    (𝒢 : GoodModels 𝒥 z (placeSubring p (algebraMap K ℂ_[p])))
    {FX : Type} [Field FX] [Algebra ℂ_[p] FX] (hFX : TauCeti.IsFunctionField ℂ_[p] FX)
    (ηX : SAV.spec ℂ_[p] FX ⟶ X.baseChange ℂ_[p]) (hηX : Flat ηX.left ∧ Mono ηX.left)
    (OX : OverInt p FX)
    (φ : Spec (.of OX.1) ⟶
      (𝒢.curve.toPadicComplexInt (X.baseChangeCurve ℂ_[p]) (Iso.refl _)).sch.left)
    (hφ : (𝒢.curve.toPadicComplexInt (X.baseChangeCurve ℂ_[p]) (Iso.refl _)).IsSpecialFibreMap
      ηX OX φ)
    {x : (𝒢.curve.toPadicComplexInt (X.baseChangeCurve ℂ_[p]) (Iso.refl _)).sch.left}
    (hx : φ (closedPoint OX.1) ⤳ x) (hxc : IsClosed ({x} : Set _))
    {Q Q' : TauCeti.Place ℂ_[p] FX} (hQ : DivisorReduction.InDisk φ x Q)
    (hQ' : DivisorReduction.InDisk φ x Q') :
    𝒢.jac.reduction (comap_padicComplexInt p) (centreAbel 𝒥 z hFX ηX Q) =
      𝒢.jac.reduction (comap_padicComplexInt p) (centreAbel 𝒥 z hFX ηX Q') := by
  obtain ⟨s, hs, hsx, hsQ⟩ :=
    DivisorReduction.exists_section_of_inDisk OX (X.baseChangeCurve ℂ_[p])
      (𝒢.curve.toPadicComplexInt (X.baseChangeCurve ℂ_[p]) (Iso.refl _)) ηX hηX φ hφ hFX hx hQ
  obtain ⟨s', hs', hsx', hsQ'⟩ :=
    DivisorReduction.exists_section_of_inDisk OX (X.baseChangeCurve ℂ_[p])
      (𝒢.curve.toPadicComplexInt (X.baseChangeCurve ℂ_[p]) (Iso.refl _)) ηX hηX φ hφ hFX hx hQ'
  have hc (t : Spec (.of (PadicComplexInt p)) ⟶
      (𝒢.curve.toPadicComplexInt (X.baseChangeCurve ℂ_[p]) (Iso.refl _)).sch.left)
      (ht : t (closedPoint (PadicComplexInt p)) = x) :
      (Spec.map (CommRingCat.ofHom (residue (PadicComplexInt p))) ≫ t) (closedPoint (κ p)) =
        x := by
    have : IsLocalHom (CommRingCat.ofHom (residue (PadicComplexInt p))).hom :=
      inferInstanceAs (IsLocalHom (residue (PadicComplexInt p)))
    show t (Spec.map (CommRingCat.ofHom (residue (PadicComplexInt p))) (closedPoint (κ p))) = x
    rw [Spec_closedPoint, ht]
  have hr : Spec.map (CommRingCat.ofHom (residue (PadicComplexInt p))) ≫ s =
      Spec.map (CommRingCat.ofHom (residue (PadicComplexInt p))) ≫ s' := by
    refine DivisorReduction.eq_of_apply_eq_of_isClosed _ ?_ ?_
      ((hc s hsx).trans (hc s' hsx').symm) ((hc s hsx).symm ▸ hxc)
    · rw [Category.assoc, hs, Category.comp_id]
    · rw [Category.assoc, hs', Category.comp_id]
  apply SAV.AbVar.GoodModel.pointOf_ext
  rw [reduction_centreAbel_left p K 𝒢 hFX ηX Q s hs hsQ,
    reduction_centreAbel_left p K 𝒢 hFX ηX Q' s' hs' hsQ']
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ pullback.fst _ _ ≫ 𝒢.abel.left) hr).trans (Category.assoc _ _ _))

end Centre

variable (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [CharZero k] [Algebra ℚ_[p] k]
  [FiniteDimensional ℚ_[p] k] [Algebra k ℂ_[p]] [IsScalarTower ℚ_[p] k ℂ_[p]]

/-- **The special divisor class is the reduction of the Abel–Jacobi class**
(`metrodisks.tex` l.28–47 and l.62–73). Let `O_X` be the valuation of the special fibre of the
good model of `X` over `𝒪_{ℂ_p}`, with residue field `F_0`, `α` the Abel–Jacobi values at the
centres of the places of `F_X` (`centreAbel`, Abel data by `hα`), and `a ∈ F_X` with `|a|_X = 1`
and `div a = p D`. If `Σ_α D` does not reduce to `0` on the good model of `J`, then the residue `ā`
has divisor `p D₀` for a divisor `D₀` of `F_0` that is not principal.

Proof. Every place `Q` of `F_X` lies in the residue disk of exactly one closed point `x_Q` of the
special fibre, which is the centre of a place of `F_0`, and the reduction of `α(Q)` depends only on
`x_Q`: it is the image of the `κ`-point `x_Q` under the Abel map of the models. The divisor of `ā`
is the reduction of `div a` (`ord_residue_eq_sum`), so it is `p D₀`. If `D₀ = div v̄`, then
`ā = c v̄^p`; lifting `c` and `v̄`, `a / (c v^p)` has residue `1` and divisor `p E` with
`E = D - div v`, so the coefficients of `E` add up to `0` on every residue disk
(`ord_residue_eq_sum` again). Hence `Σ_α D = Σ_α E` reduces to `0`. -/
theorem exists_specialDivisor_of_reduction_ne_zero (K : IntermediateField k ℂ_[p])
    {X : SmoothProjCurve K} {𝒥 : X.AbelJacobiSystem} {z : X.Point K}
    (𝒢 : GoodModels 𝒥 z (placeSubring p (algebraMap K ℂ_[p])))
    {FX : Type} [Field FX] [Algebra ℂ_[p] FX] (hFX : TauCeti.IsFunctionField ℂ_[p] FX)
    (ηX : SAV.spec ℂ_[p] FX ⟶ X.baseChange ℂ_[p]) (hηX : Flat ηX.left ∧ Mono ηX.left)
    (OX : OverInt p FX)
    (hOX : GoodModel.IsSpecialFibreValuation
      (𝒢.curve.toPadicComplexInt (X.baseChangeCurve ℂ_[p]) (Iso.refl _)) ηX OX)
    (hF₀ : TauCeti.IsFunctionField (κ p) (ResidueField OX.1))
    (ab : Standard.AbelIso hFX ((ofTC 𝒥.J).Point ℂ_[p]))
    (hα : ∀ Q, ab.α Q = centreAbel 𝒥 z hFX ηX Q)
    {a : FX} (ha : OX.1.valuation a = 1) {D : TauCeti.Divisor ℂ_[p] FX}
    (hdiv : TauCeti.Divisor.principal hFX
      (Units.mk0 a fun h ↦ by simp [h] at ha) = (p : ℤ) • D)
    (hred : 𝒢.jac.reduction (comap_padicComplexInt p) (AbelKummer.abelSum ab.α D) ≠ 0) :
    ∃ (a₀ : (ResidueField OX.1)ˣ) (D₀ : TauCeti.Divisor (κ p) (ResidueField OX.1)),
      residue OX.1 ⟨a, (OX.1.valuation_le_one_iff _).mp ha.le⟩ = a₀ ∧
      TauCeti.Divisor.principal hF₀ a₀ = (p : ℤ) • D₀ ∧
      ¬ ∃ v, TauCeti.Divisor.principal hF₀ v = D₀ := by
  classical
  obtain ⟨φ, hφ⟩ := hOX
  obtain ⟨u, hu⟩ := DivisorReduction.exists_unit_of_valuation_eq_one OX ha
  have hua : DivisorReduction.unitToField OX u = Units.mk0 a fun h ↦ by simp [h] at ha :=
    Units.ext hu
  rw [← hua] at hdiv
  obtain ⟨D₀, hD₀⟩ :=
    DivisorReduction.exists_principal_residue_eq_smul OX (X.baseChangeCurve ℂ_[p])
      (𝒢.curve.toPadicComplexInt (X.baseChangeCurve ℂ_[p]) (Iso.refl _)) ηX hηX φ hφ hFX hF₀ hdiv
  refine ⟨Units.map (residue OX.1 : OX.1 →* ResidueField OX.1) u, D₀, ?_, hD₀, ?_⟩
  · show _ = residue OX.1 (u : OX.1)
    congr 1
    exact Subtype.ext hu.symm
  rintro ⟨v, hv⟩
  apply hred
  set a₀ := Units.map (residue OX.1 : OX.1 →* ResidueField OX.1) u with ha₀
  -- `ā = c₀ v̄^p` for a constant `c₀`
  have hpr : TauCeti.Divisor.principal hF₀ (a₀ / v ^ (p : ℤ)) = 0 := by
    rw [TauCeti.Divisor.principal_div, TauCeti.Divisor.principal_zpow, hv, hD₀, sub_self]
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : κ p, algebraMap (κ p) (ResidueField OX.1) c₀ =
      ((a₀ / v ^ (p : ℤ) : (ResidueField OX.1)ˣ) : ResidueField OX.1) := by
    have h := (TauCeti.Divisor.principal_eq_zero_iff_mem_algebraicClosure hF₀ _).mp hpr
    rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic
      (algebraicClosure (κ p) (ResidueField OX.1))] at h
    exact IntermediateField.mem_bot.mp h
  -- lifts `w` of `v̄` and `c` of `c₀`
  obtain ⟨w, hw⟩ := residue_surjective (v : ResidueField OX.1)
  have hwu : IsUnit w := (residue_ne_zero_iff_isUnit w).mp (by rw [hw]; exact v.ne_zero)
  obtain ⟨c, hc⟩ := residue_surjective c₀
  have hcY : algebraMap ℂ_[p] FX c ∈ OX.1 := by
    have : (c : ℂ_[p]) ∈ OX.1.comap (algebraMap ℂ_[p] FX) := by rw [OX.2]; exact c.2
    exact this
  have hcu : IsUnit (⟨algebraMap ℂ_[p] FX c, hcY⟩ : OX.1) := by
    refine (residue_ne_zero_iff_isUnit _).mp ?_
    rw [residue_algebraMap_eq OX c hcY, hc, hc₀]
    exact Units.ne_zero _
  -- `u' = u / (c w^p)` has residue `1` and divisor `p E`, `E = D - div w`
  set W := hwu.unit
  set C := hcu.unit
  set u' : OX.1ˣ := u * (C * W ^ p)⁻¹ with hu'_def
  have hCW : residue OX.1 ((C * W ^ p : OX.1ˣ) : OX.1) = residue OX.1 (u : OX.1) := by
    rw [Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow, IsUnit.unit_spec,
      IsUnit.unit_spec, residue_algebraMap_eq OX c hcY, hc, hc₀, hw, Units.val_div_eq_div_val,
      Units.val_zpow_eq_zpow_val, zpow_natCast, div_mul_cancel₀ _ (pow_ne_zero _ v.ne_zero)]
    rfl
  have hu' : residue OX.1 (u' : OX.1) = 1 := by
    have h1 : residue OX.1 (u' : OX.1) * residue OX.1 (u : OX.1) =
        1 * residue OX.1 (u : OX.1) := by
      rw [← hCW, ← map_mul, ← Units.val_mul, one_mul, hCW, hu'_def, inv_mul_cancel_right]
    exact mul_right_cancel₀ (show residue OX.1 (u : OX.1) ≠ 0 from
      (Units.map (residue OX.1 : OX.1 →* ResidueField OX.1) u).ne_zero) h1
  set E := D - TauCeti.Divisor.principal hFX (DivisorReduction.unitToField OX W)
  have hC : TauCeti.Divisor.principal hFX (DivisorReduction.unitToField OX C) = 0 :=
    TauCeti.Divisor.principal_eq_zero_of_isAlgebraic hFX
      (show IsAlgebraic ℂ_[p] (algebraMap ℂ_[p] FX c) from isAlgebraic_algebraMap _)
  have hE : TauCeti.Divisor.principal hFX (DivisorReduction.unitToField OX u') =
      (p : ℤ) • E := by
    rw [hu'_def, map_mul, map_inv, map_mul, map_pow, TauCeti.Divisor.principal_mul,
      TauCeti.Divisor.principal_inv, TauCeti.Divisor.principal_mul, hC, hdiv, ← zpow_natCast,
      TauCeti.Divisor.principal_zpow, smul_sub, zero_add, sub_eq_add_neg]
  -- `Σ_α D = Σ_α E`, which reduces to `0`
  have hsum : AbelKummer.abelSum ab.α D = AbelKummer.abelSum ab.α E := by
    simp only [E, map_sub, ab.abelSum_principal, sub_zero]
  rw [hsum, map_abelSum]
  refine DivisorReduction.abelSum_eq_zero_of_forall_disk OX (X.baseChangeCurve ℂ_[p])
      (𝒢.curve.toPadicComplexInt (X.baseChangeCurve ℂ_[p]) (Iso.refl _)) ηX hηX φ hφ hFX _ ?_ E ?_
  · intro x hx hxc Q Q' hQ hQ'
    simp only [hα]
    exact reduction_centreAbel_eq_of_inDisk p K 𝒢 hFX ηX hηX OX φ hφ hx hxc hQ hQ'
  · intro x hx hxc Q₀ hQ₀
    exact DivisorReduction.sum_disk_eq_zero OX (X.baseChangeCurve ℂ_[p])
      (𝒢.curve.toPadicComplexInt (X.baseChangeCurve ℂ_[p]) (Iso.refl _)) ηX hηX φ hφ hFX hF₀ hx hxc
      hQ₀ hu' hE

end SectionConjecture.SplitPieces
