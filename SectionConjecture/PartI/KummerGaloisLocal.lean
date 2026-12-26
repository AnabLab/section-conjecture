import SectionConjecture.PartI.KummerGalois

/-!
# Local Kummer pairs are natural for `Π_v`

Ingredients of `IsLocalKummerPair.galois` (`KummerGraphGeom.lean`; draft §5, splitglobal.tex
l.174–183). The Shapiro–Kummer lemmas of `KummerGalois.lean` are stated there for the image
`toDescended γ ∈ Π` of `γ ∈ Gal(Ω/F)`; here they are stated for any `y` that acts on `Δ` as `γ`
does, such as an element of `Π_v` over the decomposition group.

* `conj_mem_geomPreimage_of_act`, `stabValue_smul_of_act`, `HasShapiroKummer.map_of_act`: the
  forms of `conj_mem_geomPreimage`, `stabValue_smul` and `HasShapiroKummer.map` for such `y`.
* `levelCoverFieldConj`: if `γ` fixes `F_n` and normalises the preimage of `U`, it restricts to
  an automorphism of `B = L_U ∩ K̄ · F_n`, and `divisorRestrict_transport`: the norm of divisors
  to `B` commutes with the transport along `γ`, a case of `divisorRestrict_transport_semilinear`
  (transport along compatible automorphisms of `K̄`, `K̄ · F_n` and `B`).
* `degree_divisorRestrict`: the norm of divisors to `B` preserves degrees.
-/

noncomputable section

namespace SectionConjecture

open TauCeti Standard.GeometricTower

open scoped Semidirect

section Kummer

variable {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F] {p : ℕ} [Fact p.Prime]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ρ : G →* ContinuousOut (GeomProP K F p)} (s : AbelianSplitting ρ) (χ : G →* ℤ_[p]ˣ)
  (hD : IsTopologicallyFinitelyGenerated (GeomProP K F p)) (hρ : Continuous ρ) (hχ : Continuous χ)
  (H : Subgroup (Gamma ρ)) [Finite (Gamma ρ ⧸ H)] (hH : IsOpen (H : Set (Gamma ρ)))
  (hHG : ∀ g : tateImage ρ, SemidirectProduct.inr g ∈ H)

omit [CharZero F] [Fact p.Prime] in
/-- **Conjugation in `Gal(Ω/F)` and in `Π`**: if `y ∈ Π` acts on `Δ` as `γ ∈ Gal(Ω/F)`, the image
in `incl Δ` of `γ⁻¹ σ γ` is the conjugate of that of `σ` by `y` (`project_conj`). -/
theorem inclK_project_conj_of_act {γ : Gal(Ω F/F)} {y : OuterPullback ρ}
    (hy : OuterPullback.act ρ y = conjAut K F p (γ : Pi1 K F)) (σ : (res K F).ker) :
    inclK (ρ := ρ) (project K F p (MulAut.conjNormal γ⁻¹ σ)) =
      Subgroup.inverseConjugationHom (geomKernel ρ) y (inclK (project K F p σ)) := by
  rw [Subgroup.inverseConjugationHom_apply]
  apply Subtype.ext
  change OuterPullback.incl ρ (project K F p (MulAut.conjNormal γ⁻¹ σ)) =
    y⁻¹ * OuterPullback.incl ρ (project K F p σ) * y
  rw [project_conj, map_inv (QuotientGroup.mk' (inertiaKernel K F)), QuotientGroup.mk'_apply,
    map_inv, ← hy, ← map_inv, ← OuterPullback.mul_incl_mul_inv, inv_inv]

variable {s H} in
omit [CharZero F] [Fact p.Prime] [Finite (Gamma ρ ⧸ H)] in
/-- If `y ∈ Π` acts on `Δ` as `γ ∈ Gal(Ω/F)` and maps into `H` under `Π → Γ`, conjugation by `γ`
preserves the preimage of `Δ_H` in `Gal(Ω/F)`. -/
theorem conj_mem_geomPreimage_of_act {γ : Gal(Ω F/F)} {y : OuterPullback ρ}
    (hy : OuterPullback.act ρ y = conjAut K F p (γ : Pi1 K F))
    (hyH : AbelianSplitting.toGammaHom ρ s y ∈ H)
    {σ : Gal(Ω F/F)} (hσ : σ ∈ geomPreimage K F p (geomStab s H)) :
    γ⁻¹ * σ * γ ∈ geomPreimage K F p (geomStab s H) := by
  obtain ⟨hσ₀, hσ₁⟩ := (mem_geomPreimage _).mp hσ
  have he : ((MulAut.conjNormal γ⁻¹ (⟨σ, hσ₀⟩ : (res K F).ker) : (res K F).ker) :
      Gal(Ω F/F)) = γ⁻¹ * σ * γ := by
    rw [MulAut.conjNormal_apply, inv_inv]
  rw [← he]
  refine (mem_geomPreimage _).mpr ⟨(MulAut.conjNormal γ⁻¹ (⟨σ, hσ₀⟩ : (res K F).ker)).2, ?_⟩
  change inclK (project K F p (MulAut.conjNormal γ⁻¹ (⟨σ, hσ₀⟩ : (res K F).ker))) ∈
    levelStab s H
  rw [inclK_project_conj_of_act hy ⟨σ, hσ₀⟩]
  exact inverseConjugationHom_mem_levelStab hyH hσ₁

variable {s H} in
/-- **The Shapiro character of a translate, at a conjugate**: if `y ∈ Π` acts on `Δ` as
`γ ∈ Gal(Ω/F)` and maps into `H` under `Π → Γ`, then `Sh(y • v)(σ̄) = χ(y) Sh(v)(γ⁻¹ σ γ)`
(`levelShapiro_smul`, `inclK_project_conj_of_act`). -/
theorem stabValue_smul_of_act {γ : Gal(Ω F/F)} {y : OuterPullback ρ}
    (hy : OuterPullback.act ρ y = conjAut K F p (γ : Pi1 K F))
    (hyH : AbelianSplitting.toGammaHom ρ s y ∈ H) (m : ℕ)
    (v : (levelEdgeCoeffs p s χ H m hρ hχ hH).V) {σ : Gal(Ω F/F)}
    (hσ : σ ∈ geomPreimage K F p (geomStab s H)) :
    stabValue s χ hD hρ hχ H hH hHG m ((y : OuterPullback ρ ⧸ geomKernel ρ) • v) σ hσ =
      PadicInt.toZModPow m ((χ (OuterPullback.proj ρ y) : ℤ_[p]ˣ) : ℤ_[p]) *
        stabValue s χ hD hρ hχ H hH hHG m v (γ⁻¹ * σ * γ)
          (conj_mem_geomPreimage_of_act hy hyH hσ) := by
  have := totallyDisconnectedSpace_geomKernel ρ hD
  unfold stabValue
  rw [levelShapiro_smul p s χ H m hρ hχ hH hHG hyH]
  refine congrArg (fun u ↦ _ * Multiplicative.toAdd (Additive.toMul
    (levelShapiro p s χ H m hρ hχ hH hHG v) u)) (Subtype.ext ?_)
  refine (inclK_project_conj_of_act hy _).symm.trans (congrArg (fun d ↦ inclK (project K F p d))
    (Subtype.ext ?_))
  rw [MulAut.conjNormal_apply, inv_inv]

variable {s H} in
/-- **Kummer pairs are transported along `y ∈ Π` acting as `γ ∈ Gal(Ω/F)`**: if `a` has the
Kummer character `ζ_m^{Sh(v)}` (`HasShapiroKummer`), `y` acts on `Δ` as `γ`, maps into `H` under
`Π → Γ`, and `γ` acts on `ζ_m` through `χ(y)`, then `γ a` has the Kummer character
`ζ_m^{Sh(y • v)}`. As `HasShapiroKummer.map`, with `stabValue_smul_of_act`. -/
theorem HasShapiroKummer.map_of_act {γ : Gal(Ω F/F)} {y : OuterPullback ρ}
    (hy : OuterPullback.act ρ y = conjAut K F p (γ : Pi1 K F))
    (hyH : AbelianSplitting.toGammaHom ρ s y ∈ H)
    (ζ : ℕ → Ω F) {m : ℕ} (hζ : ζ m ^ (p ^ m) = 1)
    (hγζ : γ (ζ m) =
      ζ m ^ (PadicInt.toZModPow m ((χ (OuterPullback.proj ρ y) : ℤ_[p]ˣ) : ℤ_[p])).val)
    {v : (levelEdgeCoeffs p s χ H m hρ hχ hH).V} {a : Ω F}
    (ha : HasShapiroKummer s χ hD hρ hχ H hH hHG ζ m v a) :
    HasShapiroKummer s χ hD hρ hχ H hH hHG ζ m
      ((y : OuterPullback ρ ⧸ geomKernel ρ) • v) (γ a) := by
  intro α hα σ hσ
  have hinv (z : Ω F) : γ (γ⁻¹ z) = z := by
    rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
  have hβ : (γ⁻¹ α) ^ (p ^ m) = a := by
    rw [← map_pow, hα, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
  have h1 := ha (γ⁻¹ α) hβ (γ⁻¹ * σ * γ) (conj_mem_geomPreimage_of_act hy hyH hσ)
  have h2 : σ α = γ ((γ⁻¹ * σ * γ) (γ⁻¹ α)) := by
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hinv, hinv]
  rw [h2, h1, map_mul, map_pow, hγζ, hinv, stabValue_smul_of_act (hy := hy) (hyH := hyH),
    ← pow_mul, ZMod.val_mul, ← pow_eq_pow_mod _ hζ]

end Kummer

section Place

variable {k B C : Type*} [Field k] [Field B] [Field C] [Algebra k B] [Algebra k C] [Algebra B C]
  [IsScalarTower k B C] [Algebra.IsIntegral B C]

/-- **Restriction of places commutes with transport**: for semilinear automorphisms `τ_B` of `B`
and `τ_C` of `C ⊇ B` over the same `σ` with `τ_C|_B = τ_B`, the place below `τ_C P` is `τ_B` of
the place below `P` (`TauCeti.Place.restrict_eq_iff_exists_ord_eq`). -/
theorem place_restrict_equivOfRingEquiv (σ : k ≃+* k) (τB : B ≃+* B) (τC : C ≃+* C)
    (hB : ∀ c, τB (algebraMap k B c) = algebraMap k B (σ c))
    (hC : ∀ c, τC (algebraMap k C c) = algebraMap k C (σ c))
    (hBC : ∀ b, τC (algebraMap B C b) = algebraMap B C (τB b)) (P : TauCeti.Place k C) :
    (TauCeti.Place.equivOfRingEquiv σ τC hC P).restrict k B =
      TauCeti.Place.equivOfRingEquiv σ τB hB (P.restrict k B) := by
  refine (TauCeti.Place.restrict_eq_iff_exists_ord_eq k B _ _).2
    ⟨TauCeti.Place.ramificationIdx B P, TauCeti.Place.ramificationIdx_pos B P, fun b ↦ ?_⟩
  have hb : τC.symm (algebraMap B C b) = algebraMap B C (τB.symm b) := by
    apply τC.injective
    rw [RingEquiv.apply_symm_apply, hBC, RingEquiv.apply_symm_apply]
  rw [TauCeti.Place.ord_equivOfRingEquiv, TauCeti.Place.ord_equivOfRingEquiv, hb,
    TauCeti.Place.ord_algebraMap_restrict k B P]

end Place

section Field

variable {K F : Type} [Field K] [Field F] [Algebra K F] {f : GK K F → Pi1 K F} {p n : ℕ}
  (U : Subgroup (GeomProP K F p))

/-- An element of `Gal(Ω/F)` normalising the preimage of `U` preserves its fixed field `L_U`. -/
theorem apply_mem_levelField {γ : Gal(Ω F/F)}
    (hγ : ∀ σ ∈ geomPreimage K F p U, γ⁻¹ * σ * γ ∈ geomPreimage K F p U) {z : Ω F}
    (hz : z ∈ levelField U) : γ z ∈ levelField U := by
  rw [levelField, IntermediateField.mem_fixedField_iff] at hz ⊢
  intro σ hσ
  have h := hz _ (hγ σ hσ)
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply] at h
  calc σ (γ z) = γ (γ⁻¹ (σ (γ z))) := by
        rw [← AlgEquiv.mul_apply γ γ⁻¹, mul_inv_cancel, AlgEquiv.one_apply]
    _ = γ z := by rw [h]

variable {U} in
/-- **The norm of divisors to `B` commutes with semilinear transport**: for ring automorphisms `σ`
of `K̄`, `τ` of `K̄ · F_n` and `τ_B` of `B = L_U ∩ K̄ · F_n` that are compatible with the inclusions
`K̄ ⊆ B ⊆ K̄ · F_n`, `N(τ D) = τ_B N(D)` (`place_restrict_equivOfRingEquiv`). -/
theorem divisorRestrict_transport_semilinear (σ : Kbar K F ≃+* Kbar K F)
    (τ : coverGeomField f p n ≃+* coverGeomField f p n)
    (τB : levelCoverField f p n U ≃+* levelCoverField f p n U)
    (hτ : ∀ c, τ (algebraMap (Kbar K F) (coverGeomField f p n) c) =
      algebraMap (Kbar K F) (coverGeomField f p n) (σ c))
    (hτB : ∀ c, τB (algebraMap (Kbar K F) (levelCoverField f p n U) c) =
      algebraMap (Kbar K F) (levelCoverField f p n U) (σ c))
    (hcomp : ∀ z, τ (algebraMap (levelCoverField f p n U) (coverGeomField f p n) z) =
      algebraMap (levelCoverField f p n U) (coverGeomField f p n) (τB z))
    (D : TauCeti.Divisor (Kbar K F) (coverGeomField f p n)) :
    divisorRestrict f p n U (AbelKummer.transport σ τ hτ D) =
      AbelKummer.transport σ τB hτB (divisorRestrict f p n U D) := by
  induction D using Finsupp.induction_linear with
  | zero => simp only [map_zero, divisorRestrict, Finsupp.mapDomain_zero]
  | add D E hD hE =>
    rw [map_add]
    simp only [divisorRestrict, Finsupp.mapDomain_add] at hD hE ⊢
    rw [hD, hE, map_add]
  | single P m =>
    rw [AbelKummer.transport_single, divisorRestrict, Finsupp.mapDomain_single, divisorRestrict,
      Finsupp.mapDomain_single, AbelKummer.transport_single,
      place_restrict_equivOfRingEquiv σ τB τ hτB hτ hcomp P]

variable [CharZero K]

/-- An element of `Gal(Ω/F)` that fixes `F_n` and normalises the preimage of `U` preserves
`L_U ∩ K̄ · F_n`: on `K̄ · F_n` it acts as `extendConstants`
(`coe_extendConstants_coverGeomField`). -/
theorem apply_mem_levelCoverField (hE : IsCurveFunctionField K (coverField f p n))
    {γ : Gal(Ω F/F)} (hγ : ∀ σ ∈ geomPreimage K F p U, γ⁻¹ * σ * γ ∈ geomPreimage K F p U)
    (hfix : ∀ x ∈ coverField f p n, γ x = x) {z : Ω F} (hz : z ∈ levelCoverField f p n U) :
    γ z ∈ levelCoverField f p n U := by
  have := isFractionRing_coverGeomField hE
  refine ⟨apply_mem_levelField U hγ hz.1, ?_⟩
  rw [← coe_extendConstants_coverGeomField γ hfix ⟨z, hz.2⟩]
  exact SetLike.coe_mem _

/-- **`γ` on `B = L_U ∩ K̄ · F_n`**: an element `γ ∈ Gal(Ω/F)` that fixes `F_n` and normalises the
preimage of `U` (with its inverse) restricts to an automorphism of `B`
(`apply_mem_levelCoverField`). -/
def levelCoverFieldConj (hE : IsCurveFunctionField K (coverField f p n)) (γ : Gal(Ω F/F))
    (hγ : ∀ σ ∈ geomPreimage K F p U, γ⁻¹ * σ * γ ∈ geomPreimage K F p U)
    (hγ' : ∀ σ ∈ geomPreimage K F p U, γ * σ * γ⁻¹ ∈ geomPreimage K F p U)
    (hfix : ∀ x ∈ coverField f p n, γ x = x) :
    levelCoverField f p n U ≃+* levelCoverField f p n U where
  toFun z := ⟨γ z, apply_mem_levelCoverField U hE hγ hfix z.2⟩
  invFun z := ⟨γ⁻¹ z, apply_mem_levelCoverField U hE (fun σ hσ ↦ by simpa using hγ' σ hσ)
    (fun x hx ↦ by
      conv_lhs => rw [← hfix x hx]
      rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]) z.2⟩
  left_inv z := Subtype.ext (by
    change γ⁻¹ (γ z) = z
    rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply])
  right_inv z := Subtype.ext (by
    change γ (γ⁻¹ z) = z
    rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply])
  map_mul' z w := Subtype.ext (map_mul γ (z : Ω F) w)
  map_add' z w := Subtype.ext (map_add γ (z : Ω F) w)

variable {U} in
@[simp]
theorem coe_levelCoverFieldConj (hE : IsCurveFunctionField K (coverField f p n))
    (γ : Gal(Ω F/F)) (hγ : ∀ σ ∈ geomPreimage K F p U, γ⁻¹ * σ * γ ∈ geomPreimage K F p U)
    (hγ' : ∀ σ ∈ geomPreimage K F p U, γ * σ * γ⁻¹ ∈ geomPreimage K F p U)
    (hfix : ∀ x ∈ coverField f p n, γ x = x) (z : levelCoverField f p n U) :
    ((levelCoverFieldConj U hE γ hγ hγ' hfix z : levelCoverField f p n U) : Ω F) = γ z :=
  rfl

variable {U} in
/-- `levelCoverFieldConj` acts on the constants `K̄` as the restriction `res γ`. -/
theorem levelCoverFieldConj_algebraMap (hE : IsCurveFunctionField K (coverField f p n))
    (γ : Gal(Ω F/F)) (hγ : ∀ σ ∈ geomPreimage K F p U, γ⁻¹ * σ * γ ∈ geomPreimage K F p U)
    (hγ' : ∀ σ ∈ geomPreimage K F p U, γ * σ * γ⁻¹ ∈ geomPreimage K F p U)
    (hfix : ∀ x ∈ coverField f p n, γ x = x) (c : Kbar K F) :
    levelCoverFieldConj U hE γ hγ hγ' hfix (algebraMap (Kbar K F) (levelCoverField f p n U) c) =
      algebraMap (Kbar K F) (levelCoverField f p n U) ((res K F γ).toRingEquiv c) :=
  Subtype.ext (res_apply_coe K F γ c).symm

open ConstantExtension in
variable {U} in
/-- `levelCoverFieldConj` is the restriction of `extendConstants (res γ)` on `K̄ · F_n`. -/
theorem extendConstants_algebraMap_levelCoverField
    (hE : IsCurveFunctionField K (coverField f p n)) (γ : Gal(Ω F/F))
    (hγ : ∀ σ ∈ geomPreimage K F p U, γ⁻¹ * σ * γ ∈ geomPreimage K F p U)
    (hγ' : ∀ σ ∈ geomPreimage K F p U, γ * σ * γ⁻¹ ∈ geomPreimage K F p U)
    (hfix : ∀ x ∈ coverField f p n, γ x = x) (z : levelCoverField f p n U) :
    haveI := isFractionRing_coverGeomField hE
    extendConstants (E := coverField f p n) (L := coverGeomField f p n) (res K F γ)
        (algebraMap (levelCoverField f p n U) (coverGeomField f p n) z) =
      algebraMap (levelCoverField f p n U) (coverGeomField f p n)
        (levelCoverFieldConj U hE γ hγ hγ' hfix z) := by
  have := isFractionRing_coverGeomField hE
  exact Subtype.ext (coe_extendConstants_coverGeomField γ hfix _)

open ConstantExtension in
variable {U} in
/-- **The norm of divisors to `B` commutes with `γ`**: `N(γ D) = γ N(D)`
(`divisorRestrict_transport_semilinear`). -/
theorem divisorRestrict_transport (hE : IsCurveFunctionField K (coverField f p n))
    (γ : Gal(Ω F/F)) (hγ : ∀ σ ∈ geomPreimage K F p U, γ⁻¹ * σ * γ ∈ geomPreimage K F p U)
    (hγ' : ∀ σ ∈ geomPreimage K F p U, γ * σ * γ⁻¹ ∈ geomPreimage K F p U)
    (hfix : ∀ x ∈ coverField f p n, γ x = x)
    (D : TauCeti.Divisor (Kbar K F) (coverGeomField f p n)) :
    haveI := isFractionRing_coverGeomField hE
    divisorRestrict f p n U (AbelKummer.transport (res K F γ).toRingEquiv
        (extendConstants (E := coverField f p n) (L := coverGeomField f p n) (res K F γ))
        (extendConstants_algebraMap_const _) D) =
      AbelKummer.transport (res K F γ).toRingEquiv (levelCoverFieldConj U hE γ hγ hγ' hfix)
        (levelCoverFieldConj_algebraMap hE γ hγ hγ' hfix) (divisorRestrict f p n U D) := by
  have := isFractionRing_coverGeomField hE
  exact divisorRestrict_transport_semilinear _ _ _ _ _
    (extendConstants_algebraMap_levelCoverField hE γ hγ hγ' hfix) D

/-- **The norm of divisors to `B = L_U ∩ K̄ · F_n` preserves degrees**: over the algebraically
closed `K̄` every place has degree one. -/
theorem degree_divisorRestrict (hE : IsCurveFunctionField K (coverField f p n))
    (D : TauCeti.Divisor (Kbar K F) (coverGeomField f p n)) :
    TauCeti.Divisor.degree (divisorRestrict f p n U D) = TauCeti.Divisor.degree D := by
  have : IsAlgClosed (Kbar K F) := IsAlgClosure.isAlgClosed K
  have hC := isFunctionField_coverGeomField hE
  have hB := isFunctionField_levelCoverField U hE
  induction D using Finsupp.induction_linear with
  | zero => simp [divisorRestrict]
  | add D E hD hE' =>
    rw [show divisorRestrict f p n U (D + E) =
        divisorRestrict f p n U D + divisorRestrict f p n U E from Finsupp.mapDomain_add,
      TauCeti.Divisor.degree_add, TauCeti.Divisor.degree_add, hD, hE']
  | single P c =>
    rw [divisorRestrict, Finsupp.mapDomain_single, TauCeti.Divisor.degree_single,
      TauCeti.Divisor.degree_single,
      TauCeti.Place.degree_eq_one_of_isAlgClosed_of_isFunctionField _ hB,
      P.degree_eq_one_of_isAlgClosed_of_isFunctionField hC]

end Field

end SectionConjecture
