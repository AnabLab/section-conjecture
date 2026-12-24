import SectionConjecture.Standard.GeometricBase
import SectionConjecture.Standard.GeometricValues
import SectionConjecture.Standard.GeometricAction
import SectionConjecture.Standard.GeometricKummer
import OAI.NumberTheory.Transcendence.Deep.RZ.Basic

/-!
# Transport of geometric places and their tower valuations

For the divisor calculation of draft §5 (`splitglobal.tex`, equation
`eq:metrogeo`), a place of the geometric base determines a geometric orbit
of normalized orders on the tower. Arithmetic automorphisms permute these
orbits.
-/

namespace SectionConjecture.Standard.GeometricTower

open IntermediateField _root_.ValuationSubring GeometricKummer
open scoped SectionConjecture.Standard.GeometricTower
  SectionConjecture.Standard.GeometricKummer Pointwise

variable (K F : Type) [Field K] [Field F] [Algebra K F]

/-- A horizontal prolongation of a place of the geometric function field. -/
structure Above (Q : Place (Kbar K F) (base K F)) where
  /-- The valuation ring in the chosen algebraic closure. -/
  V : ValuationSubring (Ω F)
  /-- Its place on the original function field. -/
  P : Place K F
  /-- The valuation on the algebraic closure restricts to the given place. -/
  hV : LiesOver K F V P
  /-- The valuation on the algebraic closure extends the geometric place. -/
  hQ : V.comap (algebraMap (base K F) (Ω F)) = Q.valuationSubring

variable {K F} [CharZero F]

/-- A prolongation of a geometric place lies over a place of the original curve. -/
theorem exists_liesOver_of_above (hF : IsCurveFunctionField K F)
    (Q : Place (Kbar K F) (base K F)) (V : ValuationSubring (Ω F))
    (hQ : V.comap (algebraMap (base K F) (Ω F)) = Q.valuationSubring) :
    ∃ P : Place K F, LiesOver K F V P := by
  let : CharZero K := ⟨fun a b hab => Nat.cast_injective (R := F) (by
    simpa only [map_natCast] using congrArg (algebraMap K F) hab)⟩
  let := hF.isFunctionField
  have htop : V.comap (algebraMap F (Ω F)) ≠ ⊤ := by
    intro ht
    have hmem (x : F) : algebraMap F (Ω F) x ∈ V := by
      change x ∈ V.comap (algebraMap F (Ω F))
      rw [ht]
      trivial
    let i := (algebraMap F (Ω F)).codRestrict V.toSubring hmem
    have hall (x : Ω F) : x ∈ V :=
      LocalSubring.mem_of_isMax_of_isIntegral V.isMax_toLocalSubring
        (IsIntegral.map_of_comp_eq i (RingHom.id _) (RingHom.ext fun _ => rfl)
          (Algebra.IsIntegral.isIntegral x))
    obtain ⟨z, hz0, hz⟩ := Q.exists_ord_one_ne_zero
    have hm : z⁻¹ ∈ Q.valuationSubring := hQ ▸ hall (algebraMap (base K F) (Ω F) z⁻¹)
    change z⁻¹ = 0 ∨ 0 ≤ Q.ord z⁻¹ at hm
    rw [Q.ord_inv hz0, hz] at hm
    exact (hm.resolve_left (inv_ne_zero hz0)).not_gt (by decide)
  let P₀ : WeilCurves.FunctionField.Place K F :=
    ⟨V.comap (algebraMap F (Ω F)), htop, fun c => by
      have hm : algebraMap (Kbar K F) (base K F) (algebraMap K (Kbar K F) c) ∈
          Q.valuationSubring := Or.inr (by rw [Q.ord_algebraMap])
      have h := hQ.symm ▸ hm
      exact h⟩
  exact ⟨Place.ofWC P₀, fun x => P₀.mem_iff_ord_nonneg⟩

/-- Every place of the geometric function field admits a horizontal
prolongation to the algebraic closure. -/
theorem above_nonempty (hF : IsCurveFunctionField K F) (Q : Place (Kbar K F) (base K F)) :
    Nonempty (Above K F Q) := by
  obtain ⟨V, hQ⟩ := OAI.NumberTheory.Transcendence.RZ.exists_extension
    (algebraMap (base K F) (Ω F)) Q.valuationSubring
  obtain ⟨P, hP⟩ := exists_liesOver_of_above hF Q V hQ
  exact ⟨⟨V, P, hP, hQ⟩⟩

/-- A horizontal valuation restricts to a place of the geometric function field. -/
theorem exists_above_of_liesOver (hF : IsCurveFunctionField K F)
    (V : ValuationSubring (Ω F)) (P : Place K F) (hV : LiesOver K F V P) :
    ∃ Q : Place (Kbar K F) (base K F),
      V.comap (algebraMap (base K F) (Ω F)) = Q.valuationSubring := by
  let := (isCurveFunctionField_base K F hF).isFunctionField
  let Q₀ : WeilCurves.FunctionField.Place (Kbar K F) (base K F) :=
    ⟨V.comap (algebraMap (base K F) (Ω F)), by
      obtain ⟨z, hz0, hz⟩ := P.exists_ord_one_ne_zero
      intro ht
      have hm : algebraMap F (base K F) z⁻¹ ∈ V.comap (algebraMap (base K F) (Ω F)) := by
        rw [ht]
        trivial
      have h := (hV z⁻¹).mp hm
      rw [P.ord_inv hz0, hz] at h
      exact (h.resolve_left (inv_ne_zero hz0)).not_gt (by decide),
      fun c => coe_mem_of_liesOver hV c⟩
  exact ⟨Place.ofWC Q₀, SetLike.ext fun _ => Q₀.mem_iff_ord_nonneg⟩

omit [CharZero F] in
private theorem liesOver_smul (σ : Gal(Ω F/F)) (V : ValuationSubring (Ω F))
    (P : Place K F) (hV : LiesOver K F V P) :
    LiesOver K F (σ • V) P := by
  intro x
  rw [mem_pointwise_smul_iff_inv_smul_mem, AlgEquiv.smul_def, AlgEquiv.commutes]
  exact hV x

private theorem place_eq_of_liesOver (hF : IsCurveFunctionField K F)
    {V : ValuationSubring (Ω F)} {P Q : Place K F}
    (hP : LiesOver K F V P) (hQ : LiesOver K F V Q) : P = Q := by
  let : CharZero K := ⟨fun a b hab => Nat.cast_injective (R := F) (by
    simpa only [map_natCast] using congrArg (algebraMap K F) hab)⟩
  let := hF.isFunctionField
  apply (Place.equivWC K F).injective
  change P.toWC = Q.toWC
  apply WeilCurves.FunctionField.Place.ext
  exact SetLike.ext fun x => (hP x).symm.trans (hQ x)

private theorem ord_eq_of_smul (hF : IsCurveFunctionField K F) (p : ℕ)
    (σ : Gal(Ω F/F)) (V : ValuationSubring (Ω F))
    (P : Place K F) (hV : LiesOver K F V P)
    (x y : Additive (cover K F p)ˣ)
    (hy : ((y.toMul : cover K F p) : Ω F) = σ ((x.toMul : cover K F p) : Ω F)) :
    ord hF V P hV x = ord hF (σ • V) P (liesOver_smul σ V P hV) y := by
  obtain ⟨u, hu⟩ := exists_unit_valuation_eq hF V P hV (x.toMul : cover K F p) x.toMul.ne_zero
  have he : (((σ • V : ValuationSubring (Ω F)).valuation).comap σ.toRingHom).IsEquiv V.valuation := by
    apply (Valuation.isEquiv_iff_valuationSubring _ _).mpr
    ext z
    rw [Valuation.mem_valuationSubring_iff, Valuation.comap_apply, valuation_le_one_iff,
      mem_pointwise_smul_iff_inv_smul_mem, AlgEquiv.smul_def]
    simp
  have h' := he.eq_iff.mpr hu
  change (σ • V : ValuationSubring (Ω F)).valuation (σ ((x.toMul : cover K F p) : Ω F)) =
    (σ • V : ValuationSubring (Ω F)).valuation (σ (algebraMap F (Ω F) (u : F))) at h'
  rw [← hy, σ.commutes] at h'
  exact ((ord_eq_of_valuation_eq_iff hF V P hV x u).mpr hu).trans
    ((ord_eq_of_valuation_eq_iff hF _ P (liesOver_smul σ V P hV) y u).mpr h').symm

/-- The pro-`p` geometric action identifies the orders belonging to two
prolongations of the same place of the geometric base. -/
theorem exists_project_ord (hF : IsCurveFunctionField K F) (p : ℕ)
    (Q : Place (Kbar K F) (base K F)) (a b : Above K F Q) :
    ∃ g : GeomProP K F p, ∀ x : Additive (cover K F p)ˣ,
      ord hF a.V a.P a.hV x = ord hF b.V b.P b.hV (g • x) := by
  let : CharZero (base K F) := charZero_of_injective_algebraMap (algebraMap F (base K F)).injective
  let : Algebra.IsAlgebraic (base K F) (Ω F) := Algebra.IsAlgebraic.tower_top (K := F) _
  let : IsAlgClosure (base K F) (Ω F) := ⟨inferInstance, inferInstance⟩
  obtain ⟨σ, hσ⟩ := exists_smul_eq_of_eq_comap a.V b.V (a.hQ.trans b.hQ.symm)
  let τ := σ.restrictScalars F
  have hτ : τ ∈ (res K F).ker := by
    rw [← fixing_base, IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    exact σ.commutes (⟨x, hx⟩ : base K F)
  let g := project K F p ⟨τ, hτ⟩
  refine ⟨g, fun x => ?_⟩
  have hh := ord_eq_of_smul hF p τ a.V a.P a.hV x (g • x) (by
    rw [units_smul_coe]
    exact project_smul K F p ⟨τ, hτ⟩ (x.toMul : cover K F p))
  have hs : τ • a.V = b.V := hσ
  have hP : a.P = b.P := place_eq_of_liesOver hF (hs ▸ liesOver_smul τ a.V a.P a.hV) b.hV
  exact hh.trans (by cases a; cases b; cases hP; cases hs; rfl)

/-- Every geometric group element transports the order to another
prolongation of the same place. -/
theorem exists_smul_ord (hF : IsCurveFunctionField K F) (p : ℕ)
    (Q : Place (Kbar K F) (base K F)) (a : Above K F Q) (g : GeomProP K F p) :
    ∃ b : Above K F Q, ∀ x : Additive (cover K F p)ˣ,
      ord hF a.V a.P a.hV (g • x) = ord hF b.V b.P b.hV x := by
  obtain ⟨τ, rfl⟩ := project_surjective K F p g
  let σ : Gal(Ω F/F) := τ.val
  have hσ : σ ∈ (base K F).fixingSubgroup := fixing_base K F ▸ τ.property
  let b : Above K F Q :=
    ⟨σ⁻¹ • a.V, a.P, liesOver_smul σ⁻¹ a.V a.P a.hV, by
      rw [← a.hQ]
      ext z
      rw [ValuationSubring.mem_comap, mem_pointwise_smul_iff_inv_smul_mem, inv_inv,
        AlgEquiv.smul_def, ValuationSubring.mem_comap]
      exact Iff.of_eq (congrArg (fun u : Ω F => u ∈ a.V)
        ((IntermediateField.mem_fixingSubgroup_iff _ _).mp hσ z z.property))⟩
  refine ⟨b, fun x => ord_eq_of_smul hF p σ⁻¹ a.V a.P a.hV _ x ?_⟩
  rw [units_smul_coe, project_smul]
  exact (σ.symm_apply_apply _).symm

private theorem isGalois_base : IsGalois F (base K F) := by
  rw [← InfiniteGalois.normal_iff_isGalois, fixing_base]
  infer_instance

private noncomputable def actBase (σ : Gal(Ω F/F)) : base K F ≃ₐ[F] base K F := by
  let := isGalois_base (K := K) (F := F)
  exact σ.restrictNormal (base K F)

private theorem actBase_apply (σ : Gal(Ω F/F)) (x : base K F) :
    ((actBase (K := K) σ) x : Ω F) = σ x := by
  let := isGalois_base (K := K) (F := F)
  exact AlgEquiv.restrictNormal_apply (base K F) σ x

private theorem actBase_symm_apply (σ : Gal(Ω F/F)) (x : base K F) :
    ((actBase (K := K) σ).symm x : Ω F) = σ.symm x := by
  apply σ.injective
  rw [σ.apply_symm_apply, ← actBase_apply, AlgEquiv.apply_symm_apply]

private noncomputable def actPlace (σ : Gal(Ω F/F))
    (Q : Place (Kbar K F) (base K F)) : Place (Kbar K F) (base K F) where
  ord x := Q.ord ((actBase (K := K) σ).symm x)
  ord_zero := by rw [map_zero, Q.ord_zero]
  ord_mul hx hy := by
    rw [map_mul]
    exact Q.ord_mul ((map_ne_zero (actBase (K := K) σ).symm).mpr hx)
      ((map_ne_zero (actBase (K := K) σ).symm).mpr hy)
  min_ord_le h := by
    rw [map_add]
    apply Q.min_ord_le
    rw [← map_add]
    exact ((actBase (K := K) σ).symm.map_ne_zero_iff).mpr h
  ord_algebraMap c := by
    have he : (actBase (K := K) σ).symm (algebraMap (Kbar K F) (base K F) c) =
        algebraMap (Kbar K F) (base K F) (res K F σ⁻¹ c) := by
      apply Subtype.ext
      exact (actBase_symm_apply σ _).trans (res_apply_coe K F σ⁻¹ c).symm
    rw [he, Q.ord_algebraMap]
  exists_ord_one := by
    obtain ⟨x, hx⟩ := Q.exists_ord_one
    exact ⟨actBase (K := K) σ x, by rwa [AlgEquiv.symm_apply_apply]⟩

private theorem actPlace_inv_apply (σ : Gal(Ω F/F)) (Q : Place (Kbar K F) (base K F)) :
    actPlace σ⁻¹ (actPlace σ Q) = Q := by
  ext x
  change Q.ord ((actBase (K := K) σ).symm ((actBase (K := K) σ⁻¹).symm x)) = Q.ord x
  apply congrArg Q.ord
  apply Subtype.ext
  rw [actBase_symm_apply, actBase_symm_apply]
  exact σ.symm_apply_apply x

private noncomputable def actPlacePerm (σ : Gal(Ω F/F)) : Equiv.Perm (Place (Kbar K F) (base K F)) :=
  ⟨actPlace σ, actPlace σ⁻¹, actPlace_inv_apply σ, fun Q => by
    simpa only [inv_inv] using actPlace_inv_apply σ⁻¹ Q⟩

/-- An arithmetic automorphism of the tower permutes the geometric places
and carries orders to the corresponding orders at the transported places. -/
theorem exists_act_ord (hF : IsCurveFunctionField K F) (p : ℕ) (σ : Gal(Ω F/F)) :
    ∃ e : Equiv.Perm (Place (Kbar K F) (base K F)),
      ∀ (Q : Place (Kbar K F) (base K F)) (a : Above K F Q),
        ∃ b : Above K F (e Q), ∀ x : Additive (cover K F p)ˣ,
          ord hF a.V a.P a.hV x = ord hF b.V b.P b.hV (unitsMap (act K F p σ).toRingHom x) := by
  refine ⟨actPlacePerm σ, fun Q a => ?_⟩
  let b : Above K F ((actPlacePerm σ) Q) :=
    ⟨σ • a.V, a.P, liesOver_smul σ a.V a.P a.hV, by
      ext z
      rw [ValuationSubring.mem_comap, mem_pointwise_smul_iff_inv_smul_mem, AlgEquiv.smul_def]
      have hQ : (actBase (K := K) σ).symm z ∈ Q.valuationSubring ↔
          ((actBase (K := K) σ).symm z : Ω F) ∈ a.V := by
        rw [← a.hQ]
        rfl
      rw [actBase_symm_apply, Q.mem_valuationSubring_iff,
        map_eq_zero_iff _ (actBase (K := K) σ).symm.injective] at hQ
      exact hQ.symm⟩
  refine ⟨b, fun x => ord_eq_of_smul hF p σ a.V a.P a.hV x _ ?_⟩
  rw [unitsMap_coe]
  exact act_apply K F p σ (x.toMul : cover K F p)

end SectionConjecture.Standard.GeometricTower
