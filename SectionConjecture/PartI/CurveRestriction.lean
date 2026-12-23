import SectionConjecture.PartI.PointSection
import SectionConjecture.NumberField.OddDecomposition

/-!
# Galois restriction for curve function fields

In the comparison of draft Corollary 9.4 (`cor:full`), first restrict automorphisms
of the algebraic closures. Restriction to constants is a quotient map since the
curve is geometrically connected.
-/

namespace SectionConjecture

open OAI.NumberTheory.Transcendence (continuous_krull_iff eventually_krull_apply_eq)

/-- An embedding of algebraic closures whose base field maps into the target base field
induces a continuous restriction homomorphism on absolute Galois groups. -/
theorem exists_continuous_restriction {F L : Type} [Field F] [Field L] [CharZero F] [CharZero L]
    (e : Ω F →+* Ω L)
    (he : (algebraMap F (Ω F)).fieldRange.map e ≤ (algebraMap L (Ω L)).fieldRange) :
    ∃ j : Gal(Ω L / L) →* Gal(Ω F / F), Continuous j ∧ ∀ σ x, e (j σ x) = σ (e x) := by
  classical
  have hbase (σ : Gal(Ω L / L)) :
      (σ.toRingHom.comp e).comp (algebraMap F (Ω F)) = e.comp (algebraMap F (Ω F)) := by
    refine RingHom.ext fun x ↦ ?_
    obtain ⟨y, hy⟩ := RingHom.mem_fieldRange.mp
      (he ⟨algebraMap F (Ω F) x, RingHom.mem_fieldRange_self _ x, rfl⟩)
    change σ (e (algebraMap F (Ω F) x)) = e (algebraMap F (Ω F) x)
    rw [← hy]
    exact σ.commutes y
  have himage (σ : Gal(Ω L / L)) (x : Ω F) : σ (e x) ∈ e.fieldRange := by
    let p := minpoly F x
    have hp : p ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral x)
    have hsplit : (p.map (algebraMap F (Ω F))).Splits := IsAlgClosed.splits _
    apply RingHom.mem_fieldRange.mpr
    apply hsplit.mem_range_of_isRoot (Polynomial.map_ne_zero hp)
    rw [Polynomial.IsRoot, Polynomial.map_map, Polynomial.eval_map]
    have hx : p.eval₂ (algebraMap F (Ω F)) x = 0 := minpoly.aeval F x
    have h := congrArg (σ.toRingHom.comp e) hx
    rw [Polynomial.hom_eval₂, hbase σ, map_zero] at h
    exact h
  let ρ (σ : Gal(Ω L / L)) : Ω F →+* Ω F :=
    e.rangeRestrictFieldEquiv.symm.toRingHom.comp
      ((σ.toRingHom.comp e).codRestrict e.fieldRange (himage σ))
  have hρ (σ : Gal(Ω L / L)) (x : Ω F) : e (ρ σ x) = σ (e x) :=
    e.rangeRestrictFieldEquiv_apply_symm_apply _
  let f (σ : Gal(Ω L / L)) : Ω F →ₐ[F] Ω F :=
    ⟨ρ σ, fun x ↦ e.injective ((hρ σ _).trans (DFunLike.congr_fun (hbase σ) x))⟩
  let j' (σ : Gal(Ω L / L)) : Gal(Ω F / F) :=
    AlgEquiv.ofBijective (f σ) ⟨(f σ).injective, fun x ↦ ⟨ρ σ⁻¹ x, e.injective (by
      change e (ρ σ (ρ σ⁻¹ x)) = e x
      rw [hρ, hρ]
      exact σ.apply_symm_apply (e x))⟩⟩
  have hj' (σ : Gal(Ω L / L)) (x : Ω F) : e (j' σ x) = σ (e x) := hρ σ x
  let j : Gal(Ω L / L) →* Gal(Ω F / F) :=
    { toFun := j'
      map_one' := AlgEquiv.ext fun x ↦ e.injective (hj' 1 x)
      map_mul' := fun σ τ ↦ AlgEquiv.ext fun x ↦ e.injective (by
        change e (j' (σ * τ) x) = e (j' σ (j' τ x))
        rw [hj', hj', hj']
        rfl) }
  refine ⟨j, continuous_krull_iff.mpr (fun x _ σ ↦ ?_), hj'⟩
  filter_upwards [eventually_krull_apply_eq (Algebra.IsAlgebraic.isAlgebraic (e x)) σ] with τ hτ
  exact e.injective ((hj' τ x).trans (hτ.trans (hj' σ x).symm))

/-- For a curve function field, restriction from the absolute Galois group to the algebraic
constants is surjective. A constant fixed by the image lies in the function field and hence
belongs to the base field. -/
theorem surjective_res_of_curve {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero K]
    (hF : IsCurveFunctionField K F) : Function.Surjective (res K F) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have : T2Space (GK K F) := krullTopology_t2
  let H := (res K F).range
  have hclosed : IsClosed (H : Set (GK K F)) := by
    simpa only [H, MonoidHom.coe_range, Set.image_univ] using
      (isCompact_univ.image (continuous_res K F)).isClosed
  have hfixed : IntermediateField.fixedField H = ⊥ := by
    refine eq_bot_iff.mpr fun c hc ↦ ?_
    have hcfix (σ : Gal(Ω F / F)) : σ (c : Ω F) = c := by
      have he := (IntermediateField.mem_fixedField_iff H c).mp hc (res K F σ) ⟨σ, rfl⟩
      rw [← res_apply_coe K F σ c, he]
    obtain ⟨b, hb⟩ := IntermediateField.mem_bot.mp
      ((InfiniteGalois.mem_bot_iff_fixed (c : Ω F)).mpr hcfix)
    have hbalg : IsAlgebraic K b := by
      apply (isAlgebraic_algebraMap_iff (algebraMap F (Ω F)).injective).mp
      rw [hb]
      exact mem_algebraicClosure_iff.mp c.property
    obtain ⟨k, hk⟩ := hF.algClosed b hbalg
    apply IntermediateField.mem_bot.mpr
    refine ⟨k, Subtype.ext ?_⟩
    change algebraMap K (Ω F) k = (c : Ω F)
    rw [IsScalarTower.algebraMap_apply K F (Ω F), hk, hb]
  apply MonoidHom.range_eq_top.mp
  calc
    (res K F).range = (IntermediateField.fixedField H).fixingSubgroup :=
      (InfiniteGalois.fixingSubgroup_fixedField ⟨H, hclosed⟩).symm
    _ = ⊤ := by rw [hfixed, IntermediateField.fixingSubgroup_bot]

/-- Transport the local Galois action on the constants through an identification of their
algebraic closures. Restriction from the local curve function field gives continuity
for the transported homomorphism on constants. -/
theorem transfer_constants {K F k L A : Type} [Field K] [Field F] [Algebra K F]
    [Field k] [Field L] [Algebra k L] [CharZero k] [Field A] [Algebra k A]
    (hL : IsCurveFunctionField k L) (B : Subgroup (GK K F)) (t : Kbar K F →+* A)
    (γ : Gal(A / k) →* GK K F) (hinj : Function.Injective γ) (hrange : γ.range = B)
    (hγ : ∀ σ x, t (γ σ x) = σ (t x)) (e : Ω F →+* Ω L) (w : A ≃ₐ[k] Kbar k L)
    (hw : ∀ x : Kbar K F, e x = (w (t x) : Ω L)) (j : Gal(Ω L / L) →* Gal(Ω F / F))
    (hc : Continuous j) (hj : ∀ σ x, e (j σ x) = σ (e x)) :
    ∃ δ : GK k L →* GK K F, Function.Injective δ ∧ Continuous δ ∧ δ.range = B ∧
      ∀ σ, res K F (j σ) = δ (res k L σ) := by
  let ρ := w.symm.autCongr
  let δ := γ.comp ρ.toMonoidHom
  have hρ (τ : GK k L) (a : A) : w (ρ τ a) = τ (w a) := w.apply_symm_apply _
  have hcomm (σ : Gal(Ω L / L)) : res K F (j σ) = δ (res k L σ) := by
    refine AlgEquiv.ext fun x ↦ t.injective ?_
    change t (res K F (j σ) x) = t (γ (ρ (res k L σ)) x)
    rw [hγ]
    apply w.injective
    refine Subtype.ext ?_
    calc
      (w (t (res K F (j σ) x)) : Ω L) = e (j σ (x : Ω F)) := by
        rw [← hw, res_apply_coe]
      _ = σ (e x) := hj _ _
      _ = (w (ρ (res k L σ) (t x)) : Ω L) := by
        rw [hw, hρ, res_apply_coe]
  have hδrange : δ.range = B := by
    change (γ.comp ρ.toMonoidHom).range = B
    rw [MonoidHom.range_comp, MonoidHom.range_eq_top.mpr ρ.surjective, Subgroup.map_top, hrange]
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  have : T2Space (GK k L) := krullTopology_t2
  have hres := continuous_res k L
  have hquot := hres.isClosedMap.isQuotientMap hres (surjective_res_of_curve hL)
  refine ⟨δ, hinj.comp ρ.injective, hquot.continuous_iff.mpr ?_, hδrange, hcomm⟩
  have heq : (⇑δ ∘ ⇑(res k L)) = (⇑(res K F) ∘ ⇑j) := funext fun σ ↦ (hcomm σ).symm
  rw [heq]
  exact (continuous_res K F).comp hc

/-- A finite extension of a curve function field with the same algebraic constants
is again a curve function field over the base. -/
theorem curve_of_finite_extension {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero K]
    (hF : IsCurveFunctionField K F) (E : IntermediateField F (Ω F)) [FiniteDimensional F E]
    (hconst : ∀ x : E, IsAlgebraic K x → x ∈ (algebraMap K E).range) :
    IsCurveFunctionField K E := by
  refine ⟨?_, ?_, hconst⟩
  · have : Algebra.EssFiniteType K F := IntermediateField.fg_top_iff.mp hF.fg
    exact IntermediateField.fg_top_iff.mpr (Algebra.EssFiniteType.comp K F E)
  · have h := trdeg_add_eq K F (A := E)
    rw [hF.trdeg_eq_one, trdeg_eq_zero (R := F) (A := E), add_zero] at h
    exact h.symm

end SectionConjecture
