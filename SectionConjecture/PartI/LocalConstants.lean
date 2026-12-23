import SectionConjecture.Curves.Pi1
import SectionConjecture.NumberField.OddDecomposition

/-!
# Decomposition groups and local fields

For draft Lemma 9.3 (`lem:fibre`) and Corollary 9.4 (`cor:full`), realize the intersection
of a decomposition group and an open subgroup as the Galois group of a finite extension
of the local prime field. A valuation-preserving automorphism of the algebraic numbers
preserves the norm, so it extends to the local algebraic closure by `mem_range_resQ`.
-/

namespace SectionConjecture

open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Arith.Local
open _root_.ValuationSubring
open scoped Pointwise

private noncomputable def embeddingAbsoluteValue {E L : Type} [Field E] [NormedField L]
    (j : E →+* L) : AbsoluteValue E ℝ where
  toFun x := ‖j x‖
  map_mul' x y := by rw [map_mul, norm_mul]
  nonneg' _ := norm_nonneg _
  eq_zero' x := by rw [norm_eq_zero, map_eq_zero_iff j j.injective]
  add_le' x y := by simpa only [map_add] using norm_add_le (j x) (j y)

private theorem norm_eq_of_mem_decompositionSubgroup {K E : Type} [Field K] [Field E]
    [Algebra K E] {p : ℕ} [Fact p.Prime] (j : E →+* Qpbar p) (σ : Gal(E/K))
    (hσ : σ ∈ decompositionSubgroup K ((integers (Qpbar p)).comap j)) (x : E) :
    ‖j (σ x)‖ = ‖j x‖ := by
  let V := (integers (Qpbar p)).comap j
  have hV : σ⁻¹ • V = V := MulAction.mem_stabilizer_iff.mp
    (inv_mem hσ : σ⁻¹ ∈ decompositionSubgroup K V)
  have hball (y : E) : ‖j (σ y)‖ ≤ 1 ↔ ‖j y‖ ≤ 1 := by
    have hm : y ∈ σ⁻¹ • V ↔ y ∈ V := by rw [hV]
    simpa only [V, ValuationSubring.mem_inv_pointwise_smul_iff, AlgEquiv.smul_def,
      ValuationSubring.mem_comap, mem_integers] using hm
  let a := embeddingAbsoluteValue j
  let b := embeddingAbsoluteValue (j.comp σ.toRingHom)
  have hab : a.IsEquiv b := by
    intro y z
    change ‖j y‖ ≤ ‖j z‖ ↔ ‖j (σ y)‖ ≤ ‖j (σ z)‖
    by_cases hz : z = 0
    · simp [hz]
    · have h₁ : 0 < ‖j z‖ := norm_pos_iff.mpr ((map_ne_zero j).2 hz)
      have h₂ : 0 < ‖j (σ z)‖ := norm_pos_iff.mpr ((map_ne_zero j).2 ((map_ne_zero σ).2 hz))
      simpa only [map_div₀, norm_div, div_le_one₀ h₁, div_le_one₀ h₂] using (hball (y / z)).symm
  obtain ⟨c, _, hc⟩ := AbsoluteValue.isEquiv_iff_exists_rpow_eq.mp hab
  have hcp : ‖(p : Qpbar p)‖ ^ c = ‖(p : Qpbar p)‖ := by
    have h := congrFun hc (p : E)
    change ‖j (p : E)‖ ^ c = ‖j (σ (p : E))‖ at h
    simpa only [map_natCast] using h
  have hp0 : 0 < ‖(p : Qpbar p)‖ :=
    norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have hp1 : ‖(p : Qpbar p)‖ < 1 := norm_p_lt_one p (Qpbar p)
  have hc1 : c = 1 :=
    (Real.rpow_right_inj hp0 hp1.ne).mp (hcp.trans (Real.rpow_one _).symm)
  have hx := congrFun hc x
  change ‖j x‖ ^ c = ‖j (σ x)‖ at hx
  simpa only [hc1, Real.rpow_one] using hx.symm

/-- An arithmetic automorphism stabilizing the valuation ring pulled back from a fixed
p-adic embedding is induced by a local absolute Galois element. -/
private theorem exists_gqp_of_mem_decompositionSubgroup {K F : Type} [Field K] [NumberField K]
    [Field F] [Algebra K F] {p : ℕ} [Fact p.Prime] (j : Kbar K F →+* Qpbar p)
    (σ : GK K F) (hσ : σ ∈ decompositionSubgroup K ((integers (Qpbar p)).comap j)) :
    ∃ τ : GQp p, ∀ x, j (σ x) = τ (j x) := by
  let e := IsAlgClosure.equivOfAlgebraic ℚ K (Kbar K F) qbar
  let ι := j.comp e.symm.toRingHom
  let s : GQ := (e.symm.trans (σ.restrictScalars ℚ)).trans e
  have hs (x : qbar) : ‖ι (s x)‖ = ‖ι x‖ := by
    change ‖j (e.symm (e (σ (e.symm x))))‖ = ‖j (e.symm x)‖
    rw [e.symm_apply_apply]
    exact norm_eq_of_mem_decompositionSubgroup j σ hσ (e.symm x)
  obtain ⟨τ, hτ⟩ := (mem_range_resQ ι s).mpr hs
  refine ⟨τ, fun x ↦ ?_⟩
  calc
    j (σ x) = ι (s (e x)) := by
      change j (σ x) = j (e.symm (e (σ (e.symm (e x)))))
      simp only [e.symm_apply_apply]
    _ = τ (ι (e x)) := by rw [← hτ, resQ_apply]
    _ = τ (j x) := congrArg τ (congrArg j (e.symm_apply_apply x))

/-- A local Galois automorphism is determined by its action on the image of the
algebraic constants. This image contains a dense copy of the algebraic numbers. -/
private theorem eq_one_of_fixes_padicEmbedding {K F : Type} [Field K] [NumberField K]
    [Field F] [Algebra K F] {p : ℕ} [Fact p.Prime] (j : Kbar K F →+* Qpbar p)
    (σ : GQp p) (h : ∀ x, σ (j x) = j x) : σ = 1 := by
  have : IsAlgClosed (Kbar K F) := IsAlgClosure.isAlgClosed K
  have : CharZero (Kbar K F) := charZero_of_injective_algebraMap (algebraMap K _).injective
  let i := IsAlgClosed.lift (R := ℚ) (S := qbar) (M := Kbar K F)
  let ι := j.comp i.toRingHom
  apply resQ_injective ι
  rw [map_one]
  refine AlgEquiv.ext fun x ↦ ι.injective ?_
  change ι (resQ ι σ x) = ι x
  rw [resQ_apply]
  exact h (i x)

variable {K F : Type} [Field K] [Field F] [Algebra K F]

/-- Restrict local automorphisms to the algebraic constants. Adjoining the fixed field
of the open subgroup to the local prime field cuts the image down to the indicated
intersection in draft Corollary 9.4 (`cor:full`). -/
theorem exists_decomposition_realization [NumberField K]
    (G' : OpenSubgroup (GK K F)) (V : ValuationSubring (Kbar K F))
    (p : ℕ) [Fact p.Prime] (t : Kbar K F →+* Qpbar p)
    (ht : V = (integers (Qpbar p)).comap t) :
    ∃ k : IntermediateField ℚ_[p] (Qpbar p), FiniteDimensional ℚ_[p] k ∧
      ∃ (i : K →+* k) (γ : Gal(Qpbar p / k) →* GK K F),
        (algebraMap k (Qpbar p)).comp i = t.comp (algebraMap K (Kbar K F)) ∧
        Function.Injective γ ∧ γ.range = decompositionSubgroup K V ⊓ G'.toSubgroup ∧
        ∀ σ x, t (γ σ x) = σ (t x) := by
  let E := Kbar K F
  have : IsAlgClosed E := IsAlgClosure.isAlgClosed K
  have : Algebra.IsAlgebraic ℚ E := Algebra.IsAlgebraic.trans ℚ K E
  have : IsAlgClosure ℚ E := ⟨inferInstance, inferInstance⟩
  let : Algebra E (Qpbar p) := t.toAlgebra
  have : IsScalarTower ℚ E (Qpbar p) := IsScalarTower.of_algebraMap_eq fun r ↦ by
    change algebraMap ℚ (Qpbar p) r = t (algebraMap ℚ E r)
    simp
  let N := IntermediateField.fixedField G'.toSubgroup
  have hN : N.fixingSubgroup = G'.toSubgroup :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨G'.toSubgroup, G'.isClosed⟩
  have : FiniteDimensional K N := (InfiniteGalois.isOpen_iff_finite N).mp
    (by rw [hN]; exact G'.isOpen)
  have : FiniteDimensional ℚ N := FiniteDimensional.trans ℚ K N
  let b := Module.finBasis ℚ N
  let k : IntermediateField ℚ_[p] (Qpbar p) :=
    IntermediateField.adjoin _ (Set.range fun i ↦ t (b i).val)
  have : FiniteDimensional ℚ_[p] k :=
    IntermediateField.finiteDimensional_adjoin fun x _ ↦
      (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have htN (x : N) : t x.val ∈ k := by
    change (t.comp N.val.toRingHom) x ∈ k
    rw [← b.sum_repr x, map_sum]
    refine k.sum_mem fun i _ ↦ ?_
    rw [Algebra.smul_def, map_mul]
    refine k.mul_mem ?_ (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
    simp
  let i := (t.comp (algebraMap K E)).codRestrict k.toSubring
    (fun a ↦ htN (algebraMap K N a))
  let r (σ : Gal(Qpbar p / k)) : Gal(E/ℚ) :=
    AlgEquiv.restrictNormalHom E (σ.restrictScalars ℚ)
  have hr (σ : Gal(Qpbar p / k)) (x : E) : t (r σ x) = σ (t x) :=
    AlgEquiv.restrictNormal_commutes (σ.restrictScalars ℚ) E x
  have hfix (σ : Gal(Qpbar p / k)) (y : N) : σ (t y.val) = t y.val :=
    σ.commutes (⟨t y.val, htN y⟩ : k)
  let γ : Gal(Qpbar p / k) →* GK K F :=
    { toFun := fun σ ↦ AlgEquiv.ofRingEquiv (f := (r σ).toRingEquiv) fun a ↦
        t.injective ((hr σ (algebraMap K E a)).trans (hfix σ (algebraMap K N a)))
      map_one' := by
        refine AlgEquiv.ext fun x ↦ ?_
        exact t.injective (hr 1 x)
      map_mul' := by
        intro σ τ
        refine AlgEquiv.ext fun x ↦ ?_
        exact t.injective ((hr (σ * τ) x).trans
          ((hr σ (r τ x)).trans (congrArg σ (hr τ x))).symm) }
  have hγ (σ : Gal(Qpbar p / k)) (x : E) : t (γ σ x) = σ (t x) := hr σ x
  refine ⟨k, inferInstance, i, γ, rfl, ?_, ?_, hγ⟩
  · apply (injective_iff_map_eq_one γ).mpr
    intro σ hσ
    have h := eq_one_of_fixes_padicEmbedding t (σ.restrictScalars ℚ_[p]) (fun x ↦ by
      change σ (t x) = t x
      rw [← hγ, hσ]
      rfl)
    exact AlgEquiv.ext fun x ↦ DFunLike.congr_fun h x
  · apply le_antisymm
    · rintro _ ⟨σ, rfl⟩
      constructor
      · change γ σ ∈ decompositionSubgroup K V
        rw [ht, ← inv_mem_iff, MulAction.mem_stabilizer_iff]
        ext y
        rw [ValuationSubring.mem_inv_pointwise_smul_iff, AlgEquiv.smul_def,
          ValuationSubring.mem_comap, ValuationSubring.mem_comap,
          OAI.NumberTheory.Transcendence.Arith.Local.mem_integers,
          OAI.NumberTheory.Transcendence.Arith.Local.mem_integers]
        rw [hγ, show ‖σ (t y)‖ = ‖t y‖ from norm_gqp_apply (σ.restrictScalars ℚ_[p]) _]
      · change γ σ ∈ G'.toSubgroup
        rw [← hN, IntermediateField.mem_fixingSubgroup_iff]
        exact fun y hy ↦ t.injective ((hγ σ y).trans (hfix σ ⟨y, hy⟩))
    · intro g hg
      obtain ⟨σ, hσ⟩ := exists_gqp_of_mem_decompositionSubgroup t g (ht ▸ hg.1)
      have hσk : σ ∈ k.fixingSubgroup := by
        rw [IntermediateField.mem_fixingSubgroup_iff]
        have hgN : g ∈ N.fixingSubgroup := hN.symm ▸ hg.2
        intro x hx
        have hle : k ≤ IntermediateField.fixedField (Subgroup.zpowers σ) := by
          refine IntermediateField.adjoin_le_iff.mpr ?_
          rintro _ ⟨a, rfl⟩
          apply (IntermediateField.mem_fixedField_iff _ _).mpr
          have ha : σ (t (b a).val) = t (b a).val := by
            rw [← hσ, (IntermediateField.mem_fixingSubgroup_iff _ _).mp hgN _ (b a).property]
          exact fun τ hτ ↦ show τ ∈ MulAction.stabilizer (GQp p) (t (b a).val) from
            Subgroup.zpowers_le.mpr (show σ ∈ MulAction.stabilizer (GQp p) (t (b a).val) from ha) hτ
        exact (IntermediateField.mem_fixedField_iff _ x).mp (hle hx) σ (Subgroup.mem_zpowers σ)
      let τ : Gal(Qpbar p / k) := AlgEquiv.ofRingEquiv (f := σ.toRingEquiv) fun x ↦
        (IntermediateField.mem_fixingSubgroup_iff k σ).mp hσk _ x.property
      exact ⟨τ, AlgEquiv.ext fun x ↦ t.injective ((hγ τ x).trans (hσ x).symm)⟩

end SectionConjecture
