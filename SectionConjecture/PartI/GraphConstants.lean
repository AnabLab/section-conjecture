import SectionConjecture.PartI.MarkedGraphs

/-!
# Failure of a graph comparison

Keep track of the embeddings of constants as residue graphs are pulled back.
Failure to permute the family in either direction gives an unequal pair at
a single embedding of the algebraic constants.
-/

noncomputable section

namespace SectionConjecture.PartI

open IsDedekindDomain
open OAI.NumberTheory.Transcendence.Arith.Local (Qpbar)
open scoped _root_.NumberField

variable {K F : Type} [Field K] [NumberField K] [Field F] [Algebra K F]

private theorem ringAut_mem_Kbar (σ : RingAut (Ω F)) {x : Ω F} (hx : x ∈ Kbar K F) :
    σ x ∈ Kbar K F := by
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  let : CharZero (Ω F) := charZero_of_injective_algebraMap (algebraMap F (Ω F)).injective
  have h (z : Ω F) : z ∈ Kbar K F ↔ IsAlgebraic ℚ z := by
    change z ∈ (Kbar K F).restrictScalars ℚ ↔ _
    rw [← algebraicClosure.eq_restrictScalars_of_isAlgebraic ℚ K (Ω F)]
    exact mem_algebraicClosure_iff
  exact (h _).mpr (((h _).mp hx).algHom σ.toRingHom.toRatAlgHom)

/-- Ring automorphisms of the ambient field preserve its algebraic constants.
This gives the permutation of conjugate coordinates in draft Lemma 8.2
(`lem:graph`). -/
def restrictKbar : RingAut (Ω F) →* RingAut (Kbar K F) where
  toFun σ :=
    { toFun := fun a ↦ ⟨σ a, ringAut_mem_Kbar σ a.property⟩
      invFun := fun a ↦ ⟨σ.symm a, ringAut_mem_Kbar σ.symm a.property⟩
      left_inv := fun a ↦ Subtype.ext (σ.symm_apply_apply (a : Ω F))
      right_inv := fun a ↦ Subtype.ext (σ.apply_symm_apply (a : Ω F))
      map_mul' := fun a b ↦ Subtype.ext (map_mul σ (a : Ω F) b)
      map_add' := fun a b ↦ Subtype.ext (map_add σ (a : Ω F) b) }
  map_one' := RingEquiv.ext fun _ ↦ rfl
  map_mul' := fun _ _ ↦ RingEquiv.ext fun _ ↦ rfl

/-- The action on constants is the restriction of the ambient action. -/
@[simp] theorem coe_restrictKbar_apply (σ : RingAut (Ω F)) (a : Kbar K F) :
    ((restrictKbar σ a : Kbar K F) : Ω F) = σ a := rfl

/-- For an automorphism over the original function field, restriction on
constants agrees with the canonical absolute Galois restriction. -/
@[simp] theorem restrictKbar_toRingEquiv (g : Gal(Ω F / F)) :
    restrictKbar (K := K) g.toRingEquiv = (res K F g).toRingEquiv :=
  RingEquiv.ext fun a ↦ Subtype.ext (res_apply_coe K F g a).symm

/-- Pullback of a graph evaluates its constants after the restricted
automorphism on constants. -/
theorem mem_preimage_markedGraph_constants_iff {Y : Type*}
    (σ : RingAut (Ω F)) (G : Set (Ω F × Y)) (a : Kbar K F) (y : Y) :
    ((a : Ω F), y) ∈ (Prod.map σ id) ⁻¹' G ↔
      (((restrictKbar σ a : Kbar K F) : Ω F), y) ∈ G :=
  Iff.rfl

/-- A constant embedding of the pullback is transported back by the inverse
of the restricted automorphism on constants. -/
theorem constants_mem_of_prodMap_preimage {Y : Type*} (σ : RingAut (Ω F))
    {G : Set (Ω F × Y)} {j : Kbar K F → Y}
    (hj : ∀ a : Kbar K F, ((a : Ω F), j a) ∈ (Prod.map σ id) ⁻¹' G)
    (a : Kbar K F) : ((a : Ω F), j ((restrictKbar σ).symm a)) ∈ G := by
  have h := (mem_preimage_markedGraph_constants_iff σ G _ _).mp
    (hj ((restrictKbar σ).symm a))
  rwa [RingEquiv.apply_symm_apply] at h

attribute [local instance] MarkedPlace.alg MarkedPlace.tower

variable {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F} {f : GK K F → Pi1 K F}
  {p : ℕ} [Fact p.Prime]

/-- At the constants a marked residue graph is the graph of a field embedding.
The embedding is the composition of Galois restriction, constant inclusion,
marked evaluation, and local comparison, as used in draft Lemma 8.2. -/
theorem exists_constants_of_mem_markedResidueGraphs {G : Set (Ω F × Qpbar p)}
    (hG : G ∈ markedResidueGraphs φ f p) :
    ∃ j : Kbar K F →+* Qpbar p, ∀ (a : Kbar K F) (y : Qpbar p), ((a : Ω F), y) ∈ G ↔ j a = y := by
  obtain ⟨w, Z, g, β, _, _, rfl⟩ := hG
  let j := β.comp (Z.r.comp (Z.c.comp (res K F g).toAlgHom)).toRingHom
  refine ⟨j, fun a y ↦ ?_⟩
  have hc : g (a : Ω F) = (Z.c (res K F g a) : Ω F) :=
    (res_apply_coe K F g a).symm.trans (Z.coe_c _).symm
  have hmem : g (a : Ω F) ∈ Z.W := hc.symm ▸ (Z.c (res K F g a)).property
  have ha : (a : Ω F) ∈ geomField K F :=
    (le_sup_left : (Kbar K F).toSubfield ≤ geomField K F) a.property
  have heq (h : g (a : Ω F) ∈ Z.W) : (⟨g (a : Ω F), h⟩ : Z.W) = Z.c (res K F g a) :=
    Subtype.ext hc
  change ((a : Ω F) ∈ geomField K F ∧
    ∃ h : g (a : Ω F) ∈ Z.W, β (Z.r ⟨g (a : Ω F), h⟩) = y) ↔
    β (Z.r (Z.c (res K F g a))) = y
  exact ⟨fun ⟨_, h, hh⟩ ↦ heq h ▸ hh, fun h ↦ ⟨ha, hmem, (heq hmem).symm ▸ h⟩⟩

/-- At a failed graph comparison in draft Lemma 8.2 (`lem:graph`), choose
the coordinate embedding to exhibit a mark with no match on the other side. -/
theorem exists_unmatched_marks_of_graph_failure (τ : RingAut (Kbar K F))
    (σ : RingAut (Ω F)) {G : Set (Ω F × Qpbar p)}
    (hG : ¬ (G ∈ markedResidueGraphs φ f p ↔
      (Prod.map σ id) ⁻¹' G ∈ markedResidueGraphs φ f p)) :
    ∃ e : Kbar K F →+* Qpbar p,
      (∃ G₁ ∈ markedResidueGraphs φ f p, (∀ a : Kbar K F, ((a : Ω F), e (τ a)) ∈ G₁) ∧
        (Prod.map σ id) ⁻¹' G₁ ∉ markedResidueGraphs φ f p) ∨
      (∃ H ∈ markedResidueGraphs φ f p,
        (∀ a : Kbar K F, ((a : Ω F), e (τ (restrictKbar σ a))) ∈ H) ∧
        ∀ G₁ ∈ markedResidueGraphs φ f p, (Prod.map σ id) ⁻¹' G₁ ≠ H) := by
  classical
  by_cases hm : G ∈ markedResidueGraphs φ f p
  · obtain ⟨b, hb⟩ := exists_constants_of_mem_markedResidueGraphs hm
    let e := b.comp τ.symm.toRingHom
    refine ⟨e, Or.inl ⟨G, hm, fun a ↦ ?_, fun h ↦ hG (iff_of_true hm h)⟩⟩
    change ((a : Ω F), b (τ.symm (τ a))) ∈ G
    rw [RingEquiv.symm_apply_apply]
    exact (hb a (b a)).mpr rfl
  · have hσm : (Prod.map σ id) ⁻¹' G ∈ markedResidueGraphs φ f p :=
      of_not_not fun h ↦ hG (iff_of_false hm h)
    obtain ⟨b, hb⟩ := exists_constants_of_mem_markedResidueGraphs hσm
    let ρ := restrictKbar (K := K) σ
    let e := b.comp (ρ.symm.toRingHom.comp τ.symm.toRingHom)
    refine ⟨e, Or.inr ⟨(Prod.map σ id) ⁻¹' G, hσm, fun a ↦ ?_, fun G₁ hG₁ heq ↦ ?_⟩⟩
    · change ((a : Ω F), b (ρ.symm (τ.symm (τ (ρ a))))) ∈ (Prod.map σ id) ⁻¹' G
      rw [RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply]
      exact (hb a (b a)).mpr rfl
    · have hsurj : Function.Surjective (Prod.map σ (id : Qpbar p → Qpbar p)) :=
        σ.surjective.prodMap Function.surjective_id
      exact hm (hsurj.preimage_injective heq ▸ hG₁)

/-- If every constant embedding is realized, a failed graph comparison gives
two marked graphs on the prescribed conjugate coordinates that differ after
pullback. The embedding for this inequality may be chosen at the failed comparison. -/
theorem exists_distinct_markedGraphs_of_graph_failure (τ : RingAut (Kbar K F))
    (σ : RingAut (Ω F)) {G : Set (Ω F × Qpbar p)}
    (hG : ¬ (G ∈ markedResidueGraphs φ f p ↔
      (Prod.map σ id) ⁻¹' G ∈ markedResidueGraphs φ f p))
    (haligned : ∀ j : Kbar K F →+* Qpbar p, ∃ H ∈ markedResidueGraphs φ f p,
      ∀ a : Kbar K F, ((a : Ω F), j a) ∈ H) :
    ∃ (e : Kbar K F →+* Qpbar p) (G₁ H : Set (Ω F × Qpbar p)),
      G₁ ∈ markedResidueGraphs φ f p ∧ H ∈ markedResidueGraphs φ f p ∧
      (∀ a : Kbar K F, ((a : Ω F), e (τ a)) ∈ G₁) ∧
      (∀ a : Kbar K F, ((a : Ω F), e (τ (restrictKbar σ a))) ∈ H) ∧
      (Prod.map σ id) ⁻¹' G₁ ≠ H := by
  obtain ⟨e, h | h⟩ := exists_unmatched_marks_of_graph_failure τ σ hG
  · obtain ⟨G₁, hG₁, he, hσ⟩ := h
    obtain ⟨H, hH, hH'⟩ := haligned (e.comp (τ.toRingHom.comp (restrictKbar σ).toRingHom))
    exact ⟨e, G₁, H, hG₁, hH, he, hH', fun hh ↦ hσ (hh.symm ▸ hH)⟩
  · obtain ⟨H, hH, he, hσ⟩ := h
    obtain ⟨G₁, hG₁, hG₁'⟩ := haligned (e.comp τ.toRingHom)
    exact ⟨e, G₁, H, hG₁, hH, hG₁', he, hσ G₁ hG₁⟩

end SectionConjecture.PartI
