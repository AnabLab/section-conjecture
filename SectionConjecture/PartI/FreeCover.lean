import SectionConjecture.PartI.InertiaLift

/-!
# Geometric constants and free actions on covers

The inertia hypothesis of Corollary 9.4 (`cor:full`) becomes a statement
about a finite Galois action on the geometric curve. Prolong a valuation to
the algebraic closure, then adjust the lift of any stabilizing automorphism
by conjugacy of prolongations. The resulting lift belongs to inertia.
-/

namespace SectionConjecture

local instance {k L : Type} [Field k] [Field L] [Algebra k L]
    (B : IntermediateField (Kbar k L) (Ω L)) : Module.IsTorsionFree B (Ω L) :=
  Module.isTorsionFree_iff_algebraMap_injective.mpr B.val.injective

/-- The ambient algebraic closure is algebraic over the geometric compositum
used in draft Corollary 9.4 (`cor:full`), since the compositum contains the function field. -/
theorem isAlgClosure_geometric_compositum {k L : Type} [Field k] [Field L] [Algebra k L]
    (B : IntermediateField (Kbar k L) (Ω L))
    (hB : B.toSubfield = (algebraMap L (Ω L)).fieldRange ⊔ (Kbar k L).toSubfield) :
    IsAlgClosure B (Ω L) := by
  let j : L →+* B := (algebraMap L (Ω L)).codRestrict B.toSubfield fun x ↦ by
    rw [hB]
    exact (le_sup_left : (algebraMap L (Ω L)).fieldRange ≤ _)
      (RingHom.mem_fieldRange.mpr ⟨x, rfl⟩)
  let : Algebra L B := j.toAlgebra
  let : IsScalarTower L B (Ω L) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  exact ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := L) B⟩

/-- The compositum with the algebraic constants is a curve function field over those
constants, as used in the geometric cover comparison of Corollary 9.4 (`cor:full`). -/
theorem isCurve_geometric_compositum {k L : Type} [Field k] [Field L] [Algebra k L]
    (hL : IsCurveFunctionField k L) (B : IntermediateField (Kbar k L) (Ω L))
    (hB : B.toSubfield = (algebraMap L (Ω L)).fieldRange ⊔ (Kbar k L).toSubfield) :
    IsCurveFunctionField (Kbar k L) B := by
  let : IsAlgClosure B (Ω L) := isAlgClosure_geometric_compositum B hB
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨s, hs⟩ := hL.fg
    let f := IsScalarTower.toAlgHom k L (Ω L)
    have hsΩ : IntermediateField.adjoin k (f '' (s : Set L)) = f.fieldRange := by
      rw [← IntermediateField.adjoin_map, hs, ← AlgHom.fieldRange_eq_map]
    have hadjoin : IntermediateField.adjoin (Kbar k L) (f '' (s : Set L)) = B := by
      apply IntermediateField.toSubfield_injective
      change ((IntermediateField.adjoin (Kbar k L) (f '' (s : Set L))).restrictScalars k).toSubfield =
        B.toSubfield
      rw [IntermediateField.restrictScalars_adjoin_eq_sup, hsΩ, IntermediateField.sup_toSubfield,
        AlgHom.fieldRange_toSubfield, hB]
      exact sup_comm _ _
    have hfg : B.FG := hadjoin ▸ IntermediateField.fg_adjoin_of_finite (s.finite_toSet.image f)
    exact IntermediateField.fg_top_iff.mpr (IntermediateField.essFiniteType_iff.mpr hfg)
  · let : FaithfulSMul (Kbar k L) B :=
      (faithfulSMul_iff_algebraMap_injective (Kbar k L) B).mpr
        (algebraMap (Kbar k L) B).injective
    let : FaithfulSMul B (Ω L) :=
      (faithfulSMul_iff_algebraMap_injective B (Ω L)).mpr B.val.injective
    calc
      Algebra.trdeg (Kbar k L) B = Algebra.trdeg (Kbar k L) (Ω L) := by
        simpa only [trdeg_eq_zero (R := B) (A := Ω L), add_zero] using
          trdeg_add_eq (Kbar k L) B (A := Ω L)
      _ = Algebra.trdeg k (Ω L) := by
        simpa only [trdeg_eq_zero (R := k) (A := Kbar k L), zero_add] using
          trdeg_add_eq k (Kbar k L) (A := Ω L)
      _ = 1 := by
        simpa only [hL.trdeg_eq_one, trdeg_eq_zero (R := L) (A := Ω L), add_zero] using
          (trdeg_add_eq k L (A := Ω L)).symm
  · let : IsAlgClosed (Kbar k L) := IsAlgClosure.isAlgClosed k
    intro x hx
    exact hx.isIntegral.mem_range_algebraMap_of_minpoly_splits (IsAlgClosed.splits _)

/-- The extension of a finite Galois cover by the geometric constants is still finite
Galois, as used in Corollary 9.4 (`cor:full`). -/
theorem finite_galois_of_geometric_compositum
    {k L : Type} [Field k] [Field L] [Algebra k L]
    (B : IntermediateField (Kbar k L) (Ω L))
    (hB : B.toSubfield = (algebraMap L (Ω L)).fieldRange ⊔ (Kbar k L).toSubfield)
    (M : IntermediateField L (Ω L)) [FiniteDimensional L M] [IsGalois L M] :
    let N := IntermediateField.adjoin B (M : Set (Ω L))
    FiniteDimensional B N ∧ IsGalois B N := by
  intro N
  have hL : (algebraMap L (Ω L)).fieldRange ≤ B.toSubfield := by
    rw [hB]
    exact le_sup_left
  let : Algebra L B :=
    ((algebraMap L (Ω L)).codRestrict B.toSubfield fun x ↦ hL ⟨x, rfl⟩).toAlgebra
  have : IsScalarTower L B (Ω L) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let f : M →ₐ[L] N := IntermediateField.inclusion
    (F := N.restrictScalars L) (IntermediateField.subset_adjoin B (M : Set (Ω L)))
  obtain ⟨p, hpSep, hp⟩ := IsGalois.is_separable_splitting_field L M
  obtain ⟨hpSplits, hpAdjoin⟩ := IntermediateField.isSplittingField_iff.mp hp
  let q := p.map (algebraMap L B)
  have : q.IsSplittingField B N := IntermediateField.isSplittingField_iff.mpr ⟨by
    change ((p.map (algebraMap L B)).map (algebraMap B N)).Splits
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq L B N]
    exact hpSplits.of_algHom f, by
    have hRoots : q.rootSet (Ω L) = p.rootSet (Ω L) := by simp [q]
    change IntermediateField.adjoin B (M : Set (Ω L)) = _
    rw [hRoots, hpAdjoin, IntermediateField.adjoin_adjoin_right]⟩
  exact ⟨Polynomial.IsSplittingField.finiteDimensional N q,
    IsGalois.of_separable_splitting_field (p := q) hpSep.map⟩

open _root_.ValuationSubring
open scoped Pointwise

/-- A valuation subring prolongs to any field extension. A local factorization of its
inclusion into the extension preserves the nonunits, which gives exact contraction. -/
theorem exists_prolongation {E T : Type*} [Field E] [Field T] [Algebra E T]
    (V : ValuationSubring E) :
    ∃ W : ValuationSubring T, W.comap (algebraMap E T) = V := by
  let f := (algebraMap E T).comp V.subtype
  obtain ⟨W, hWV, hlocal⟩ := IsLocalRing.exists_factor_valuationRing f
  refine ⟨W, ?_⟩
  ext x
  rw [mem_comap]
  refine ⟨fun hx ↦ ?_, fun hx ↦ hWV ⟨x, hx⟩⟩
  by_contra hxV
  have hx0 : x ≠ 0 := fun h ↦ hxV (h ▸ V.zero_mem)
  let y : V := ⟨x⁻¹, (V.mem_or_inv_mem x).resolve_left hxV⟩
  have hu : IsUnit (f.codRestrict W.toSubring hWV y) := by
    refine isUnit_iff_exists_inv.mpr ⟨⟨algebraMap E T x, hx⟩, Subtype.ext ?_⟩
    change algebraMap E T x⁻¹ * algebraMap E T x = 1
    rw [← map_mul, inv_mul_cancel₀ hx0, map_one]
  have hy : IsUnit y := IsUnit.of_map _ y hu
  exact ((V.valuation_eq_one_iff y).mp hy).not_lt
    (V.inv_mem_nonunits_iff.mpr (.inr hxV))

/-- If every proper geometric valuation stabilizer in the algebraic closure fixes a
finite Galois subextension pointwise, then each proper geometric valuation of that
subextension has trivial stabilizer. This is the finite-cover step in draft Corollary
9.4 (`cor:full`). -/
theorem eq_one_of_valuation_stabilizer_of_closure {C B T : Type}
    [Field C] [Field B] [Field T] [Algebra C B] [Algebra C T] [Algebra B T]
    [IsScalarTower C B T] [CharZero C] [IsAlgClosure B T]
    (N : IntermediateField B T) [FiniteDimensional B N] [IsGalois B N]
    (h : ∀ W : ValuationSubring T, W ≠ ⊤ → (∀ c : C, algebraMap C T c ∈ W) →
      ∀ σ : Gal(T/B), σ • W = W → ∀ x ∈ N, σ x = x) :
    ∀ V : ValuationSubring N, V ≠ ⊤ → (∀ c : C, algebraMap C N c ∈ V) →
      ∀ g : Gal(N/B), g • V = V → g = 1 := by
  intro V hV hVC g hg
  obtain ⟨W, hW⟩ := exists_prolongation (T := T) V
  have hWproper : W ≠ ⊤ := by
    intro ht
    apply hV
    rw [← hW, ht]
    ext x
    simp
  have : IsScalarTower C N T := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hWC (c : C) : algebraMap C T c ∈ W := by
    rw [IsScalarTower.algebraMap_apply C N T, ← mem_comap, hW]
    exact hVC c
  let σ : Gal(T/B) := g.liftNormal T
  have hσ (x : N) : σ (algebraMap N T x) = algebraMap N T (g x) :=
    g.liftNormal_commutes T x
  have he : (σ⁻¹ • W).comap (algebraMap N T) = W.comap (algebraMap N T) := by
    ext x
    rw [mem_comap, mem_inv_pointwise_smul_iff, AlgEquiv.smul_def, hσ,
      ← mem_comap, hW]
    simpa only [hg, AlgEquiv.smul_def] using
      (smul_mem_pointwise_smul_iff (g := g) (x := x) (S := V))
  have : CharZero N := charZero_of_injective_algebraMap (algebraMap C N).injective
  have : IsAlgClosed T := IsAlgClosure.isAlgClosed B
  have : Algebra.IsAlgebraic N T := Algebra.IsAlgebraic.tower_top (K := B) N
  have : IsAlgClosure N T := ⟨inferInstance, inferInstance⟩
  obtain ⟨δ, hδ⟩ := exists_smul_eq_of_eq_comap W (σ⁻¹ • W) he.symm
  have hstab : (σ * δ.restrictScalars B) • W = W := by
    rw [mul_smul]
    change σ • (δ • W) = W
    rw [hδ, smul_inv_smul]
  refine AlgEquiv.ext fun x ↦ (algebraMap N T).injective ?_
  have hfix := h W hWproper hWC (σ * δ.restrictScalars B) hstab x x.property
  change σ (δ (algebraMap N T x)) = algebraMap N T x at hfix
  rw [δ.commutes, hσ] at hfix
  exact hfix

/-- A geometric stabilizer on the algebraic closure fixes the compositum of
the cover field with the algebraic constants in Corollary 9.4 (`cor:full`). -/
theorem geometric_stabilizer_fixes_compositum
    {k L : Type} [Field k] [Field L] [Algebra k L] [CharZero k]
    (hL : IsCurveFunctionField k L)
    (B : IntermediateField (Kbar k L) (Ω L))
    (hB : B.toSubfield = (algebraMap L (Ω L)).fieldRange ⊔ (Kbar k L).toSubfield)
    (M : IntermediateField L (Ω L))
    (hfix : ∀ g ∈ inertiaSet k L, ∀ x ∈ M, g x = x)
    (W : ValuationSubring (Ω L)) (hw : W ≠ ⊤)
    (hc : ∀ c : Kbar k L, algebraMap (Kbar k L) (Ω L) c ∈ W)
    (σ : Gal(Ω L / B)) (hσ : σ • W = W) :
    ∀ x ∈ IntermediateField.adjoin B (M : Set (Ω L)), σ x = x := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  let : WeilCurves.FunctionField.IsFunctionField k L := hL.isFunctionField
  have hproper : W.comap (algebraMap L (Ω L)) ≠ ⊤ := by
    intro ht
    apply hw
    refine eq_top_iff.mpr fun x _ ↦ ?_
    let f := (algebraMap L (Ω L)).codRestrict W.toSubring fun a ↦
      show a ∈ W.comap (algebraMap L (Ω L)) by rw [ht]; trivial
    have := IsIntegral.map_of_comp_eq f (RingHom.id (Ω L)) (RingHom.ext fun _ ↦ rfl)
      (Algebra.IsIntegral.isIntegral (R := L) x)
    exact LocalSubring.mem_of_isMax_of_isIntegral W.isMax_toLocalSubring this
  let Q : WeilCurves.FunctionField.Place k L :=
    ⟨W.comap (algebraMap L (Ω L)), hproper, fun a ↦ by
      change algebraMap L (Ω L) (algebraMap k L a) ∈ W
      rw [← IsScalarTower.algebraMap_apply k L (Ω L)]
      exact hc ⟨_, (Kbar k L).algebraMap_mem a⟩⟩
  have hQ : LiesOver k L W (Place.ofWC Q) := fun x ↦ Q.mem_iff_ord_nonneg (f := x)
  have he (x : Ω L) (hx : x ∈ B.toSubfield) : σ x = x := σ.commutes ⟨x, hx⟩
  rw [hB] at he
  let g : Gal(Ω L / L) :=
    { σ.toRingEquiv with
      commutes' := fun x ↦ he _ (le_sup_left (a := (algebraMap L (Ω L)).fieldRange)
        (b := (Kbar k L).toSubfield) ⟨x, rfl⟩) }
  have hg : res k L g = 1 := by
    apply AlgEquiv.ext
    intro x
    apply Subtype.ext
    rw [res_apply_coe]
    exact he _ (le_sup_right (a := (algebraMap L (Ω L)).fieldRange)
      (b := (Kbar k L).toSubfield) x.2)
  have hi := mem_inertiaSet_of_geometric_stabilizer hL hQ g hg hσ
  have hle : (IntermediateField.adjoin B (M : Set (Ω L))).toSubfield ≤
      σ.toRingHom.eqLocusField (RingHom.id _) := by
    rw [IntermediateField.adjoin_toSubfield]
    refine Subfield.closure_le.mpr (Set.union_subset ?_ (fun x hx ↦ hfix g hi x hx))
    rintro _ ⟨x, rfl⟩
    exact σ.commutes x
  exact fun x hx ↦ hle hx

/-- After adjoining the geometric constants, the elements of the original
curve field already generate the geometric function field. -/
theorem geometric_adjoin_eq {k L : Type} [Field k] [Field L] [Algebra k L]
    {E : Type} [Field E] [Algebra E (Ω L)]
    (hb : (algebraMap L (Ω L)).fieldRange =
      (algebraMap k (Ω L)).fieldRange ⊔ (algebraMap E (Ω L)).fieldRange) :
    (IntermediateField.adjoin (Kbar k L) (Set.range (algebraMap E (Ω L)))).toSubfield =
      (algebraMap L (Ω L)).fieldRange ⊔ (Kbar k L).toSubfield := by
  rw [IntermediateField.adjoin_toSubfield, hb]
  have hk : (algebraMap k (Ω L)).fieldRange ≤ (Kbar k L).toSubfield := by
    rintro _ ⟨x, rfl⟩
    exact (Kbar k L).algebraMap_mem x
  rw [sup_assoc, sup_eq_right.mpr (hk.trans le_sup_right), sup_comm]
  apply le_antisymm
  · refine Subfield.closure_le.mpr (Set.union_subset ?_ ?_)
    · rintro _ ⟨x, rfl⟩
      exact le_sup_left (a := (Kbar k L).toSubfield)
        (b := (algebraMap E (Ω L)).fieldRange) x.property
    · exact fun _ hx ↦ le_sup_right (a := (Kbar k L).toSubfield)
        (b := (algebraMap E (Ω L)).fieldRange) hx
  · exact sup_le (fun x hx ↦ Subfield.subset_closure (.inl ⟨⟨x, hx⟩, rfl⟩))
      (fun x hx ↦ Subfield.subset_closure (.inr hx))

/-- The algebraic closure of a subfield maps into every algebraically
closed overfield that contains that subfield. -/
theorem algebraicClosure_le_fieldRange {E S T : Type} [Field E] [Field S] [Field T]
    [Algebra E S] [Algebra E T] [IsAlgClosed S] (e : S →+* T)
    (he : e.comp (algebraMap E S) = algebraMap E T) :
    (algebraicClosure E T).toSubfield ≤ e.fieldRange := by
  let : Algebra S T := e.toAlgebra
  have : IsScalarTower E S T := IsScalarTower.of_algebraMap_eq' he.symm
  intro x hx
  have hs : IsAlgebraic S x := (mem_algebraicClosure_iff.mp
    (show x ∈ algebraicClosure E T from hx)).tower_top S
  have hroot : ((minpoly S x).map (algebraMap S T)).IsRoot x := by
    rw [Polynomial.IsRoot, Polynomial.eval_map_algebraMap]
    exact minpoly.aeval S _
  exact (IsAlgClosed.splits (minpoly S x)).mem_range_of_isRoot
    (minpoly.ne_zero hs.isIntegral) hroot

end SectionConjecture
