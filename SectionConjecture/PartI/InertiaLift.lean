import SectionConjecture.Curves.Hurwitz
import SectionConjecture.PartI.CurveRestriction
import SectionConjecture.PartI.GeometricRestriction

/-!
# Lifting inertia through extension of constants

For the pointed cover of Corollary 9.4 (`cor:full`), first lift a geometric automorphism
and prolong its place. The two prolongations agree on the compositum. Conjugacy over
that subfield gives a lift that stabilizes the prolongation and acts trivially on the
residue field. Compactness then extends the lifting result to the closed group generated
by all inertia groups.
-/

noncomputable section

namespace SectionConjecture

open Polynomial _root_.ValuationSubring
open scoped Pointwise Topology

/-- A point of a valuation ring can be given a denominator that is a unit at that point,
and whose numerator and denominator lie over the base valuation ring. -/
private theorem exists_denominator_over_valuationSubring
    {E M : Type*} [Field E] [Field M] [Algebra E M] [Algebra.IsAlgebraic E M] [IsAlgClosed M]
    (A : ValuationSubring E) (W : ValuationSubring M) (hW : W.comap (algebraMap E M) = A)
    {x : M} (hx : x ∈ W) :
    ∃ s : M, W.valuation s = 1 ∧ ∀ V : ValuationSubring M, A ≤ V.comap (algebraMap E M) →
      s ∈ V ∧ s * x ∈ V := by
  classical
  set v := W.valuation
  have hxv : v x ≤ 1 := (W.valuation_le_one_iff x).mpr hx
  set p := minpoly E x
  have hp0 : p ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral x)
  obtain ⟨j, hj, hjmax⟩ := p.support.exists_max_image
    (fun i => v (algebraMap E M (p.coeff i))) (Polynomial.nonempty_support_iff.mpr hp0)
  have haj : p.coeff j ≠ 0 := Polynomial.mem_support_iff.mp hj
  have hb : ∀ i, p.coeff i / p.coeff j ∈ A := by
    intro i
    rw [← hW, ValuationSubring.mem_comap, ← W.valuation_le_one_iff, map_div₀, map_div₀]
    by_cases hi : i ∈ p.support
    · exact div_le_one_of_le₀ (hjmax i hi) zero_le
    · rw [Polynomial.notMem_support_iff.mp hi]
      simp
  set g : Polynomial M := (Polynomial.C (p.coeff j)⁻¹ * p).map (algebraMap E M)
  have hgcoeff : ∀ i, g.coeff i = algebraMap E M (p.coeff i / p.coeff j) := fun i => by
    simp [g, Polynomial.coeff_map, Polynomial.coeff_C_mul, div_eq_inv_mul]
  have hg0 : g ≠ 0 := fun h => by
    have := hgcoeff j
    rw [h, Polynomial.coeff_zero, div_self haj, map_one] at this
    exact zero_ne_one this
  have hroot : x ∈ g.roots := by
    rw [Polynomial.mem_roots hg0, Polynomial.IsRoot, Polynomial.eval_map_algebraMap]
    simp [p]
  set roots := g.roots
  set a := g.leadingCoeff
  have hsplit := (IsAlgClosed.splits g).eq_prod_roots
  have hgauss : ∀ V : ValuationSubring M, A ≤ V.comap (algebraMap E M) →
      V.valuation a * (roots.map fun r => max 1 (V.valuation r)).prod = 1 := by
    intro V hV
    have h1 : IsGaussNorm V.valuation g 1 :=
      ⟨fun i => by rw [hgcoeff, V.valuation_le_one_iff]; exact hV (hb i),
        j, by rw [hgcoeff, div_self haj, map_one, map_one]⟩
    have h2 := isGaussNorm_C_mul_prod V.valuation a roots
    rw [← hsplit] at h2
    exact h2.unique h1
  have hbound : ∀ V : ValuationSubring M, A ≤ V.comap (algebraMap E M) →
      ∀ N R : Multiset M, N + R = roots → V.valuation a * (N.map V.valuation).prod ≤ 1 := by
    intro V hV N R hNR
    rw [← hgauss V hV, ← hNR, Multiset.map_add, Multiset.prod_add, ← mul_assoc]
    refine le_trans ?_ (le_mul_of_one_le_right' (Multiset.one_le_prod_of_one_le ?_))
    · exact mul_le_mul' le_rfl (Multiset.prod_map_le_prod_map _ _ fun r _ => le_max_right _ _)
    · intro y hy
      obtain ⟨r, _, rfl⟩ := Multiset.mem_map.mp hy
      exact le_max_left _ _
  set T := roots.filter fun r => 1 < v r
  obtain ⟨R, hR⟩ := Multiset.exists_cons_of_mem (s := roots.filter fun r => ¬ 1 < v r)
    (Multiset.mem_filter.mpr ⟨hroot, not_lt.mpr hxv⟩)
  refine ⟨a * T.prod, ?_, fun V hV => ⟨?_, ?_⟩⟩
  · have h := hgauss W hW.ge
    rw [← Multiset.filter_add_not (fun r => 1 < v r) roots, Multiset.map_add,
      Multiset.prod_add] at h
    have hT : (T.map fun r => max 1 (v r)) = T.map v :=
      Multiset.map_congr rfl fun r hr => max_eq_right (Multiset.mem_filter.mp hr).2.le
    have hT' : ((roots.filter fun r => ¬ 1 < v r).map fun r => max 1 (v r)).prod = 1 :=
      Multiset.prod_eq_one fun y hy => by
        obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hy
        exact max_eq_left (not_lt.mp (Multiset.mem_filter.mp hr).2)
    rw [hT, hT', mul_one] at h
    rw [map_mul, map_multiset_prod]
    exact h
  · rw [← V.valuation_le_one_iff, map_mul, map_multiset_prod]
    exact hbound V hV T _ (Multiset.filter_add_not (fun r ↦ 1 < v r) roots)
  · rw [← V.valuation_le_one_iff, map_mul, map_mul, map_multiset_prod, mul_assoc,
      mul_comm _ (V.valuation x), ← Multiset.prod_cons, ← Multiset.map_cons]
    refine hbound V hV (x ::ₘ T) R ?_
    rw [Multiset.cons_add, ← Multiset.add_cons, ← hR, Multiset.filter_add_not]

/-- A common denominator for all conjugates over the base valuation ring. The denominator
is a unit in the chosen prolongation, as needed to compare residue maps in Lemma 8.2. -/
theorem exists_denominator_for_conjugates
    {E M : Type*} [Field E] [Field M] [Algebra E M] [IsAlgClosure E M]
    (W : ValuationSubring M) {x : M} (hx : x ∈ W) :
    ∃ s : M, W.valuation s = 1 ∧ ∀ V : ValuationSubring M,
      V.comap (algebraMap E M) = W.comap (algebraMap E M) →
      ∀ σ : Gal(M / E), σ s ∈ V ∧ σ (s * x) ∈ V := by
  have : IsAlgClosed M := IsAlgClosure.isAlgClosed E
  obtain ⟨s, hs, h⟩ := exists_denominator_over_valuationSubring _ W
    (rfl : W.comap (algebraMap E M) = _) hx
  refine ⟨s, hs, fun V hV σ ↦ h (V.comap σ.toRingEquiv.toRingHom) ?_⟩
  intro a ha
  change σ (algebraMap E M a) ∈ V
  rw [σ.commutes]
  exact hV.ge ha

/-- `v(x) < 1` iff `x = 0` or `x⁻¹ ∉ V`. -/
private theorem valuation_lt_one_iff_inv_notMem {L : Type*} [Field L] (V : ValuationSubring L)
    (x : L) :
    V.valuation x < 1 ↔ x = 0 ∨ x⁻¹ ∉ V := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [← V.valuation_le_one_iff, map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).mpr hx)]
    simp [hx]

private theorem smul_valuation_lt_one_iff {L G : Type*} [Field L] [Group G] [MulSemiringAction G L]
    (g : G) (V : ValuationSubring L) (x : L) :
    (g • V : ValuationSubring L).valuation x < 1 ↔ V.valuation (g⁻¹ • x) < 1 := by
  rw [valuation_lt_one_iff_inv_notMem, valuation_lt_one_iff_inv_notMem,
    mem_pointwise_smul_iff_inv_smul_mem, smul_inv'', smul_eq_zero_iff_eq]

/-- The Galois group of an algebraic closure acts transitively on prolongations
of any fixed valuation ring of the base. -/
theorem exists_smul_eq_of_eq_comap {E M : Type*} [Field E] [CharZero E] [Field M]
    [Algebra E M] [IsAlgClosure E M] (W W' : ValuationSubring M)
    (hWW' : W.comap (algebraMap E M) = W'.comap (algebraMap E M)) :
    ∃ σ : Gal(M / E), σ • W = W' := by
  classical
  have : IsAlgClosed M := IsAlgClosure.isAlgClosed E
  let A := W.comap (algebraMap E M)
  have hW : W.comap (algebraMap E M) = A := rfl
  have hW' : W'.comap (algebraMap E M) = A := hWW'.symm
  let B : Subring M :=
    { carrier := {b | ∀ V : ValuationSubring M, A ≤ V.comap (algebraMap E M) → b ∈ V}
      zero_mem' := fun V _ ↦ V.zero_mem
      one_mem' := fun V _ ↦ V.one_mem
      add_mem' := fun ha hb V hV ↦ add_mem (ha V hV) (hb V hV)
      mul_mem' := fun ha hb V hV ↦ mul_mem (ha V hV) (hb V hV)
      neg_mem' := fun ha V hV ↦ neg_mem (ha V hV) }
  let j : A →+* B := ((algebraMap E M).comp A.subtype).codRestrict B
    (fun a V hV ↦ hV a.property)
  let : Algebra A B := j.toAlgebra
  have hcomap (σ : Gal(M / E)) (V : ValuationSubring M) :
      (σ • V).comap (algebraMap E M) = V.comap (algebraMap E M) := by
    ext a
    rw [ValuationSubring.mem_comap, ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem,
      AlgEquiv.smul_def, AlgEquiv.commutes, ValuationSubring.mem_comap]
  have hpres (σ : Gal(M / E)) (b : B) : σ b.val ∈ B := by
    intro V hV
    have hh := b.property (σ⁻¹ • V) (by rwa [hcomap])
    rwa [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, inv_inv, AlgEquiv.smul_def] at hh
  let : MulSemiringAction Gal(M / E) B :=
    { smul := fun σ b ↦ ⟨σ b.val, hpres σ b⟩
      one_smul := fun _ ↦ rfl
      mul_smul := fun _ _ _ ↦ rfl
      smul_zero := fun σ ↦ Subtype.ext (map_zero σ)
      smul_add := fun σ a b ↦ Subtype.ext (map_add σ a.val b.val)
      smul_one := fun σ ↦ Subtype.ext (map_one σ)
      smul_mul := fun σ a b ↦ Subtype.ext (map_mul σ a.val b.val) }
  have : SMulCommClass Gal(M / E) A B := ⟨fun σ a b ↦ Subtype.ext (by
    change σ (algebraMap E M a.val * b.val) = algebraMap E M a.val * σ b.val
    rw [map_mul, AlgEquiv.commutes])⟩
  let : TopologicalSpace B := ⊥
  have : DiscreteTopology B := ⟨rfl⟩
  have hlc (x : M) : IsLocallyConstant fun σ : Gal(M / E) ↦ σ x :=
    (IsLocallyConstant.iff_eventually_eq _).mpr
      (OAI.NumberTheory.Transcendence.eventually_krull_apply_eq (Algebra.IsAlgebraic.isAlgebraic x))
  have : ContinuousSMul Gal(M / E) B := ⟨continuous_prod_of_discrete_right.mpr fun b ↦
    (IsLocallyConstant.desc (fun σ : Gal(M / E) ↦ σ • b) Subtype.val
      (hlc b.val) Subtype.val_injective).continuous⟩
  have : Algebra.IsInvariant A B Gal(M / E) := ⟨fun b hb ↦ by
    have hfix : b.val ∈ (⊥ : IntermediateField E M) :=
      (InfiniteGalois.mem_bot_iff_fixed b.val).mpr fun σ ↦ congrArg Subtype.val (hb σ)
    obtain ⟨a, ha⟩ := IntermediateField.mem_bot.mp hfix
    have haA : a ∈ A := by
      change algebraMap E M a ∈ W
      rw [ha]
      exact b.property W hW.ge
    exact ⟨⟨a, haA⟩, Subtype.ext ha⟩⟩
  let Q (V : ValuationSubring M) (hV : A ≤ V.comap (algebraMap E M)) : Ideal B :=
    (IsLocalRing.maximalIdeal V).comap
      (Subring.inclusion (show B ≤ V.toSubring from fun _ hb ↦ hb V hV))
  have hQ (V : ValuationSubring M) (hV : A ≤ V.comap (algebraMap E M)) (b : B) :
      b ∈ Q V hV ↔ V.valuation b.val < 1 := V.valuation_lt_one_iff _
  have : (Q W hW.ge).IsPrime := Ideal.comap_isPrime _ _
  have : (Q W' hW'.ge).IsPrime := Ideal.comap_isPrime _ _
  have hunder : (Q W hW.ge).under A = (Q W' hW'.ge).under A := by
    ext a
    change algebraMap A B a ∈ Q W hW.ge ↔ algebraMap A B a ∈ Q W' hW'.ge
    rw [hQ W hW.ge, hQ W' hW'.ge, valuation_lt_one_iff_inv_notMem,
      valuation_lt_one_iff_inv_notMem]
    change (algebraMap E M a.val = 0 ∨ (algebraMap E M a.val)⁻¹ ∉ W) ↔
      (algebraMap E M a.val = 0 ∨ (algebraMap E M a.val)⁻¹ ∉ W')
    simp only [← map_inv₀, ← ValuationSubring.mem_comap, hW, hW']
  obtain ⟨σ, hσ⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite
    (G := Gal(M / E)) (Q W hW.ge) (Q W' hW'.ge) hunder
  have hQσ (b : B) : (σ • W).valuation b.val < 1 ↔ W'.valuation b.val < 1 := by
    rw [smul_valuation_lt_one_iff]
    have hb := hQ W' hW'.ge b
    rw [hσ, Ideal.mem_pointwise_smul_iff_inv_smul_mem, hQ W hW.ge] at hb
    exact hb
  have hσW : (σ • W).comap (algebraMap E M) = A := (hcomap σ W).trans hW
  have key (V V' : ValuationSubring M) (hV : V.comap (algebraMap E M) = A)
      (hV' : V'.comap (algebraMap E M) = A)
      (hc : ∀ b : B, V.valuation b.val < 1 ↔ V'.valuation b.val < 1) : V ≤ V' := by
    intro x hx
    obtain ⟨s, hs₁, hs⟩ := exists_denominator_over_valuationSubring A V hV hx
    have hsB : s ∈ B := fun U hU ↦ (hs U hU).1
    have hs₁' : V'.valuation s = 1 := by
      refine le_antisymm ((V'.valuation_le_one_iff _).mpr (hs V' hV'.ge).1) (not_lt.mp ?_)
      exact fun h ↦ ((hc ⟨s, hsB⟩).mpr h).ne hs₁
    have hsx := (V'.valuation_le_one_iff _).mpr (hs V' hV'.ge).2
    rwa [map_mul, hs₁', one_mul, V'.valuation_le_one_iff] at hsx
  exact ⟨σ, le_antisymm (key _ _ hσW hW' hQσ)
    (key _ _ hW' hσW fun b ↦ (hQσ b).symm)⟩

/-- Prolongations agreeing on a common subfield containing the function field
are conjugate by a Galois element fixing that subfield. -/
theorem exists_smul_eq_of_agree_on_subfield {L : Type} [Field L] [CharZero L]
    (C : Subfield (Ω L)) (hC : (algebraMap L (Ω L)).fieldRange ≤ C)
    (Z Z' : ValuationSubring (Ω L)) (hagree : ∀ x ∈ C, x ∈ Z ↔ x ∈ Z') :
    ∃ g : Gal(Ω L / L), (∀ x ∈ C, g x = x) ∧ g • Z = Z' := by
  let : Algebra L C :=
    ((algebraMap L (Ω L)).codRestrict C fun x ↦ hC ⟨x, rfl⟩).toAlgebra
  have : IsScalarTower L C (Ω L) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : CharZero C := charZero_of_injective_algebraMap (algebraMap L C).injective
  have : Algebra.IsAlgebraic C (Ω L) := Algebra.IsAlgebraic.tower_top (K := L) C
  have : IsAlgClosure C (Ω L) := ⟨inferInstance, inferInstance⟩
  have heq : Z.comap (algebraMap C (Ω L)) = Z'.comap (algebraMap C (Ω L)) := by
    ext x
    exact hagree x.val x.property
  obtain ⟨σ, hσ⟩ := exists_smul_eq_of_eq_comap Z Z' heq
  exact ⟨σ.restrictScalars L, fun x hx ↦ σ.commutes ⟨x, hx⟩, hσ⟩

end SectionConjecture

namespace SectionConjecture

open _root_.ValuationSubring IsLocalRing
open scoped IntermediateField Pointwise

/-- At a prolongation of any place of a curve, every residue class comes from the algebraic
constants. If a residue class were transcendental over the constants, its lift would
generate a subfield over which the valuation is trivial. The function field has
transcendence degree one, so this would make the whole valuation trivial. This gives
the residue comparison used in the base-change step of draft Corollary 9.4 (`cor:full`). -/
theorem exists_residue_eq_of_liesOver_curve {k L : Type} [Field k] [Field L] [Algebra k L]
    [CharZero k] (hL : IsCurveFunctionField k L) {P : Place k L} {Z : ValuationSubring (Ω L)}
    (hZ : LiesOver k L Z P) (z : Z) :
    ∃ c : Kbar k L, ∃ hc : (c : Ω L) ∈ Z, residue Z z = residue Z ⟨c, hc⟩ := by
  let C := Kbar k L
  let cZ : C →+* Z := C.val.toRingHom.codRestrict Z.toSubring (coe_mem_of_liesOver hZ)
  let : Algebra C Z := cZ.toAlgebra
  let : IsScalarTower C Z (Ω L) := .of_algebraMap_eq fun _ ↦ rfl
  let : Algebra C (ResidueField Z) := ((residue Z).comp cZ).toAlgebra
  let : IsScalarTower C Z (ResidueField Z) := .of_algebraMap_eq fun _ ↦ rfl
  have : IsAlgClosed C := IsAlgClosure.isAlgClosed k
  have htr : Algebra.trdeg C (Ω L) = 1 := by
    have h := trdeg_add_eq k C (A := Ω L)
    have h' := trdeg_add_eq k L (A := Ω L)
    rw [trdeg_eq_zero (R := L) (A := Ω L), hL.trdeg_eq_one, add_zero] at h'
    rw [trdeg_eq_zero (R := k) (A := C), zero_add, ← h'] at h
    exact h
  have hres : IsAlgebraic C (residue Z z) := by
    by_contra ht
    let f : Z →ₐ[C] Ω L := IsScalarTower.toAlgHom C Z (Ω L)
    let q : Z →ₐ[C] ResidueField Z := IsScalarTower.toAlgHom C Z (ResidueField Z)
    have htz : Transcendental C (z : Ω L) := fun hz ↦ ht
      (((isAlgebraic_algebraMap_iff (show Function.Injective f from Subtype.val_injective)).mp
        hz).algHom q)
    have hval (p : Polynomial C) :
        (Polynomial.aeval z p : Z).val = Polynomial.aeval (z : Ω L) p :=
      (Polynomial.aeval_algHom_apply f z p).symm
    have hpoly (p : Polynomial C) : Polynomial.aeval (z : Ω L) p ∈ Z := by
      rw [← hval p]
      exact (Polynomial.aeval z p : Z).property
    have hinv (p : Polynomial C) : (Polynomial.aeval (z : Ω L) p)⁻¹ ∈ Z := by
      by_cases hp : p = 0
      · rw [hp, map_zero, inv_zero]
        exact Z.zero_mem
      have hq : residue Z (Polynomial.aeval z p) ≠ 0 := by
        change q (Polynomial.aeval z p) ≠ 0
        rw [← Polynomial.aeval_algHom_apply]
        exact fun h0 ↦ hp ((map_eq_zero_iff _ (transcendental_iff_injective.mp ht)).mp h0)
      have hu : IsUnit (Polynomial.aeval z p : Z) :=
        (inferInstance : IsLocalHom (residue Z)).map_nonunit _ (isUnit_iff_ne_zero.mpr hq)
      obtain ⟨w, hw⟩ := isUnit_iff_exists_inv.mp hu
      have hw' : Polynomial.aeval (z : Ω L) p * (w : Ω L) = 1 := by
        rw [← hval p]
        exact congrArg Subtype.val hw
      rw [← eq_inv_of_mul_eq_one_right hw']
      exact w.property
    have hfield : ∀ x ∈ C⟮(z : Ω L)⟯, x ∈ Z := by
      intro x hx
      obtain ⟨p, q, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff C x).mp hx
      rw [div_eq_mul_inv]
      exact mul_mem (hpoly p) (hinv q)
    have halg : Algebra.IsAlgebraic C⟮(z : Ω L)⟯ (Ω L) := by
      have hb : IsTranscendenceBasis C (fun _ : Unit ↦ (z : Ω L)) :=
        (algebraicIndependent_unique_type_iff.mpr htz).isTranscendenceBasis_of_lift_trdeg_le_of_finite
          (by rw [htr]; simp)
      have := hb.isAlgebraic_field
      rwa [Set.range_const] at this
    have hall (x : Ω L) : x ∈ Z := by
      let g : C⟮(z : Ω L)⟯ →+* Z :=
        (algebraMap C⟮(z : Ω L)⟯ (Ω L)).codRestrict Z.toSubring fun x ↦ hfield x x.property
      have := IsIntegral.map_of_comp_eq g (RingHom.id (Ω L)) (RingHom.ext fun _ ↦ rfl)
        (halg.isAlgebraic x).isIntegral
      exact LocalSubring.mem_of_isMax_of_isIntegral Z.isMax_toLocalSubring this
    obtain ⟨x, hx0, hx⟩ := P.exists_ord_one_ne_zero
    rcases (hZ x⁻¹).mp (hall (algebraMap L (Ω L) x⁻¹)) with h0 | hnonneg
    · exact inv_ne_zero hx0 h0
    · rw [P.ord_inv hx0, hx] at hnonneg
      omega
  let p := minpoly C (residue Z z)
  have hp : (p.map (algebraMap C (ResidueField Z))).IsRoot (residue Z z) := by
    rw [Polynomial.IsRoot, Polynomial.eval_map_algebraMap]
    exact minpoly.aeval C _
  obtain ⟨c, hc⟩ :=
    (IsAlgClosed.splits p).mem_range_of_isRoot (minpoly.ne_zero hres.isIntegral) hp
  exact ⟨c, coe_mem_of_liesOver hZ c, hc.symm⟩

/-- A decomposition automorphism of a curve's geometric function field is in inertia
if it fixes the algebraic constants. This applies at arbitrary places in the
base-change step of draft Corollary 9.4 (`cor:full`). -/
theorem mem_inertiaSet_of_geometric_stabilizer {k L : Type} [Field k] [Field L] [Algebra k L]
    [CharZero k] (hL : IsCurveFunctionField k L) {P : Place k L} {Z : ValuationSubring (Ω L)}
    (hZ : LiesOver k L Z P) (g : Gal(Ω L / L)) (hg : res k L g = 1) (hstab : g • Z = Z) :
    g ∈ inertiaSet k L := by
  have hdec : g ∈ decompositionSubgroup L Z := MulAction.mem_stabilizer_iff.mpr hstab
  refine ⟨Z, P, hZ, ⟨g, hdec⟩, ?_, rfl⟩
  refine MonoidHom.mem_ker.mpr (RingEquiv.ext fun r ↦ ?_)
  obtain ⟨z, rfl⟩ := residue_surjective r
  obtain ⟨c, hc, hzc⟩ := exists_residue_eq_of_liesOver_curve hL hZ z
  change (⟨g, hdec⟩ : decompositionSubgroup L Z) • residue Z z = residue Z z
  rw [hzc, ← ResidueField.residue_smul]
  congr 1
  refine Subtype.ext ?_
  change g c = c
  rw [← res_apply_coe, hg]
  rfl

/-- The geometric stabilizer of a prolongation acts trivially on the maximal
unramified extension, as used in Corollary 9.4 (`cor:full`). -/
theorem mem_inertiaKernel_of_geometric_stabilizer {k L : Type} [Field k] [Field L] [Algebra k L]
    [CharZero k] (hL : IsCurveFunctionField k L) {P : Place k L} {Z : ValuationSubring (Ω L)}
    (hZ : LiesOver k L Z P) (g : Gal(Ω L / L)) (hg : res k L g = 1) (hstab : g • Z = Z) :
    g ∈ inertiaKernel k L := by
  exact Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure
    (mem_inertiaSet_of_geometric_stabilizer hL hZ g hg hstab))

end SectionConjecture

namespace SectionConjecture

open _root_.ValuationSubring IsLocalRing
open scoped Pointwise

/-- Conjugation of an inertia element transports the prolongation of the same place. -/
theorem inertiaSet_conj_mem {K F : Type} [Field K] [Field F] [Algebra K F]
    (γ : Gal(Ω F / F)) {σ : Gal(Ω F / F)} (hσ : σ ∈ inertiaSet K F) :
    γ * σ * γ⁻¹ ∈ inertiaSet K F := by
  obtain ⟨W, P, hW, τ, hτ, rfl⟩ := hσ
  let V := γ • W
  have hV : LiesOver K F V P := by
    intro x
    rw [show V = γ • W from rfl, mem_pointwise_smul_iff_inv_smul_mem,
      AlgEquiv.smul_def, AlgEquiv.commutes]
    exact hW x
  let τ' : decompositionSubgroup F V :=
    ⟨γ * τ.val * γ⁻¹, MulAction.mem_stabilizer_iff.mpr (by
      dsimp only [V]
      rw [mul_smul, inv_smul_smul, mul_smul, MulAction.mem_stabilizer_iff.mp τ.property])⟩
  refine ⟨V, P, hV, τ', MonoidHom.mem_ker.mpr (RingEquiv.ext fun r ↦ ?_), rfl⟩
  obtain ⟨a, rfl⟩ := residue_surjective r
  change τ' • residue V a = residue V a
  rw [← ResidueField.residue_smul, ← sub_eq_zero, ← map_sub,
    residue_eq_zero_iff, ← coe_mem_nonunits_iff]
  let b : W := ⟨γ⁻¹ • (a : Ω F), mem_pointwise_smul_iff_inv_smul_mem.mp a.property⟩
  have hb : ((τ • b - b : W) : Ω F) ∈ W.nonunits := by
    rw [coe_mem_nonunits_iff, ← residue_eq_zero_iff, map_sub, sub_eq_zero,
      ResidueField.residue_smul]
    exact congrArg (fun f ↦ f (residue W b)) (MonoidHom.mem_ker.mp hτ)
  have hd : ((τ' • a - a : V) : Ω F) = γ • ((τ • b - b : W) : Ω F) := by
    change (γ * τ.val * γ⁻¹) • (a : Ω F) - (a : Ω F) =
      γ • (τ.val • (γ⁻¹ • (a : Ω F)) - γ⁻¹ • (a : Ω F))
    rw [smul_sub, smul_inv_smul, mul_smul, mul_smul]
  rw [hd, mem_nonunits_iff_or, ← smul_inv'', smul_mem_pointwise_smul_iff,
    AlgEquiv.smul_def, map_eq_zero_iff γ γ.injective]
  rw [mem_nonunits_iff_or] at hb
  exact hb

/-- In the local cover comparison of draft Corollary 9.4 (`cor:full`), lifting the
individual inertia elements to the local inertia kernel lifts the entire kernel.
The image is closed by compactness, and the set of inertia elements is invariant
under conjugation. -/
theorem inertiaKernel_le_map_of_inertiaSet_subset_map {K F k L : Type}
    [Field K] [Field F] [Algebra K F] [Field k] [Field L] [Algebra k L] [CharZero L]
    (j : Gal(Ω L / L) →* Gal(Ω F / F)) (hc : Continuous j)
    (h : inertiaSet K F ⊆ ((inertiaKernel k L).map j : Set Gal(Ω F / F))) :
    inertiaKernel K F ≤ (inertiaKernel k L).map j := by
  let : T2Space Gal(Ω F / F) := krullTopology_t2
  have hclosed : IsClosed ((inertiaKernel k L).map j : Set Gal(Ω F / F)) :=
    ((Subgroup.isClosed_topologicalClosure _).isCompact.image hc).isClosed
  refine Subgroup.topologicalClosure_minimal _ ?_ hclosed
  rw [Subgroup.normalClosure, Subgroup.closure_le]
  intro x hx
  obtain ⟨σ, hσ, hconj⟩ := Group.mem_conjugatesOfSet_iff.mp hx
  obtain ⟨γ, rfl⟩ := isConj_iff.mp hconj
  exact h (inertiaSet_conj_mem γ hσ)

end SectionConjecture

namespace SectionConjecture

open _root_.ValuationSubring
open scoped Pointwise

variable {K F k L : Type} [Field K] [Field F] [Algebra K F] [Field k] [Field L] [Algebra k L]

/-- At a place above the original curve, lift a geometric automorphism stabilizing the
place to one stabilizing its prolongation. The two prolongations agree on the compositum
by uniqueness. Conjugate over the compositum to obtain equality on the algebraic closure.
This is the inertia lifting step for Corollary 9.4 (`cor:full`). -/
theorem exists_geometric_inertia_lift [CharZero K] [CharZero k]
    (hF : IsCurveFunctionField K F) (hL : IsCurveFunctionField k L)
    (e : Ω F →+* Ω L) (hconst : ∀ x : Kbar K F, e x ∈ Kbar k L)
    (he : (algebraMap F (Ω F)).fieldRange.map e ≤ (algebraMap L (Ω L)).fieldRange)
    (hC : (algebraMap L (Ω L)).fieldRange ≤ e.fieldRange ⊔ (Kbar k L).toSubfield)
    (htr : Algebra.trdeg (Kbar K F) (Ω F) = 1) (hz : ∃ z, Transcendental (Kbar k L) (e z))
    (j : Gal(Ω L / L) →* Gal(Ω F / F)) (hj : ∀ σ x, e (j σ x) = σ (e x))
    {P : Place K F} {W : ValuationSubring (Ω F)} (hW : LiesOver K F W P)
    (σ : Gal(Ω L / L)) (hσ : res k L σ = 1) (hst : j σ • W = W) :
    j σ ∈ (inertiaKernel k L).map j := by
  let : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  let : IsAlgClosed (Kbar K F) := IsAlgClosure.isAlgClosed K
  let i : Kbar K F →+* Kbar k L :=
    (e.comp (algebraMap (Kbar K F) (Ω F))).codRestrict (Kbar k L) hconst
  have hi : (algebraMap (Kbar k L) (Ω L)).comp i =
      e.comp (algebraMap (Kbar K F) (Ω F)) := RingHom.ext fun _ ↦ rfl
  have hres : ∀ x ∈ W, ∃ a : Kbar K F,
      W.valuation (x - algebraMap (Kbar K F) (Ω F) a) < 1 := by
    intro x hx
    obtain ⟨c, hc, h⟩ := exists_residue_eq_of_liesOver_curve hF hW ⟨x, hx⟩
    refine ⟨c, (W.valuation_lt_one_iff (⟨x, hx⟩ - ⟨c, hc⟩)).mp ?_⟩
    rw [← IsLocalRing.residue_eq_zero_iff, map_sub, sub_eq_zero]
    exact h
  obtain ⟨z, hz⟩ := hz
  obtain ⟨Z, hZe, hZk⟩ := GeometricBaseChange.exists_valuationSubring_comap_eq
    i e hi htr hz W (coe_mem_of_liesOver hW)
  have hk' (c : Kbar k L) : (c : Ω L) ∈ σ⁻¹ • Z := by
    rw [mem_inv_pointwise_smul_iff, AlgEquiv.smul_def, ← res_apply_coe k L σ c]
    exact hZk _
  have hrestr (y : Ω F) : e y ∈ σ⁻¹ • Z ↔ y ∈ W := by
    rw [mem_inv_pointwise_smul_iff, AlgEquiv.smul_def, ← hj σ y,
      ← ValuationSubring.mem_comap, hZe]
    simpa only [hst, AlgEquiv.smul_def] using
      (smul_mem_pointwise_smul_iff (g := j σ) (x := y) (S := W))
  let C := e.fieldRange ⊔ (Kbar k L).toSubfield
  have hagree (x : Ω L) (hx : x ∈ C) : x ∈ Z ↔ x ∈ σ⁻¹ • Z := by
    refine GeometricBaseChange.mem_iff_mem_of_mem_sup (C := ⊤) (W := W) i hi
      (fun _ ↦ trivial) hres hZk hk' (fun y _ ↦ by rw [← ValuationSubring.mem_comap, hZe])
      (fun y _ ↦ hrestr y) ?_
    have hle : C ≤ (⊤ : Subfield (Ω F)).map e ⊔ (algebraMap (Kbar k L) (Ω L)).fieldRange := by
      refine sup_le (le_sup_of_le_left ?_) (le_sup_of_le_right ?_)
      · rintro _ ⟨y, rfl⟩
        exact Subfield.mem_map.mpr ⟨y, trivial, rfl⟩
      · exact fun y hy ↦ ⟨⟨y, hy⟩, rfl⟩
    exact hle hx
  obtain ⟨g, hg, hgZ⟩ := exists_smul_eq_of_agree_on_subfield C hC Z (σ⁻¹ • Z) hagree
  have hgj : j g = 1 := by
    refine AlgEquiv.ext fun y ↦ e.injective ?_
    rw [hj, hg _ ((show e.fieldRange ≤ C from le_sup_left) ⟨y, rfl⟩)]
    rfl
  have hgr : res k L g = 1 := by
    refine AlgEquiv.ext fun c ↦ Subtype.ext ?_
    rw [res_apply_coe, hg _ ((show (Kbar k L).toSubfield ≤ C from le_sup_right) c.2)]
    rfl
  have hproper : Z.comap (algebraMap L (Ω L)) ≠ ⊤ := by
    obtain ⟨u, hu0, hu⟩ := P.exists_ord_one_ne_zero
    have huW : algebraMap F (Ω F) u⁻¹ ∉ W := by
      rw [hW, P.ord_inv hu0, hu]
      rintro (h | h)
      · exact inv_ne_zero hu0 h
      · omega
    obtain ⟨x, hx⟩ := RingHom.mem_fieldRange.mp (he (Subfield.mem_map.mpr
      ⟨_, RingHom.mem_fieldRange_self _ u⁻¹, rfl⟩))
    intro ht
    have hmem : x ∈ Z.comap (algebraMap L (Ω L)) := by rw [ht]; trivial
    rw [ValuationSubring.mem_comap, hx, ← ValuationSubring.mem_comap, hZe] at hmem
    exact huW hmem
  let : WeilCurves.FunctionField.IsFunctionField k L := hL.isFunctionField
  let Q : WeilCurves.FunctionField.Place k L :=
    ⟨Z.comap (algebraMap L (Ω L)), hproper, fun a ↦ by
      change algebraMap L (Ω L) (algebraMap k L a) ∈ Z
      rw [← IsScalarTower.algebraMap_apply k L (Ω L)]
      exact hZk ⟨_, (Kbar k L).algebraMap_mem a⟩⟩
  have hQ : LiesOver k L Z (Place.ofWC Q) := fun x ↦ Q.mem_iff_ord_nonneg (f := x)
  refine ⟨σ * g, ?_, by rw [map_mul, hgj, mul_one]⟩
  exact mem_inertiaKernel_of_geometric_stabilizer hL hQ (σ * g)
    (by rw [map_mul, hσ, hgr, one_mul]) (by rw [mul_smul, hgZ, smul_inv_smul])

end SectionConjecture

namespace SectionConjecture

open IntermediateField

/-- To check the descent of the maximal unramified extension in Corollary 9.4
(`cor:full`), it suffices to descend finite Galois covers on which each inertia
group acts trivially. Take the normal closure of a simple extension inside the
fixed field of the closed normal subgroup generated by inertia. -/
theorem fixedField_inertiaKernel_le_of_finite_galois {k L : Type} [Field k] [Field L]
    [Algebra k L] [CharZero L] (C : Subfield (Ω L))
    (h : ∀ M : IntermediateField L (Ω L), FiniteDimensional L M → IsGalois L M →
      (∀ g ∈ inertiaSet k L, ∀ x ∈ M, g x = x) → M.toSubfield ≤ C) :
    (fixedField (inertiaKernel k L)).toSubfield ≤ C := by
  intro x hx
  let E := adjoin L ({x} : Set (Ω L))
  have : FiniteDimensional L E := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  let M := normalClosure L E (Ω L)
  have hM : M ≤ fixedField (inertiaKernel k L) := by
    refine normalClosure_le_iff_of_normal.mpr (adjoin_le_iff.mpr ?_)
    exact Set.singleton_subset_iff.mpr hx
  have hfix (g) (hg : g ∈ inertiaSet k L) (y) (hy : y ∈ M) : g y = y :=
    (mem_fixedField_iff _ _).mp (hM hy) g
      (Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure hg))
  exact h M (by infer_instance) (by infer_instance) hfix
    (le_normalClosure E (subset_adjoin L _ (Set.mem_singleton x)))

end SectionConjecture
