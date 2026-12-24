import SectionConjecture.PartI.IntegralLocal

/-!
# Fields of definition and compatible local embeddings

A finite set of coefficients suffices to define a geometric graph.
Pass to a common Galois field for finitely many sets. Compare its
completions with embeddings of the algebraic constants in both directions,
allowing nonsplit places for the witnesses of inequality.
-/

namespace SectionConjecture.PartI

open Filter IsDedekindDomain Topology
open OAI.NumberTheory.Transcendence.Arith.Local (Qpbar integers mem_integers)
open scoped _root_.NumberField

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

/-- Two embeddings of a normal extension into a common field have the same image. -/
private theorem exists_eq_of_normal {k M N : Type*} [Field k] [Field M] [Field N]
    [Algebra k M] [Algebra k N] [Normal k M] (i j : M →ₐ[k] N) (x : M) :
    ∃ t, i t = j x := by
  let : Normal k j.fieldRange := j.equivFieldRange.transfer_normal.mp inferInstance
  let g := i.comp j.equivFieldRange.symm.toAlgHom
  have hj : j x ∈ g.fieldRange := by
    rw [AlgHom.fieldRange_of_normal]
    exact ⟨x, rfl⟩
  obtain ⟨y, hy⟩ := hj
  exact ⟨j.equivFieldRange.symm y, hy⟩

section Comparison

variable {K F : Type} [Field K] [NumberField K] [Field F] [Algebra K F]
variable {L : Type} [Field L] [NumberField L]

/-- At the place `w`, the embedding of the geometric constants agrees on
the common field of definition with an integral local comparison. This
is the compatibility used for the marked tests in draft §8. -/
def CompatibleLocalEmbedding (i : L →+* Kbar K F) (p : Nat.Primes)
    (w : HeightOneSpectrum (𝓞 L)) (e : Kbar K F →+* Qpbar p) : Prop :=
  ∃ β : AlgebraicClosure (SAV.Place.finite w).Completion →+* Qpbar p,
    IsIntegralLocalEmbedding w β ∧ ∀ t : L, e (i t) =
      β (algebraMap (SAV.Place.finite w).Completion _
        (algebraMap L (SAV.Place.finite w).Completion t))

/-- The embedding of the common Galois field at a split place extends to a
compatible split embedding of all the geometric constants, as required
in draft §8 for a simultaneous tuple. -/
theorem exists_split_compatibleLocalEmbedding [IsGalois ℚ L]
    (ι : K →+* L) (i : L →+* Kbar K F)
    (hi : ∀ a : K, i (ι a) = algebraMap K (Kbar K F) a)
    (p : Nat.Primes) (w : HeightOneSpectrum (𝓞 L))
    (hw : ‖(p.val : (SAV.Place.finite w).Completion)‖ < 1)
    (χ : (SAV.Place.finite w).Completion ≃+* ℚ_[p.val]) :
    ∃ e : Kbar K F →+* Qpbar p, SplitsConjugates p e ∧ CompatibleLocalEmbedding i p w e := by
  obtain ⟨β, hβ⟩ := exists_integralLocalEmbedding w hw
  let V := (SAV.Place.finite w).Completion
  let k := β.comp ((algebraMap V (AlgebraicClosure V)).comp (algebraMap L V))
  have : CharZero (Kbar K F) := charZero_of_injective_algebraMap (algebraMap K _).injective
  have : Algebra.IsAlgebraic ℚ (Kbar K F) := Algebra.IsAlgebraic.trans ℚ K (Kbar K F)
  let : Algebra L (Kbar K F) := i.toAlgebra
  let : Algebra L (Qpbar p) := k.toAlgebra
  have : IsScalarTower ℚ L (Kbar K F) := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  have : Algebra.IsAlgebraic L (Kbar K F) := Algebra.IsAlgebraic.tower_top (K := ℚ) L
  let e : Kbar K F →ₐ[L] Qpbar p := IsAlgClosed.lift
  have he (t : L) : e (i t) = k t := e.commutes t
  refine ⟨e.toRingHom, ?_, ⟨β, hβ, he⟩⟩
  let u := χ.toRingHom.comp (algebraMap L V)
  let j := (algebraMap ℚ_[p.val] (Qpbar p)).comp u
  intro τ a
  obtain ⟨s, hs⟩ := exists_eq_of_normal i.toRatAlgHom (τ.toRingHom.comp i).toRatAlgHom (ι a)
  have hσ : i s = τ (algebraMap K (Kbar K F) a) := by
    change i s = τ (i (ι a)) at hs
    rwa [hi a] at hs
  obtain ⟨t, ht⟩ := exists_eq_of_normal j.toRatAlgHom k.toRatAlgHom s
  refine ⟨u t, ?_⟩
  change e (τ (algebraMap K (Kbar K F) a)) = j t
  rw [← hσ, he]
  exact ht.symm

/-- The common field of definition in draft §8 can be chosen as a finite Galois
subfield of the geometric constants that contains the original constants and
any prescribed finite set of coefficients. Its inclusion extends the given
inclusion of the original constants. -/
theorem exists_common_galois_field (S : Set (Kbar K F)) (hS : S.Finite) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsGalois ℚ L)
      (ι : K →+* L) (i : L →+* Kbar K F),
      (∀ a : K, i (ι a) = algebraMap K (Kbar K F) a) ∧ ∀ x ∈ S, ∃ t : L, i t = x := by
  have : CharZero (Kbar K F) := charZero_of_injective_algebraMap (algebraMap K _).injective
  have : IsAlgClosed (Kbar K F) := IsAlgClosure.isAlgClosed K
  have : Algebra.IsAlgebraic ℚ (Kbar K F) := Algebra.IsAlgebraic.trans ℚ K (Kbar K F)
  have : IsAlgClosure ℚ (Kbar K F) := ⟨inferInstance, inferInstance⟩
  let j := (algebraMap K (Kbar K F)).toRatAlgHom
  let A := j.fieldRange
  have : FiniteDimensional ℚ A := j.toLinearMap.finiteDimensional_range
  let B := IntermediateField.adjoin ℚ S
  have : Finite S := hS.to_subtype
  have : FiniteDimensional ℚ B := IntermediateField.finiteDimensional_adjoin
    fun x _ ↦ (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).isIntegral
  let E := A ⊔ B
  have : FiniteDimensional ℚ E := IntermediateField.finiteDimensional_sup A B
  let L := IntermediateField.normalClosure ℚ E (Kbar K F)
  have : FiniteDimensional ℚ L :=
    inferInstanceAs (FiniteDimensional ℚ (IntermediateField.normalClosure ℚ E (Kbar K F)))
  have : IsGalois ℚ L := IsGalois.normalClosure ℚ E (Kbar K F)
  have hEL : E ≤ L := IntermediateField.le_normalClosure E
  have hK (a : K) : algebraMap K (Kbar K F) a ∈ L :=
    hEL ((le_sup_left : A ≤ E) ⟨a, rfl⟩)
  let ι := (algebraMap K (Kbar K F)).codRestrict L.toSubring hK
  refine ⟨L, inferInstance, NumberField.mk, inferInstance, ι, L.val.toRingHom,
    fun _ ↦ rfl, fun x hx ↦ ?_⟩
  exact ⟨⟨x, hEL ((le_sup_right : B ≤ E) (IntermediateField.subset_adjoin ℚ S hx))⟩, rfl⟩

end Comparison

/-- The residue characteristic is topologically nilpotent in the `p`-adic closure. -/
theorem norm_natCast_lt_one_qpbar (p : ℕ) [Fact p.Prime] : ‖(p : Qpbar p)‖ < 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] (Qpbar p)), norm_algebraMap']
  exact Padic.norm_p_lt_one

/-- An integral local comparison exists only at a place above `p` (draft §8). -/
theorem norm_natCast_lt_one_of_isIntegralLocalEmbedding {K : Type} [Field K]
    [NumberField K] {p : ℕ} [Fact p.Prime]
    {w : HeightOneSpectrum (𝓞 K)}
    {β : AlgebraicClosure (SAV.Place.finite w).Completion →+* Qpbar p}
    (hβ : IsIntegralLocalEmbedding w β) : ‖(p : (SAV.Place.finite w).Completion)‖ < 1 := by
  let V := (SAV.Place.finite w).Completion
  by_contra! h
  have hle : ‖(p : w.adicCompletion K)⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ h
  have hpinv : (p : w.adicCompletion K)⁻¹ ∈ w.adicCompletionIntegers K :=
    Valued.toNormedField.norm_le_one_iff.mp hle
  let m := β.comp (algebraMap V (AlgebraicClosure V))
  have hbound : ‖m ((p : V)⁻¹)‖ ≤ 1 := mem_integers.mp (hβ _ hpinv)
  rw [map_inv₀, map_natCast, norm_inv] at hbound
  have hp₀ : 0 < ‖(p : Qpbar p)‖ :=
    norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  exact (not_lt_of_ge hbound) ((one_lt_inv₀ hp₀).mpr (norm_natCast_lt_one_qpbar p))

/-- An algebraic p-adic embedding of a number field extends to an integral
local comparison at a finite place above the same prime. The extension to
the completion takes values in a finite-dimensional subspace of the
p-adic algebraic closure inside the complete field. -/
theorem exists_integralLocalEmbedding_of_padicAlgebraicEmbedding
    {L : Type} [Field L] [NumberField L] (p : Nat.Primes) (f : L →+* Qpbar p) :
    ∃ (w : HeightOneSpectrum (𝓞 L))
      (β : AlgebraicClosure (SAV.Place.finite w).Completion →+* Qpbar p),
      ‖(p.val : (SAV.Place.finite w).Completion)‖ < 1 ∧ IsIntegralLocalEmbedding w β ∧
        ∀ a : L, β (algebraMap (SAV.Place.finite w).Completion _
          (algebraMap L (SAV.Place.finite w).Completion a)) = f a := by
  let I := IsScalarTower.toAlgHom ℚ_[p.val] (Qpbar p) (PadicComplex p.val)
  let i := I.toRingHom
  let j := i.comp f
  obtain ⟨v, g, hg, hf⟩ := SAV.exists_place_cp j
  have hpCp : ‖(p.val : PadicComplex p.val)‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p.val] (PadicComplex p.val)), norm_algebraMap']
    exact Padic.norm_p_lt_one
  cases v with
  | infinite v =>
    have hp : 1 < ‖(p.val : (SAV.Place.infinite v).Completion)‖ := by
      rw [← map_natCast (algebraMap L (SAV.Place.infinite v).Completion),
        SAV.Place.norm_map_infinite, v.map_natCast]
      exact_mod_cast p.property.one_lt
    have hp' : ‖((p.val : (SAV.Place.infinite v).Completion)⁻¹)‖ < 1 := by
      rw [norm_inv]
      exact inv_lt_one_of_one_lt₀ hp
    have hc : ‖((p.val : PadicComplex p.val)⁻¹)‖ < 1 := by
      apply tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.mp
      simpa only [Function.comp_def, map_pow, map_inv₀, map_natCast, map_zero] using
        (hg.tendsto 0).comp (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hp')
    have hp₀ : 0 < ‖(p.val : PadicComplex p.val)‖ :=
      norm_pos_iff.mpr (Nat.cast_ne_zero.mpr p.property.ne_zero)
    rw [norm_inv] at hc
    exact False.elim ((not_lt_of_gt ((one_lt_inv₀ hp₀).mpr hpCp)) hc)
  | finite w =>
    let V := (SAV.Place.finite w).Completion
    let b := Module.finBasis ℚ L
    let U := Submodule.span ℚ_[p.val] (Set.range fun s ↦ j (b s))
    have : FiniteDimensional ℚ_[p.val] U :=
      FiniteDimensional.span_of_finite ℚ_[p.val] (Set.finite_range _)
    have hclosed : IsClosed (U : Set (PadicComplex p.val)) := U.closed_of_finiteDimensional
    have hsub : U ≤ I.toLinearMap.range := Submodule.span_le.mpr (by
      rintro _ ⟨s, rfl⟩
      exact ⟨f (b s), rfl⟩)
    have hbase (a : L) : j a ∈ U := by
      have h : Submodule.span ℚ (Set.range b) ≤
          (U.restrictScalars ℚ).comap j.toRatAlgHom.toLinearMap :=
        Submodule.span_le.mpr (by
          rintro _ ⟨s, rfl⟩
          exact Submodule.subset_span ⟨s, rfl⟩)
      rw [b.span_eq] at h
      exact h (Submodule.mem_top (x := a))
    have hpre : Set.range (algebraMap L V) ⊆ g ⁻¹' (U : Set (PadicComplex p.val)) := by
      rintro _ ⟨a, rfl⟩
      change g (algebraMap L V a) ∈ U
      rw [hf a]
      exact hbase a
    have hmap (x : V) : g x ∈ Set.range i :=
      hsub (closure_minimal hpre (hclosed.preimage hg) (SAV.Place.denseRange_completionMap (.finite w) x))
    obtain ⟨χ, hχ⟩ := g.toRatAlgHom.factor_range i.toRatAlgHom hmap
    have hi : Isometry i := Isometry.of_dist_eq fun a b ↦ by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub]
      exact PadicComplex.norm_extends p.val (a - b)
    have hχc : Continuous χ := hi.isEmbedding.continuous_iff.mpr (by
      rw [show i ∘ χ = g from funext hχ]
      exact hg)
    obtain ⟨β, hβ, he⟩ := exists_integralLocalEmbedding_of_continuous w χ.toRingHom hχc
    have hw : ‖(p.val : V)‖ < 1 := norm_natCast_lt_one_of_isIntegralLocalEmbedding hβ

    refine ⟨w, β, hw, hβ, fun a ↦ ?_⟩
    rw [he]
    exact i.injective ((hχ (algebraMap L V a)).trans (hf a))

/-- A prescribed embedding of the geometric constants is compatible with
an integral comparison at the place of the common field it induces. -/
theorem exists_compatibleLocalEmbedding {K F : Type} [Field K] [NumberField K]
    [Field F] [Algebra K F] {L : Type} [Field L] [NumberField L]
    (i : L →+* Kbar K F) (p : Nat.Primes) (e : Kbar K F →+* Qpbar p) :
    ∃ w : HeightOneSpectrum (𝓞 L), ‖(p.val : (SAV.Place.finite w).Completion)‖ < 1 ∧
      CompatibleLocalEmbedding i p w e := by
  obtain ⟨w, β, hw, hβ, he⟩ := exists_integralLocalEmbedding_of_padicAlgebraicEmbedding p (e.comp i)
  exact ⟨w, hw, β, hβ, fun a ↦ (he a).symm⟩

variable {K F : Type} [Field K] [Field F] [Algebra K F]

/-- Finitely many elements of the geometric function field require only finitely
many algebraic constants. Any field containing these constants has those
elements in its compositum with the original function field. Draft §8,
Lemma 8.2 (`lem:graph`). -/
theorem exists_geomField_support (T : Finset (Ω F)) (hT : ∀ x ∈ T, x ∈ geomField K F) :
    ∃ S : Finset (Kbar K F), ∀ M : Subfield (Ω F), (∀ a ∈ S, (a : Ω F) ∈ M) →
      ∀ x ∈ T, x ∈ M ⊔ (algebraMap F (Ω F)).fieldRange := by
  classical
  let B := (algebraMap F (Ω F)).fieldRange
  let C (s : Finset (Kbar K F)) : Subfield (Ω F) :=
    Subfield.closure ((fun t : Kbar K F ↦ (t : Ω F)) '' (s : Set (Kbar K F))) ⊔ B
  have hCmono : Monotone C := by
    intro s t hst
    exact sup_le_sup_right (Subfield.closure_mono (Set.image_mono hst)) B
  have hdir : Directed (· ≤ ·) C := fun s t ↦
    ⟨s ∪ t, hCmono Finset.subset_union_left, hCmono Finset.subset_union_right⟩
  have hCeq : (⨆ s, C s) = geomField K F := by
    refine le_antisymm (iSup_le fun s ↦ ?_) (sup_le ?_ ?_)
    · have h : Subfield.closure ((fun t : Kbar K F ↦ (t : Ω F)) '' (s : Set (Kbar K F))) ≤
          (Kbar K F).toSubfield := Subfield.closure_le.mpr (by
            rintro _ ⟨t, _, rfl⟩
            exact t.property)
      exact sup_le (h.trans le_sup_left) le_sup_right
    · intro x hx
      let t : Kbar K F := ⟨x, hx⟩
      let s : Finset (Kbar K F) := {t}
      have ht : x ∈ Subfield.closure ((fun t : Kbar K F ↦ (t : Ω F)) '' (s : Set (Kbar K F))) :=
        Subfield.subset_closure ⟨t, Finset.mem_singleton_self t, rfl⟩
      exact (le_iSup C s) ((le_sup_left : _ ≤ C s) ht)
    · exact (le_sup_right : B ≤ C ∅).trans (le_iSup C ∅)
  have hfinite (x : T) : ∃ s, (x : Ω F) ∈ C s :=
    (Subfield.mem_iSup_of_directed hdir).mp (hCeq.symm ▸ hT x x.property)
  choose support hsupport using hfinite
  let s := Finset.univ.biUnion support
  have hs (x : T) : (x : Ω F) ∈ C s :=
    hCmono (Finset.subset_biUnion_of_mem support (Finset.mem_univ x)) (hsupport x)
  refine ⟨s, fun M hM x hx ↦ ?_⟩
  have hCs : C s ≤ M ⊔ B := by
    refine sup_le ((Subfield.closure_le.mpr ?_).trans le_sup_left) le_sup_right
    rintro _ ⟨a, ha, rfl⟩
    exact hM a ha
  exact hCs (hs ⟨x, hx⟩)

private theorem map_mem_compositum_of_generators (σ : RingAut (Ω F)) (M : Subfield (Ω F))
    (hK : ∀ a : K, σ (algebraMap K (Ω F) a) ∈ M) (hM : ∀ x ∈ M, σ x ∈ M)
    {s : Finset F} (hs : IntermediateField.adjoin K (s : Set F) = ⊤)
    (hsM : ∀ y ∈ s, σ (algebraMap F (Ω F) y) ∈ M ⊔ (algebraMap F (Ω F)).fieldRange)
    {x : Ω F} (hx : x ∈ M ⊔ (algebraMap F (Ω F)).fieldRange) :
    σ x ∈ M ⊔ (algebraMap F (Ω F)).fieldRange := by
  let B := (algebraMap F (Ω F)).fieldRange
  have hB : B ≤ (M ⊔ B).comap σ.toRingHom := by
    rintro _ ⟨a, rfl⟩
    have ha : a ∈ IntermediateField.adjoin K (s : Set F) := hs.symm ▸ IntermediateField.mem_top
    have hle : (IntermediateField.adjoin K (s : Set F)).toSubfield ≤
        ((M ⊔ B).comap σ.toRingHom).comap (algebraMap F (Ω F)) := by
      rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
      rintro y (⟨c, rfl⟩ | hy)
      · change σ (algebraMap F (Ω F) (algebraMap K F c)) ∈ M ⊔ B
        rw [← IsScalarTower.algebraMap_apply]
        exact (le_sup_left : M ≤ M ⊔ B) (hK c)
      · exact hsM y hy
    exact hle ha
  exact sup_le (fun y hy ↦ (le_sup_left : M ≤ M ⊔ B) (hM y hy)) hB hx

variable [NumberField K]

/-- A graph automorphism is defined over any normal field of constants
containing a suitable finite set. The set records the coefficients needed
by the automorphism and its inverse on generators of the original
function field. Draft §8, Lemma 8.2 (`lem:graph`). -/
theorem exists_graphField_support (hF : IsCurveFunctionField K F) (σ : RingAut (Ω F))
    (hσ : ∀ x, x ∈ geomField K F ↔ σ x ∈ geomField K F) :
    ∃ S : Set (Kbar K F), S.Finite ∧
      ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (i : L →+* Kbar K F),
        (∀ x ∈ S, ∃ t : L, i t = x) →
        let M := ((Kbar K F).val.toRingHom.comp i).fieldRange
        ∀ x : Ω F, x ∈ M ⊔ (algebraMap F (Ω F)).fieldRange ↔
          σ x ∈ M ⊔ (algebraMap F (Ω F)).fieldRange := by
  classical
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨s, hs⟩ := hF.fg
  let B := (algebraMap F (Ω F)).fieldRange
  let T := (s.image fun y ↦ σ (algebraMap F (Ω F) y)) ∪
    (s.image fun y ↦ σ.symm (algebraMap F (Ω F) y))
  have hBgeom (y : F) : algebraMap F (Ω F) y ∈ geomField K F :=
    (le_sup_right : B ≤ geomField K F) ⟨y, rfl⟩
  have hT : ∀ x ∈ T, x ∈ geomField K F := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
      exact (hσ _).mp (hBgeom y)
    · obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
      apply (hσ _).mpr
      rw [RingEquiv.apply_symm_apply]
      exact hBgeom y
  obtain ⟨S, hS⟩ := exists_geomField_support T hT
  let b := Module.finBasis ℚ K
  let A := Finset.univ.image (fun j ↦ algebraMap K (Kbar K F) (b j))
  refine ⟨↑(S ∪ A), (S ∪ A).finite_toSet, fun L _ _ _ i hcov ↦ ?_⟩
  let j := (Kbar K F).val.toRingHom.comp i
  let M := j.fieldRange
  have hM (x : Kbar K F) (hx : x ∈ S ∪ A) : (x : Ω F) ∈ M := by
    obtain ⟨t, ht⟩ := hcov x hx
    exact ⟨t, congrArg (fun z : Kbar K F ↦ (z : Ω F)) ht⟩
  have hK (a : K) : algebraMap K (Ω F) a ∈ M := by
    rw [← b.sum_repr a, map_sum]
    refine sum_mem fun n _ ↦ ?_
    rw [Rat.smul_def, map_mul, map_ratCast]
    refine mul_mem (SubfieldClass.ratCast_mem M _) ?_
    have h := hM (algebraMap K (Kbar K F) (b n))
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    change algebraMap (Kbar K F) (Ω F) (algebraMap K (Kbar K F) (b n)) ∈ M at h
    rwa [← IsScalarTower.algebraMap_apply] at h
  have hMstable (ρ : RingAut (Ω F)) (x : Ω F) (hx : x ∈ M) : ρ x ∈ M := by
    obtain ⟨t, rfl⟩ := hx
    exact exists_eq_of_normal j.toRatAlgHom (ρ.toRingHom.comp j).toRatAlgHom t
  have hT' (x : Ω F) (hx : x ∈ T) : x ∈ M ⊔ B :=
    hS M (fun a ha ↦ hM a (Finset.mem_union_left _ ha)) x hx
  have hstable (ρ : RingAut (Ω F))
      (hρ : ∀ y ∈ s, ρ (algebraMap F (Ω F) y) ∈ M ⊔ B)
      {x : Ω F} (hx : x ∈ M ⊔ B) : ρ x ∈ M ⊔ B :=
    map_mem_compositum_of_generators ρ M
      (fun a ↦ hMstable ρ _ (hK a)) (hMstable ρ) hs hρ hx
  change ∀ x : Ω F, x ∈ M ⊔ B ↔ σ x ∈ M ⊔ B
  intro x
  refine ⟨hstable σ (fun y hy ↦ hT' _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hy))),
    fun hx ↦ ?_⟩
  have h := hstable σ.symm
    (fun y hy ↦ hT' _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hy))) hx
  rwa [RingEquiv.symm_apply_apply] at h

end SectionConjecture.PartI
