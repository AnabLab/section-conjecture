import Mathlib.Analysis.Real.Cardinality
import Mathlib.Algebra.AlgebraicCard
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import SectionConjecture.AbelianVarieties.Points
import SectionConjecture.Curves.Pi1

/-!
# Detecting constant points by countability

For the Abel map of §6 (`sec:solv`), a difference of values at geometric
constant points belongs to the constant field if its complex realizations
form a countable set. A transcendental affine coordinate could take every
transcendental value as the embedding varies.
-/

namespace SectionConjecture

open IntermediateField

/-- Embed a field of transcendence degree one in an algebraically closed
field by prescribing the image of a transcendental element. -/
theorem exists_embedding_of_transcendental {k L C : Type} [Field k] [Field L]
    [Algebra k L] [Field C] [Algebra k C] [IsAlgClosed C]
    (hd : Algebra.trdeg k L = 1) {x : L} {y : C}
    (hx : Transcendental k x) (hy : Transcendental k y) :
    ∃ e : L →ₐ[k] C, e x = y := by
  let v : Unit → L := fun _ ↦ x
  let w : Unit → C := fun _ ↦ y
  have iv : AlgebraicIndependent k v := algebraicIndependent_unique_type_iff.mpr hx
  have iw : AlgebraicIndependent k w := algebraicIndependent_unique_type_iff.mpr hy
  have hb := iv.isTranscendenceBasis_of_lift_trdeg_le_of_finite (by rw [hd]; simp)
  have := hb.isAlgebraic_field
  let B := IntermediateField.adjoin k (Set.range v)
  let D := IntermediateField.adjoin k (Set.range w)
  let g : B →ₐ[k] C :=
    D.val.comp (iv.aevalEquivField.symm.trans iw.aevalEquivField).toAlgHom
  let : Algebra B C := g.toAlgebra
  have : IsScalarTower k B C := IsScalarTower.of_algebraMap_eq fun t ↦ (g.commutes t).symm
  let e : L →ₐ[B] C := IsAlgClosed.lift
  refine ⟨e.restrictScalars k, ?_⟩
  let z := algebraMap (MvPolynomial Unit k) (FractionRing (MvPolynomial Unit k))
    (MvPolynomial.X ())
  have h₁ : algebraMap B L (iv.aevalEquivField z) = x := by
    change (iv.aevalEquivField z).val = _
    simpa only [MvPolynomial.aeval_X] using
      iv.aevalEquivField_algebraMap_apply_coe (MvPolynomial.X ())
  change e x = y
  rw [← h₁, e.commutes]
  change (iw.aevalEquivField (iv.aevalEquivField.symm (iv.aevalEquivField z))).val = _
  rw [AlgEquiv.symm_apply_apply]
  simpa only [MvPolynomial.aeval_X] using
    iw.aevalEquivField_algebraMap_apply_coe (MvPolynomial.X ())

/-- If the possible values of a coordinate form a countable set in an uncountable
algebraically closed field, the coordinate is algebraic. -/
theorem isAlgebraic_of_countable_realizations {k L C : Type} [Field k] [Countable k]
    [Field L] [Algebra k L] [Field C] [Algebra k C] [IsAlgClosed C] [Uncountable C]
    (hd : Algebra.trdeg k L = 1) {x : L}
    (hc : (Set.range fun e : L →ₐ[k] C ↦ e x).Countable) : IsAlgebraic k x := by
  by_contra ht
  apply Set.not_countable_univ (α := C)
  refine ((Algebraic.countable k C).union hc).mono ?_
  intro y _
  exact or_iff_not_imp_left.mpr (exists_embedding_of_transcendental hd ht)

open Algebra in
/-- A point of a constant abelian variety over the geometric function field is
constant if its realizations over the complex numbers form a countable set. -/
theorem exists_constant_of_countable_realizations {K F : Type} [Field K] [NumberField K]
    [Field F] [Algebra K F] (hF : IsCurveFunctionField K F)
    [Algebra K ℂ] [Algebra (Kbar K F) ℂ] [IsScalarTower K (Kbar K F) ℂ]
    {J : SAV.AbVar K} (x : J.Point (Ω F))
    (h : (Set.range fun e : Ω F →ₐ[Kbar K F] ℂ ↦ J.map (e.restrictScalars K) x).Countable) :
    ∃ y : J.Point (Kbar K F), x = J.map (Kbar K F).val y := by
  have : Uncountable ℂ := Complex.ofReal_injective.uncountable
  have : Countable K := by
    refine Set.countable_univ_iff.mp ((Algebraic.countable ℚ K).mono ?_)
    exact fun z _ ↦ Algebra.IsAlgebraic.isAlgebraic z
  have : Countable (Kbar K F) := by
    exact (show Set.Countable (Kbar K F : Set (Ω F)) from
      (Algebraic.countable K (Ω F)).mono fun _ hz ↦ mem_algebraicClosure_iff.mp hz).to_subtype
  have hd : Algebra.trdeg (Kbar K F) (Ω F) = 1 := by
    have e := trdeg_add_eq K (Kbar K F) (A := Ω F)
    have e' := trdeg_add_eq K F (A := Ω F)
    rw [trdeg_eq_zero (R := F) (A := Ω F), hF.trdeg_eq_one, add_zero] at e'
    rw [trdeg_eq_zero (R := K) (A := Kbar K F), zero_add, ← e'] at e
    exact e
  obtain ⟨U, f, rfl⟩ := AV.exists_chart x
  have hf (r : U.R) : f r ∈ Kbar K F := by
    apply mem_algebraicClosure_iff.mpr
    by_contra ht
    refine Transcendental.extendScalars (Kbar K F) ht
      (isAlgebraic_of_countable_realizations (C := ℂ) hd ?_)
    refine (((h.preimage U.point_injective).image (fun g : U.R →ₐ[K] ℂ ↦ g r))).mono ?_
    rintro _ ⟨e, rfl⟩
    exact ⟨(e.restrictScalars K).comp f, ⟨e, U.map_point _ _⟩, rfl⟩
  refine ⟨U.point (L := Kbar K F) (f.codRestrict (Kbar K F).toSubalgebra hf), ?_⟩
  rw [U.map_point]
  rfl

end SectionConjecture
