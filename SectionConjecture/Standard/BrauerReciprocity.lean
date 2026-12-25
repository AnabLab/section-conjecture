import SectionConjecture.Standard.TateDuality
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# The sum of the local invariants of a global Brauer class

We use continuous cohomology with discrete units of a chosen algebraic closure, so the
localization maps use the same decomposition homomorphisms as in `TateDuality`.
For the application in `PoitouTate`, it suffices to know that the finite part of the sum
is killed by two.
-/

noncomputable section

open TauCeti TauCeti.ClassFieldTheory CategoryTheory TensorProduct ContCohomology

namespace SectionConjecture.Standard

section Units

variable (L Lb : Type) [Field L] [Field Lb] [Algebra L Lb] [IsAlgClosure L Lb]

/-- The discrete units of an algebraic closure, written additively, with their
Krull-continuous Galois action. -/
def globalUnitsRep : TopRep ℤ Gal(Lb/L) :=
  let : TopologicalSpace (Additive Lbˣ) := ⊥
  let : DiscreteTopology (Additive Lbˣ) := ⟨rfl⟩
  let : ContinuousSMul Gal(Lb/L) (Additive Lbˣ) :=
    continuousSMul_iff_stabilizer_isOpen.mpr fun u => stabilizer_isOpen_units (K := L) u.toMul
  ofDiscreteModule ℤ Gal(Lb/L) (Additive Lbˣ)

instance : DiscreteTopology (globalUnitsRep L Lb).V := ⟨rfl⟩

variable {L Lb} {F : Type} [Field F] [CharZero F] [Algebra L F]

private def toSeparableClosure (ι : Lb →ₐ[L] AlgebraicClosure F) :
    Lb →+* SeparableClosure F :=
  ι.toRingHom.codRestrict (separableClosure F (AlgebraicClosure F)).toSubring
    (fun x => mem_separableClosure_iff.mpr (Algebra.IsSeparable.isSeparable F (ι x)))

/-- The embedding of algebraic closures induces a map on their unit coefficients,
equivariant for the decomposition map. -/
def unitsComparison (ι : Lb →ₐ[L] AlgebraicClosure F) :
    TopRep.res (decompHom ι : Field.absoluteGaloisGroup F →* Gal(Lb/L))
      (globalUnitsRep L Lb) ⟶ unitsRep F :=
  TopRep.ofHom
    { toLinearMap := (Units.map (toSeparableClosure ι).toMonoidHom).toAdditive.toIntLinearMap
      cont := by
        let : DiscreteTopology (TopRep.res
            (decompHom ι : Field.absoluteGaloisGroup F →* Gal(Lb/L)) (globalUnitsRep L Lb)).V :=
          inferInstanceAs (DiscreteTopology (globalUnitsRep L Lb).V)
        exact continuous_of_discreteTopology
      isIntertwining' σ := ContinuousLinearMap.ext fun x => by
        apply (Additive.toMul (α := (SeparableClosure F)ˣ)).injective
        refine Units.ext (Subtype.ext ?_)
        let u : Lbˣ := Additive.toMul (α := Lbˣ) x
        change ι (decompHom ι σ (u : Lb)) =
          (absoluteGaloisGroupRestrictEquiv F σ (toSeparableClosure ι u) : AlgebraicClosure F)
        exact (decompHom_spec ι σ _).trans
          (coe_absoluteGaloisGroupRestrictEquiv_apply (K := F) σ (toSeparableClosure ι u)).symm }

/-- Brauer localization along an embedding of algebraic closures. -/
abbrev locBr (ι : Lb →ₐ[L] AlgebraicClosure F) :
    continuousCohomology 2 (globalUnitsRep L Lb) ⟶ continuousCohomology 2 (unitsRep F) :=
  ContinuousCohomology.map (decompHom ι) (unitsComparison ι) 2

end Units

open scoped Classical in
/-- The invariant of a real Brauer class. The unique nonzero class has invariant `1/2`. -/
def realBrInv (x : Br ℝ) : AddCircle (1 : ℚ) :=
  if x = 0 then 0 else ↑(1 / 2 : ℚ)

/-- Twice a real invariant vanishes. -/
theorem two_nsmul_realBrInv (x : Br ℝ) : 2 • realBrInv x = 0 := by
  unfold realBrInv
  split
  · exact smul_zero _
  · rw [← AddCircle.coe_nsmul, show (2 : ℕ) • (1 / 2 : ℚ) = 1 by norm_num,
      AddCircle.coe_period]

/-- A full set of completions above the rational prime `ℓ`, with embeddings of the chosen
algebraic closure. The tensor product decomposition counts each place exactly once. -/
structure BrauerFactors (L Lb : Type) [Field L] [NumberField L] [Field Lb] [Algebra L Lb]
    (ℓ : Nat.Primes) where
  I : Type
  [finite : Finite I]
  F : I → Type
  [field : ∀ i, Field (F i)]
  [charZero : ∀ i, CharZero (F i)]
  [overL : ∀ i, Algebra L (F i)]
  [overPadic : ∀ i, Algebra ℚ_[ℓ.val] (F i)]
  [valuation : ∀ i, ValuativeRel (F i)]
  [topology : ∀ i, TopologicalSpace (F i)]
  [localField : ∀ i, IsNonarchimedeanLocalField (F i)]
  ι : ∀ i, Lb →ₐ[L] AlgebraicClosure (F i)
  complete : Function.Bijective (AlgHom.pi fun i ↦
    Algebra.TensorProduct.productMap (algebraMap ℚ_[ℓ.val] (F i)).toRatAlgHom
      (algebraMap L (F i)).toRatAlgHom)

attribute [instance] BrauerFactors.finite BrauerFactors.field BrauerFactors.charZero
  BrauerFactors.overL BrauerFactors.overPadic BrauerFactors.valuation BrauerFactors.topology
  BrauerFactors.localField

variable {L Lb : Type} [Field L] [NumberField L] [Field Lb] [Algebra L Lb] [IsAlgClosure L Lb]

/-- Localization at a real place, using the given embedding of `L` into `ℝ`. -/
def realLocBr (σ : L →ₐ[ℚ] ℝ) (x : continuousCohomology 2 (globalUnitsRep L Lb)) : Br ℝ :=
  letI : Algebra L ℝ := σ.toRingHom.toAlgebra
  locBr (IsAlgClosed.lift : Lb →ₐ[L] AlgebraicClosure ℝ) x

/-- The sum of the invariants above a rational prime. -/
def BrauerFactors.invSum {ℓ : Nat.Primes} (v : BrauerFactors L Lb ℓ)
    (x : continuousCohomology 2 (globalUnitsRep L Lb)) : AddCircle (1 : ℚ) :=
  ∑ᶠ i, brInv (v.F i) (locBr (v.ι i) x)

/-- **Standard result.** The sum formula of Albert–Brauer–Hasse–Noether.
For a Brauer class of a number field, the invariants of its localizations at all places
sum to zero. The finite places are grouped by rational prime, using the decomposition of
`ℚ_ℓ ⊗_ℚ L` into completions. A real place contributes `0` or `1/2` and complex places
contribute zero.

J. S. Milne, *Class Field Theory*, Chapter VIII, Theorem 4.2 and Example 4.4(b)
(the fundamental exact sequence). Also Neukirch–Schmidt–Wingberg, *Cohomology of
Number Fields*, 2nd ed., (8.1.17). No global Brauer reciprocity sum was found in
Mathlib, openai/math or TauCeti. The ClassFieldTheory dependency formulates global
reciprocity in terms of Artin maps. This theorem needs further decomposition. -/
theorem finsum_brInv_add_finsum_realBrInv_eq_zero
    (v : ∀ ℓ : Nat.Primes, BrauerFactors L Lb ℓ)
    (x : continuousCohomology 2 (globalUnitsRep L Lb)) :
    (∑ᶠ ℓ, (v ℓ).invSum x) + (∑ᶠ σ : L →ₐ[ℚ] ℝ, realBrInv (realLocBr σ x)) = 0 := by
  sorry

/-- The sum over just the finite places is killed by two, since each real invariant is. -/
theorem two_nsmul_finsum_brInv_eq_zero (v : ∀ ℓ : Nat.Primes, BrauerFactors L Lb ℓ)
    (x : continuousCohomology 2 (globalUnitsRep L Lb)) :
    2 • ∑ᶠ ℓ, (v ℓ).invSum x = 0 := by
  let _ := Fintype.ofFinite (L →ₐ[ℚ] ℝ)
  rw [eq_neg_of_add_eq_zero_left (finsum_brInv_add_finsum_realBrInv_eq_zero v x),
    smul_neg, finsum_eq_sum_of_fintype, Finset.smul_sum]
  simp only [two_nsmul_realBrInv, Finset.sum_const_zero, neg_zero]

end SectionConjecture.Standard
