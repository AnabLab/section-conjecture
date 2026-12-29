import Mathlib.Algebra.Central.Defs
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.RingTheory.SimpleRing.Defs
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.Valuation.RamificationGroup
import OAI.RingTheory.LogValuation.Extension
import SectionConjecture.Standard.AzumayaDescent
import SectionConjecture.Standard.DecompositionFieldDense
import SectionConjecture.Standard.LichtenbaumBrauerInjective
import TauCeti.FieldTheory.FunctionField.Basic
import TauCeti.FieldTheory.FunctionField.ConstantField
import TauCeti.FieldTheory.FunctionField.Place.OfValuationSubring

/-!
# Lichtenbaum's local–global principle for the Brauer group of a p-adic curve

A central simple algebra over the function field `M` of a curve over a finite extension of `ℚ_p`
is a matrix algebra if it is one over the henselization of `M` at every closed point of the curve,
that is, over the decomposition field of every valuation ring of an algebraic closure of `M` that
prolongs a closed point (`exists_matrix_algEquiv_of_forall_closedPoint`).

At a closed point with local ring `O`, the algebra comes from an Azumaya algebra over `O` with split
closed fibre (`exists_isAzumaya_of_decompositionField`): it is unramified and its value is zero.
Then the algebra is a matrix algebra by Lichtenbaum's duality between the Brauer group and the
Picard group of the curve (`exists_matrix_algEquiv_of_forall_isAzumaya`).
-/

open _root_.ValuationSubring IsLocalRing
open scoped TensorProduct

namespace SectionConjecture.Standard

/-- **A class that vanishes over the henselization is unramified with value zero.** Let `M` be a
field of characteristic zero, `L` an algebraic closure of `M`, and `W` a valuation subring of `L`
such that `O = W ∩ M` is a discrete valuation ring. If a finite-dimensional `M`-algebra `A ≠ 0`
becomes a matrix algebra over the decomposition field of `W`, that is over the henselization of `M`
at `O`, then `A` is the generic fibre of an Azumaya algebra over `O` whose closed fibre is a matrix
algebra. Indeed `M` is dense in the decomposition field. -/
theorem exists_isAzumaya_of_decompositionField {M L : Type} [Field M] [CharZero M] [Field L]
    [Algebra M L] [IsAlgClosure M L] {O : ValuationSubring M} [IsDiscreteValuationRing O]
    {W : ValuationSubring L} (hW : W.comap (algebraMap M L) = O) (A : Type) [Ring A] [Nontrivial A]
    [Algebra M A] [FiniteDimensional M A] {n : ℕ}
    (e : IntermediateField.fixedField (decompositionSubgroup M W) ⊗[M] A
      ≃ₐ[IntermediateField.fixedField (decompositionSubgroup M W)]
        Matrix (Fin n) (Fin n) (IntermediateField.fixedField (decompositionSubgroup M W))) :
    ∃ (B : Type) (_ : Ring B) (_ : Algebra O B), IsAzumaya O B ∧ Nonempty (M ⊗[O] B ≃ₐ[M] A) ∧
      Nonempty (ResidueField O ⊗[O] B ≃ₐ[ResidueField O]
        Matrix (Fin n) (Fin n) (ResidueField O)) := by
  subst hW
  exact AzumayaDescent.exists_isAzumaya_of_matrix (O := W.comap (algebraMap M L))
    (O' := W.comap (algebraMap (IntermediateField.fixedField (decompositionSubgroup M W)) L)) rfl
    (fun a ↦ DecompositionFieldDense.exists_sub_mem_of_mem_decompositionField W a.2) e

/-- **Standard result.** Lichtenbaum's local–global principle for the Brauer group of a curve over a
p-adic field. Let `X` be a smooth proper geometrically integral curve over a finite extension `k'`
of `ℚ_p`, with function field `K`. Then `Br(K) → ∏_x Br(K_x)` is injective, the product over the
closed points `x` of `X`, with `K_x` the completion of `K` at `x`: D. Harari and T. Szamuely,
*Local-global questions for tori over p-adic function fields*, J. Algebraic Geom. 25 (2016), 571–605
(arXiv:1307.4782v3), proof of Proposition 3.4(2) and Remark 3.5; J.-L. Colliot-Thélène, R. Parimala
and V. Suresh, *Patching and local-global principles for homogeneous spaces over function fields of
p-adic curves*, Comment. Math. Helv. 87 (2012), 1011–1033, Remark 4.9. It rests on S. Lichtenbaum,
*Duality theorems for curves over p-adic fields*, Invent. Math. 7 (1969), 120–136, §5, Theorem 4
(p. 131): the pairing `Br(X) × Pic(X) → Br(k') = ℚ/ℤ` identifies `Br(X)` with the continuous dual of
`Pic(X)`, so `Br(X) → ∏_x Br(κ(x))` is injective (loc. cit., p. 132). A class of `Br(K)` that
vanishes in every `Br(K_x)` has no residues, so it lies in `Br(X)`, and it vanishes in every
`Br(κ(x))`, as `Br(Ô_x) = Br(κ(x))` injects into `Br(K_x)`; so it is zero.

In terms of algebras: let `M` be a function field of one variable over a finite extension `k` of
`ℚ_p`, and `L` an algebraic closure of `M`. Take for `k'` the algebraic closure of `k` in `M`, a
finite extension of `k` that may be bigger than `k`, and for `X` the smooth projective curve over
`k'` with function field `M` (smooth as `M / k'` is separable, geometrically integral as `k'` is
algebraically closed in `M`). The valuation subrings `W ≠ L` of `L` that contain `k` are the
prolongations to `L` of the local rings of the closed points `x` of `X`, which are the valuation
subrings `O ≠ M` of `M` that contain `k` (H. Stichtenoth, *Algebraic Function Fields and Codes*,
Theorems 1.1.6 and 1.1.13). The decomposition field of `W` over `M` is the henselization `M^h_x`
(A. J. Engler and A. Prestel, *Valued Fields*, §5.2). It embeds into the completion `M_x` over
`M`, as `M_x` is henselian. So a central simple `M`-algebra `A` that is a matrix algebra over the
decomposition field of every such `W` is a matrix algebra over every `M_x`. Then the class of `A`
in `Br(M)` is zero, and `A` is a matrix algebra over `M`.

The proof uses the density of `M` in the decomposition field instead of the completion. For a closed
point with local ring `O`, it is enough to use one valuation subring `W` of `L` over `O`:

* `O` is a discrete valuation ring (`TauCeti.isDiscreteValuationRing_of_isFunctionField`), and
  `M` is dense in the decomposition field of `W`
  (`DecompositionFieldDense.exists_sub_mem_of_mem_decompositionField`);
* so `A` comes from an Azumaya algebra over `O` with split closed fibre
  (`exists_isAzumaya_of_decompositionField`): its class is unramified at `x` and has value zero;
* these local statements imply that `A` is a matrix algebra, by Lichtenbaum's duality
  (`exists_matrix_algEquiv_of_forall_isAzumaya`), applied over the constant field `k'`. -/
theorem exists_matrix_algEquiv_of_forall_closedPoint (p : ℕ) [Fact p.Prime] (k : Type)
    [Field k] [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] (M : Type) [Field M] [Algebra k M]
    (hM : TauCeti.IsFunctionField k M) (L : Type) [Field L] [Algebra M L] [IsAlgClosure M L]
    (A : Type) [Ring A] [Algebra M A] [FiniteDimensional M A] [Algebra.IsCentral M A]
    [IsSimpleRing A]
    (h : ∀ W : ValuationSubring L, (∀ a : k, algebraMap M L (algebraMap k M a) ∈ W) → W ≠ ⊤ →
      ∃ n : ℕ, Nonempty (IntermediateField.fixedField (decompositionSubgroup M W) ⊗[M] A
        ≃ₐ[IntermediateField.fixedField (decompositionSubgroup M W)]
          Matrix (Fin n) (Fin n) (IntermediateField.fixedField (decompositionSubgroup M W)))) :
    ∃ n : ℕ, Nonempty (A ≃ₐ[M] Matrix (Fin n) (Fin n) M) := by
  -- pass to the constant field `k'` of `M`
  let k' := algebraicClosure k M
  have : FiniteDimensional k k' := hM.finiteDimensional_algebraicClosure
  let : Algebra ℚ_[p] k' := ((algebraMap k k').comp (algebraMap ℚ_[p] k)).toAlgebra
  have : IsScalarTower ℚ_[p] k k' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : FiniteDimensional ℚ_[p] k' := FiniteDimensional.trans ℚ_[p] k k'
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap k M).injective
  have hM' : TauCeti.IsFunctionField k' M := hM.algebraicClosure
  have hcurve : IsCurveFunctionField k' M :=
    { fg := IntermediateField.fg_top_iff.mpr hM'.essFiniteType
      trdeg_eq_one := hM'.trdeg_eq_one
      algClosed := fun x hx ↦ IsIntegrallyClosedIn.isIntegral_iff.mp hx.isIntegral }
  refine exists_matrix_algEquiv_of_forall_isAzumaya p k' M hcurve A fun O hO hOtop ↦ ?_
  have hO' (a : k) : algebraMap k M a ∈ O := hO (algebraMap k k' a)
  have : IsDiscreteValuationRing O :=
    TauCeti.isDiscreteValuationRing_of_isFunctionField hM hO' hOtop
  -- a prolongation `W` of `O` to `L`
  obtain ⟨W, hW⟩ := OAI.RingTheory.LogValuation.exists_subring_extension O (algebraMap M L)
  have hWtop : W ≠ ⊤ := by
    rintro rfl
    exact hOtop (hW ▸ rfl)
  obtain ⟨n, ⟨e⟩⟩ := h W (fun a ↦ (SetLike.ext_iff.mp hW _).mpr (hO' a)) hWtop
  obtain ⟨B, i, i', hB⟩ := exists_isAzumaya_of_decompositionField hW A e
  exact ⟨B, i, i', n, hB⟩

end SectionConjecture.Standard
