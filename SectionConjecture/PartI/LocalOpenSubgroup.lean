import SectionConjecture.PartI.CompletionProper
import OAI.NumberTheory.ShaAV.Statement.Galois
import Mathlib.Analysis.Normed.Algebra.Ultra
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# A local field for an open subgroup of `G_{E_w}`

For the comparison of two local points in draft Lemma 8.2 (`lem:graph`, cutjoint.tex l.163–167:
"This gives a point over that completion of `F`, with the indicated section after restriction").
The points to compare are defined over the fixed field of an open subgroup `V` of `G_{E_w}`, a
finite extension of the completion `E_w` of a number field `E`. We prove that this field,
enlarged by the image of a number field `L`, is a proper ultrametric normed field `C` whose
absolute Galois group acts on `Ē_w` through `V`.
-/

noncomputable section

namespace SectionConjecture.PartI

open IsDedekindDomain
open scoped _root_.NumberField

/-- The local field construction in draft Lemma 8.2 (`lem:graph`, cutjoint.tex l.163–167)
over a proper nontrivially normed ultrametric field of characteristic zero. -/
private theorem exists_localField_of_openSubgroup_aux
    {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [ProperSpace K] [CharZero K]
    {L : Type} [Field L] [NumberField L] (ι : L →+* AlgebraicClosure K)
    (V : OpenSubgroup (SAV.GK K)) :
    ∃ (C : Type) (_ : NormedField C) (_ : IsUltrametricDist C) (_ : ProperSpace C)
      (_ : Algebra L C) (D : AlgebraicClosure K ≃+* AlgebraicClosure C),
      (∀ a : L, D (ι a) = algebraMap L (AlgebraicClosure C) a) ∧
        ∀ g : SAV.GK C, ∃ g₀ ∈ V, ∀ x, D (g₀ x) = g (D x) := by
  let N := IntermediateField.fixedField V.toSubgroup
  have hN : N.fixingSubgroup = V.toSubgroup :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨V.toSubgroup, V.isClosed⟩
  have : FiniteDimensional K N := (InfiniteGalois.isOpen_iff_finite N).mp
    (by rw [hN]; exact V.isOpen)
  let b := Module.finBasis ℚ L
  let M := IntermediateField.adjoin K (Set.range fun i ↦ ι (b i))
  have : FiniteDimensional K M :=
    IntermediateField.finiteDimensional_adjoin fun x _ ↦
      (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have hM (x : L) : ι x ∈ M := by
    rw [← b.sum_repr x, map_sum]
    refine M.sum_mem fun i _ ↦ ?_
    rw [Algebra.smul_def, map_mul]
    refine M.mul_mem ?_ (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
    simp
  let C := N ⊔ M
  have hNC : N ≤ C := le_sup_left
  have hMC : M ≤ C := le_sup_right
  have : FiniteDimensional K C := IntermediateField.finiteDimensional_sup N M
  let : Algebra L C := (ι.codRestrict C.toSubring fun x ↦ hMC (hM x)).toAlgebra
  let := spectralNorm.normedField K C
  let := spectralNorm.normedAlgebra K C
  have : IsUltrametricDist C := IsUltrametricDist.of_normedAlgebra K
  have : ProperSpace C := FiniteDimensional.proper K C
  have : IsAlgClosure C (AlgebraicClosure K) :=
    ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := K) C⟩
  let D := IsAlgClosure.equiv C (AlgebraicClosure K) (AlgebraicClosure C)
  refine ⟨C, inferInstance, inferInstance, inferInstance, inferInstance, D.toRingEquiv, ?_, ?_⟩
  · intro a
    rw [IsScalarTower.algebraMap_apply L C (AlgebraicClosure C)]
    exact D.commutes (algebraMap L C a)
  · intro g
    let σ := D.trans (g.trans D.symm)
    refine ⟨σ.restrictScalars K, ?_, fun x ↦ D.apply_symm_apply (g (D x))⟩
    change σ.restrictScalars K ∈ V.toSubgroup
    rw [← hN]
    exact (IntermediateField.mem_fixingSubgroup_iff N _).mpr fun x hx ↦
      σ.commutes (⟨x, hNC hx⟩ : C)

/-- **A local field for an open subgroup of `G_{E_w}`** (draft Lemma 8.2, `lem:graph`,
cutjoint.tex l.163–167: the marks give "a point over that completion of `F`"; in the proof of
`eq_of_mod_commutator_of_openSubgroup` the point is defined over the fixed field of an open
subgroup). Let `w` be a finite place of a number field `E`, `V` an open subgroup of `G_{E_w}`,
and `ι : L → Ē_w` an embedding of a number field. There is a field `C` over `L`, with a proper
ultrametric norm, and an identification `D : Ē_w ≃ C̄` that is `L`-linear through `ι`, such that
every element of `G_C` acts on `Ē_w`, through `D`, as an element of `V`.

Adjoin the image of a rational basis of `L` to the fixed field of `V` in `Ē_w`. The fixed
field is finite over `E_w` by openness, so the resulting field `C` is also finite over `E_w`.
The spectral norm makes `C` a proper ultrametric normed field. Since `Ē_w` is an algebraic
closure of `C`, `IsAlgClosure.equiv` gives `D`. Every element of `G_C` acts through `D` as an
automorphism fixing `C`, hence fixing the fixed field of `V`. It therefore lies in `V` by
`InfiniteGalois.fixingSubgroup_fixedField`. -/
theorem exists_localField_of_openSubgroup {E : Type} [Field E] [NumberField E]
    (w : HeightOneSpectrum (𝓞 E)) {L : Type} [Field L] [NumberField L]
    (ι : L →+* AlgebraicClosure (SAV.Place.finite w).Completion)
    (V : OpenSubgroup (SAV.GK (SAV.Place.finite w).Completion)) :
    ∃ (C : Type) (_ : NormedField C) (_ : IsUltrametricDist C) (_ : ProperSpace C)
      (_ : Algebra L C)
      (D : AlgebraicClosure (SAV.Place.finite w).Completion ≃+* AlgebraicClosure C),
      (∀ a : L, D (ι a) = algebraMap L (AlgebraicClosure C) a) ∧
        ∀ g : SAV.GK C, ∃ g₀ ∈ V, ∀ x, D (g₀ x) = g (D x) := by
  obtain ⟨p, _, j, hj, _⟩ := exists_padic_finiteDimensional w
  have hp := norm_natCast_lt_one_of_continuous w j hj
  have hp0 : (p : (SAV.Place.finite w).Completion) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  let : NontriviallyNormedField (SAV.Place.finite w).Completion :=
    NontriviallyNormedField.ofNormNeOne ⟨p, hp0, hp.ne⟩
  exact exists_localField_of_openSubgroup_aux ι V

end SectionConjecture.PartI
