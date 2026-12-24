import SectionConjecture.Standard.GeometricAction
import SectionConjecture.PartI.MetroIndex

/-!
# Finite layers of the geometric tower

The level index in draft §5 gives finite subextensions of the geometric
pro-p tower of degree divisible by any prescribed power of p in positive genus.
-/

noncomputable section

open IntermediateField
open scoped SectionConjecture.Standard.GeometricTower

namespace SectionConjecture.Standard.GeometricTower

variable {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F]

/-- The finite layer cut out by powers in the geometric abelianization has the
degree of the level quotient of the Jacobian Tate module. -/
theorem exists_layer_finrank_eq (hF : IsCurveFunctionField K F) (p : ℕ) [Fact p.Prime] (m : ℕ) :
    ∃ M : IntermediateField (base K F) (cover K F p),
      FiniteDimensional (base K F) M ∧ Module.finrank (base K F) M = p ^ (2 * genus K F * m) := by
  let : CharZero K := (RingHom.charZero_iff (algebraMap K F).injective).mpr inferInstance
  let D := GeomProP K F p
  let R := (powMonoidHom (p ^ m) : GeomTate K F p →* GeomTate K F p).range
  let q : D →* GeomTate K F p := QuotientGroup.mk' (commutator D).topologicalClosure
  let e := galoisEquiv K F p
  let f := q.comp e.symm.toMulEquiv.toMonoidHom
  let U := R.comap f
  have hR : IsClosed (R : Set (GeomTate K F p)) := by
    rw [MonoidHom.coe_range]
    exact (isCompact_range (continuous_pow (p ^ m))).isClosed
  have hU : IsClosed (U : Set Gal(cover K F p / base K F)) :=
    hR.preimage (QuotientGroup.continuous_mk.comp e.symm.continuous)
  have hf : Function.Surjective f :=
    (QuotientGroup.mk'_surjective (commutator D).topologicalClosure).comp e.symm.surjective
  have hidx : U.index = p ^ (2 * genus K F * m) :=
    (Subgroup.index_comap_of_surjective R hf).trans (PartI.index_powRange_geomTate K F hF p m)
  let : U.FiniteIndex := ⟨hidx.trans_ne (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)⟩
  let M := fixedField U
  have hM : M.fixingSubgroup = U := InfiniteGalois.fixingSubgroup_fixedField ⟨U, hU⟩
  have hd : FiniteDimensional (base K F) M := by
    apply (InfiniteGalois.isOpen_iff_finite M).mp
    rw [hM]
    exact Subgroup.isOpen_of_isClosed_of_finiteIndex U hU
  refine ⟨M, hd, ?_⟩
  rw [IntermediateField.finrank_eq_fixingSubgroup_index, hM, hidx]

/-- A positive genus curve has a finite geometric tower layer of degree
divisible by any specified power of p. -/
theorem exists_layer_dvd_finrank (hF : IsCurveFunctionField K F) (hg : 1 ≤ genus K F)
    (p : ℕ) [Fact p.Prime] (m : ℕ) :
    ∃ M : IntermediateField (base K F) (cover K F p),
      FiniteDimensional (base K F) M ∧ p ^ m ∣ Module.finrank (base K F) M := by
  obtain ⟨M, hM, hdeg⟩ := exists_layer_finrank_eq hF p m
  refine ⟨M, hM, hdeg.symm ▸ pow_dvd_pow p ?_⟩
  simpa only [one_mul] using Nat.mul_le_mul_right m (show 1 ≤ 2 * genus K F by omega)

end SectionConjecture.Standard.GeometricTower
