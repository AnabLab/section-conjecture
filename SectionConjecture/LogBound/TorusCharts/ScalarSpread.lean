import OAI.NumberTheory.Transcendence.Curves.Cover.Splitting
import SectionConjecture.LogBound.TorusCharts.FullFibre
import SectionConjecture.LogBound.TorusCharts.ScalarOpen
import SectionConjecture.LogBound.TorusCharts.SpreadModel

/-!
# The finite étale model on the scalar chart

Trperiod 387–412 and trmark 95–119. Choose the common open of
regularity before the torsion point. At each possible centre in
that open there are as many lifts as the degree of the original
generic extension.
-/

set_option autoImplicit false

open SAV OAI.NumberTheory.Transcendence

namespace SectionConjecture.LogBound.TorusCharts

noncomputable section

/-- All geometric fibres of the spread have the original generic degree. -/
theorem Spread.Model.card {R : Type} [CommRing R] {h : R} {K L : Type}
    [Field K] [Field L] [Algebra R K] [Algebra K L] (M : Spread.Model h K L)
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] (u : Localization.Away (h * M.b) →+* Ω) :
    Nat.card (Sol u M.ring) = Module.finrank K L := by
  have := M.free
  have := M.finite
  have := M.etale
  have := u.domain_nontrivial
  have := Sol.finite (A := M.ring) u
  let := Fintype.ofFinite (Sol u M.ring)
  rw [Nat.card_eq_fintype_card, Sol.card, Module.finrank_eq_card_basis
    (AdjoinRoot.powerBasis' M.monic).basis, Fintype.card_fin]
  exact M.degree

namespace ScalarOpen

open AV Vertical Vertical.Family Division MvPolynomial AlgebraicGeometry

variable {k : Type} [Field k] {G : AbVar k} {n : ℕ} {V : Family G n}
  (U : ScalarOpen V) {T : V.B k}

/-- An occupied projected chart is integral since it is open in the
abelian variety, and the section adds polynomial variables. -/
theorem domain (a : U.At T) : IsDomain (MvPolynomial (Fin n) U.C.R) := by
  have : IsIntegral G.sch.left := GeometricallyIntegral.isIntegral_of_subsingleton G.sch.hom
  have : Nonempty (Spec (CommRingCat.of U.C.R)) :=
    ⟨(specMap a.χ).left (default : PrimeSpectrum k)⟩
  have : IsDomain U.C.R := (affine_isIntegral_iff (.of U.C.R)).mp
    (isIntegral_of_isOpenImmersion U.C.inclusion.left)
  infer_instance

/-- The finite spread for a specified finite extension of the generic
field of this chart. The initial point only witnesses nonemptiness. -/
theorem spread (a : U.At T) (K : Type) [Field K]
    [Algebra (MvPolynomial (Fin n) U.C.R) K] [IsFractionRing (MvPolynomial (Fin n) U.C.R) K]
    {L : Type} [Field L] [Algebra K L] [FiniteDimensional K L] [Algebra.IsSeparable K L]
    (s : Set L) (hs : s.Finite) :
    ∃ M : Spread.Model U.h K L, (U.restrict M.b).h ≠ 0 ∧
      s ⊆ Set.range M.e ∧ ∀ y ∈ s, y ≠ 0 → ∃ u : M.ringˣ, M.e u = y := by
  have := U.domain a
  have hh : U.h ≠ 0 := fun h => a.regular (by rw [h, map_zero])
  obtain ⟨M, hm⟩ := Spread.model hh K s hs
  exact ⟨M, show U.h * M.b ≠ 0 from mul_ne_zero hh M.ne, hm⟩

/-- The chosen point lifts to the same cover on which all the
generic data were spread out. -/
theorem lifts [IsAlgClosed k] {K L : Type} [Field K] [Field L]
    [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L] [FiniteDimensional K L]
    (M : Spread.Model U.h K L) (a : (U.restrict M.b).At T) :
    Nonempty (Sol (R := Localization.Away (U.h * M.b))
      ((U.restrict M.b).atCentre a).centre.toRingHom M.ring) := by
  have h := M.card ((U.restrict M.b).atCentre a).centre.toRingHom
  exact (Nat.card_pos_iff.mp (h.symm ▸ Module.finrank_pos (R := K) (M := L))).1

end ScalarOpen
end
end SectionConjecture.LogBound.TorusCharts
