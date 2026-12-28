import SectionConjecture.LogBound.TorusExpansion.InvariantEntries

/-!
# The same regular logarithmic coefficients at the generic point
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TorusCharts.ScalarOpen

open SAV AV Vertical AlgebraicGeometry OAI.NumberTheory.Transcendence
open PeriodFlags TorusExpansion

variable {k : Type} [Field k] {G : AbVar k} {n : ℕ} {W : Vertical.Universal G n}
    (U : ScalarOpen W.family) {T : W.family.B k} (a : U.At T)
    {K : Type} [Field K] [Algebra k K] [Algebra (MvPolynomial (Fin n) U.C.R) K]
    [IsScalarTower k (MvPolynomial (Fin n) U.C.R) K]
    (hh : U.h ≠ 0) (hinj : Function.Injective (algebraMap (MvPolynomial (Fin n) U.C.R) K))

local notation "Poly" => MvPolynomial (Fin n) U.C.R
local notation "Loc" => Localization.Away U.h

/-- The generic evaluation is a homomorphism over the ground field. -/
def toFieldAlg : Loc →ₐ[k] K where
  toRingHom := U.toField hh hinj
  commutes' c := by
    change U.toField hh hinj (algebraMap k Loc c) = algebraMap k K c
    rw [IsScalarTower.algebraMap_apply k Poly Loc, toField_algebraMap,
      ← IsScalarTower.algebraMap_apply k Poly K]

set_option maxHeartbeats 400000 in
theorem fullPoint_generic :
    W.family.map (U.toFieldAlg hh hinj) (U.atCentre a).fullPoint = U.generic K := by
  have he : (U.toFieldAlg hh hinj).comp (IsScalarTower.toAlgHom k Poly Loc) =
      IsScalarTower.toAlgHom k Poly K := AlgHom.ext (U.toField_algebraMap hh hinj)
  change W.family.map (U.toFieldAlg hh hinj) (W.family.map (IsScalarTower.toAlgHom k Poly Loc)
    (W.family.map (IsScalarTower.toAlgHom k U.C.R Poly) U.t.val +
      W.family.ι Poly MvPolynomial.X)) = _
  rw [W.family.comp, he, map_add, W.family.comp, W.family.vector]; rfl

variable [CharZero k] [Algebra.IsAlgebraic ℚ k] [CharZero K]
    [Algebra.IsAlgebraic (MvPolynomial (Fin n) U.C.R) K]

set_option maxHeartbeats 400000 in
/-- At the generic point these coefficients give the logarithmic
differential used to construct the ordinary flag. -/
theorem invariant_generic (D : Module.Basis (Fin (n + (model G).dim)) k W.E.total.ratLie)
    (hz : (algebraMap k Loc).FormalChart (fun i => ((U.atCentre a).y i).val)) (j l : Fin (n + (model G).dim)) :
    let S := U.flagData hh hinj D
    U.toField hh hinj (hz.basis.repr (AGp.invariant (D.coord l) (U.atCentre a).fullPoint) j) =
      S.dlog (S.δ j) l := by
  let S := U.flagData hh hinj D
  have hd (i : Fin (n + (model G).dim)) :
      (overBase k (S.δ j)) (U.toFieldAlg hh hinj ((U.atCentre a).y i).val) =
        if j = i then 1 else 0 := by
    change S.δ j (U.toField hh hinj (algebraMap Poly Loc (U.z i))) = _
    rw [toField_algebraMap]
    exact S.δ_y j i
  have e := invariant_coord (G := W.E.total) hz (U.toFieldAlg hh hinj)
    (overBase k (S.δ j)) j hd (D.coord l) (U.atCentre a).fullPoint
  have hf : W.E.total.map (U.toFieldAlg hh hinj).toRingHom (base_map _) (U.atCentre a).fullPoint =
      U.generic K := U.fullPoint_generic a hh hinj
  rw [hf] at e
  exact e.symm

end SectionConjecture.LogBound.TorusCharts.ScalarOpen
