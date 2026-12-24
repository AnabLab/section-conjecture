import SectionConjecture.LogBound.MarkedJets.Descent
import SectionConjecture.LogBound.MarkedDraws.Events

/-!
# The marked ground field at the two embeddings

Sections 12 and 17.3. The ordinary embedding is relative to
the specific copy of the closed sample inside the algebraic
closure used in the marked experiment.
-/

namespace SectionConjecture.LogBound.MarkedCentres

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds.ExactCosts

variable {L M : Type} [Field L] [Field M] [CharZero L] [CharZero M]
  [Algebra.IsAlgebraic ℚ L] (k : Type) [Field k] [Algebra k M]

/-- Two embeddings over the same closed sample. After going
from the sample field to k, either the local or the ordinary
embedding of that sample can be recovered. -/
structure Extension (τ : L →+* M) where
  toK : L →+* k
  local_eq : (algebraMap k M).comp toK = τ
  toQ : k →+* qbar
  marked : toQ.comp toK = subq L

/-- Factor the marked field embedding through the given
algebraically closed field and extend the resulting inclusion
to an ordinary embedding of k over the original sample. -/
theorem extend [IsAlgClosed k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
    (τ : L →+* M) : Nonempty (Extension k τ) := by
  let e := algebraMap k M
  have h (x : L) : τ x ∈ e.range :=
    MarkedJets.belongs (((Algebra.IsIntegral.isIntegral (R := ℚ) x).map
      τ.toRatAlgHom).isAlgebraic.tower_top k)
  let j := RingEquiv.ofBijective e.rangeRestrict
    ⟨fun _ _ h => e.injective (congrArg Subtype.val h), e.rangeRestrict_surjective⟩
  let i := j.symm.toRingHom.comp (τ.codRestrict e.range h)
  have hi : e.comp i = τ := RingHom.ext fun x =>
    congrArg Subtype.val (j.apply_symm_apply (τ.codRestrict e.range h x))
  let : Algebra L k := i.toAlgebra
  let : Algebra L qbar := (subq L).toAlgebra
  have : IsScalarTower ℚ L k := .of_algebraMap_eq' (RingHom.ext_rat _ _)
  have := Algebra.IsAlgebraic.tower_top (K := ℚ) (A := k) L
  let ψ := IsAlgClosed.lift (R := L) (S := k) (M := qbar)
  exact ⟨i, hi, ψ.toRingHom, RingHom.ext fun x => ψ.commutes x⟩

end
end SectionConjecture.LogBound.MarkedCentres
