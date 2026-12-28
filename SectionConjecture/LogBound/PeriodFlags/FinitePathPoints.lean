import SectionConjecture.LogBound.PeriodFlags.PathBlock

/-!
# The path substitution from the transported finite rows

For #2720, relativepaths 23–53. The source marking `m` has already
been carried to the target fibre. Its label z and the local label w
name the same division point. The boundary row reads (1, −z) on
the source and (1, −w) on the target.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PeriodFlags

open Matrix PathCoordinates

section Row

variable {ι k : Type} [CommRing k]

/-- The finite row of the positive division reading. -/
def divisionVec (z : ι → k) : Unit ⊕ ι → k :=
  Sum.elim (fun _ => 1) (fun j => -z j)

/-- The row acts on the right. Solving for the source label gives
the transpose of the cycle block and the negative boundary row. -/
theorem divisionVec_affine [Fintype ι] {z w : ι → k}
    {T : Matrix (Unit ⊕ ι) (Unit ⊕ ι) k}
    (row : divisionVec z = divisionVec w ᵥ* T) :
    z = (T.submatrix Sum.inr Sum.inr)ᵀ *ᵥ w + (fun j => -T (.inl ()) (.inr j)) := by
  funext j
  have eq := congrFun row (.inr j)
  simp only [divisionVec, Matrix.vecMul, dotProduct, Fintype.sum_sum_type,
    Fintype.sum_unique, Sum.elim_inl, Sum.elim_inr, one_mul,
    neg_mul, Finset.sum_neg_distrib] at eq
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Matrix.submatrix_apply]
  rw [neg_eq_iff_eq_neg.mp eq, neg_add_rev, neg_neg]
  simp_rw [mul_comm (w _)]

end Row

variable {A : Type} [AddCommGroup A] {Y : A} {h N : ℕ}
    {m n : Mark h N Y} {T : Matrix (Unit ⊕ Fin h) (Unit ⊕ Fin h) (ZMod N)}

/-- Lift the division point with a specified source label. Its endpoint
supplies the local label and the row comparison. -/
def SourceDivisionRow (m n : Mark h N Y)
    (T : Matrix (Unit ⊕ Fin h) (Unit ⊕ Fin h) (ZMod N)) (z : Fin h → ZMod N) : Prop :=
  ∃ w, m.point z = n.point w ∧ divisionVec z = divisionVec w ᵥ* T

/-- The local label obtained by lifting the source preimage is forced
by the point. No cancellation of the cycle block is needed. -/
theorem SourceDivisionRow.point {w : Fin h → ZMod N}
    (row : SourceDivisionRow m n T (m.pull n w)) :
    m.point ((T.submatrix Sum.inr Sum.inr)ᵀ *ᵥ w + (fun j => -T (.inl ()) (.inr j))) =
      n.point w := by
  obtain ⟨v, hv, eq⟩ := row
  have e : v = w := n.injective (hv.symm.trans (m.point_pull n w))
  subst v
  rw [← divisionVec_affine eq]
  exact hv

/-- It suffices to lift the preimages of the target origin and the
target basis labels in the transported source marking. -/
theorem PathPoints.of_preimage_rows
    (base : SourceDivisionRow m n T (m.pull n 0))
    (cycles : ∀ i : Fin h, SourceDivisionRow m n T (m.pull n (Pi.single i 1))) :
    PathPoints m n T where
  origin := by simpa only [Matrix.mulVec_zero, zero_add] using base.point
  basis i := by
    have eq := (cycles i).point
    rw [Matrix.mulVec_single_one] at eq
    simp only [sub_eq_add_neg]
    exact eq

/-- A route lift starting at every source record supplies the two
tests, without any restriction on the choice of endpoint lift. -/
theorem PathPoints.of_source_rows
    (rows : ∀ z, SourceDivisionRow m n T z) : PathPoints m n T :=
  PathPoints.of_preimage_rows (rows _) (fun _ => rows _)

end SectionConjecture.LogBound.PeriodFlags
