import OAI.NumberTheory.Transcendence.MixedTate.AV.FieldDescent
import SectionConjecture.LogBound.Extension.Algebraic
import SectionConjecture.LogBound.TorusCharts.PeriodTorsion

/-!
# The prime-to-2p centre of the universal vector extension

Trperiod 398–408. Descend complex division points to the algebraically
closed ground field. Use the period comparison of the universal
extension to meet an arbitrary nonempty Zariski open.
-/

set_option autoImplicit false

open SAV AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace SectionConjecture.LogBound.TorusCharts

open Vertical

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {N : ℕ}

/-- Descent preserves the order constraint and the underlying
scheme point of the complex torsion point. -/
theorem PeriodLine.rational {A : AGp (Sp k)} [AGp.ExpTheory]
    (hN : 0 < N) (hg : A.Good) (s : (Sp k).pt ℂ) (hb : A.Balanced s)
    (U : A.alg.X.Opens) (hu : (U : Set A.alg.X).Nonempty) :
    ∃ (t : A.ratPt) (m : ℕ), 0 < m ∧ m.Coprime N ∧ m • t = 0 ∧ t.val.support ∈ U := by
  obtain ⟨a, ha⟩ := A.exists_rat_mem hu U.2.isLocallyClosed
  have hs : (Sp.pt (RingHom.id k)).map s.toRingHom = s := by simp
  have supp (x : A.ratPt) : (A.map s.toRingHom hs x).val.support = x.val.support :=
    Scheme.pt.support_map _ _
  obtain ⟨x, m, hm, hp, hx, hxU⟩ := complex hN U hg hb (A.map _ hs a) (by rwa [supp])
  have : NeZero m := ⟨hm.ne'⟩
  obtain ⟨t, rfl⟩ := AGp.exists_map_of_division (n := m) s.toRingHom hs x 0
    (hx.trans (map_zero _).symm)
  refine ⟨t, m, hm, hp, A.map_field_injective s.toRingHom hs ?_, ?_⟩
  · rwa [map_nsmul, map_zero]
  · rwa [supp] at hxU

/-- The final centre can be chosen after imposing any nonempty open
condition on the total space of the universal vector extension. -/
theorem torsionCentre [Algebra.IsAlgebraic ℚ k] {G : AbVar k} {n : ℕ}
    (V : Universal G n) (hN : 0 < N) (U : V.E.total.alg.X.Opens)
    (hu : (U : Set V.E.total.alg.X).Nonempty) :
    ∃ (t : V.E.total.ratPt) (m : ℕ), 0 < m ∧ m.Coprime N ∧ m • t = 0 ∧ t.val.support ∈ U := by
  let := AGp.ExpTheory.assembled
  let := AGp.GeometryTheory.assembled
  let s := Sp.pt (IsAlgClosed.lift (R := ℚ) (S := k) (M := ℂ)).toRingHom
  exact PeriodLine.rational hN (V.E.good (model_abVar G).semi.good) s (V.balanced s) U hu

end SectionConjecture.LogBound.TorusCharts
