import SectionConjecture.LogBound.GeneratingLine.OrderModel
import SectionConjecture.LogBound.TorusCharts.CentredSpread

/-!
# The torsion centre after adjoining the orderings

Trmark 95–119 and 155–186. All ordered lines, as well as
the original marking data, are read on the *same* final
spread. Additional regularity or unit tests may be specified
in the enlarged field before choosing the new centre.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.GeneratingLine

open SAV OAI.NumberTheory.Transcendence
open Vertical AV TorusCharts MvPolynomial

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k]
    {G : AbVar k} {g N : ℕ} {V : Universal G g} {U : ScalarOpen V.family}
    {K Ω : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω]
    [Algebra (MvPolynomial (Fin g) U.C.R) K]
    [IsFractionRing (MvPolynomial (Fin g) U.C.R) K]
    {E J : Type} [CommRing E] [Finite J] {T : J → Type} [∀ j, CommRing (T j)]
    (i : MvPolynomial (Fin g) U.C.R →+* E) (z : E →+* Ω)
    (a : ∀ j, E →+* T j) (x : ∀ j, T j →+* Ω)

/-- Choose the whole marking fibre on the common refinement,
retaining the full degree even if the list of lines is empty. -/
theorem order_centre {P : V.family.B k} (regular : U.At P) (hN : 0 < N)
    (hi : i.Etale) (hz : z.comp i = (algebraMap K Ω).comp (algebraMap _ K))
    (ha : ∀ j, (a j).Etale) (hx : ∀ j, (x j).comp (a j) = z) :
    ∃ L : IntermediateField K Ω, FiniteDimensional K L ∧
      ∀ t : Set L, t.Finite → ∃ H : Centre U N K L,
        Nonempty (OrderMaps i z a x H.M.scalar H.M.genericPoint) ∧
        t ⊆ Set.range H.M.e ∧ (∀ y ∈ t, y ≠ 0 → ∃ u : H.ringˣ, H.M.e u = y) ∧
        Nonempty H.Fibre ∧ Nat.card H.Fibre = Module.finrank K L := by
  obtain ⟨L, hL, s, hs, use⟩ := order_model i z a x hi hz ha hx
  refine ⟨L, hL, fun t ht => ?_⟩
  obtain ⟨H, reg, unit⟩ := Centre.choose regular hN K (s ∪ t) (hs.union ht)
  have pos : 0 < Nat.card H.Fibre := by rw [H.card]; exact Module.finrank_pos
  exact ⟨H, use H.M (Set.subset_union_left.trans reg), Set.subset_union_right.trans reg,
    fun y hy => unit y (.inr hy), (Nat.card_pos_iff.mp pos).1, H.card⟩

end SectionConjecture.LogBound.SeedEstimates.GeneratingLine
