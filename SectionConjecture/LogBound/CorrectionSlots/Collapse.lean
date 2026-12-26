import SectionConjecture.LogBound.Coding.OutputTape

/-!
# Setting unused encoder variables to one

Pocode 148–193 and Proof-ScalarJunction. Collect equal exponents
after setting the unwanted letters to one. The polynomial norm
cannot increase and every surviving exponent comes from one
of the original terms.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.Coding.OutputJets

noncomputable section

open OAI.NumberTheory.Transcendence Groups PadicSchanuel Encoding EncodingParameters PolyAction
open Equations.Jet JointPlan.Centres FactorialColumns MvPolynomial Finset
open scoped Classical OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {V : FI} {n : ℕ}

/-- Drop the exponents at a chosen set of letters. -/
def drop (S : Set (ThetaLimit n)) (m : Exponent n) : Exponent n :=
  Finsupp.equivFunOnFinite.symm (fun idx => if idx ∈ S then 0 else m idx)

theorem drop_apply (S : Set (ThetaLimit n)) (m : Exponent n) (idx : ThetaLimit n) :
    drop S m idx = if idx ∈ S then 0 else m idx := rfl

theorem drop_le (S : Set (ThetaLimit n)) (m : Exponent n) : drop S m ≤ m := by
  intro idx
  rw [drop_apply]
  split <;> simp

/-- Specialize just these letters, retaining the original alphabet. -/
def collapse (S : Set (ThetaLimit n)) (u : IntegerEncodingPolynomial n) :
    IntegerEncodingPolynomial n :=
  AddMonoidAlgebra.mapDomain (drop S) u

theorem collapse_support {S : Set (ThetaLimit n)} {u : IntegerEncodingPolynomial n}
    {m : Exponent n} (hm : m ∈ (collapse S u).support) :
    ∃ s ∈ u.support, drop S s = m :=
  mem_image.mp (Finsupp.mapDomain_support (f := drop S) (s := AddMonoidAlgebra.coeff u) hm)

theorem collapse_norm (S : Set (ThetaLimit n)) (u : IntegerEncodingPolynomial n) :
    ‖collapse S u‖ ≤ ‖u‖ := by
  have he : collapse S u =
      ∑ m ∈ u.support, monomial (drop S m) (AddMonoidAlgebra.coeff u m) := by
    ext idx
    change Finsupp.mapDomain (drop S) (AddMonoidAlgebra.coeff u) idx =
      AddMonoidAlgebra.coeff (∑ m ∈ u.support, monomial (drop S m)
        (AddMonoidAlgebra.coeff u m)) idx
    rw [Finsupp.mapDomain_apply, coeff_sum]
    unfold Finsupp.sum
    exact sum_congr rfl fun m _ => by simp only [coeff_monomial, Finsupp.single_apply]
  rw [he]
  refine (norm_sum_le ..).trans ?_
  simp only [norm_monomial]
  rw [norm_eq_sum u]

end
end SectionConjecture.LogBound.Coding.OutputJets
