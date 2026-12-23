import SectionConjecture.LogBound.SmallDivision.Dyadic
import SectionConjecture.LogBound.Extension.Division

/-!
# Small roots in the algebraic closure itself

For §12 the field of coordinates can be the algebraic closure of
ℚₚ. For each point and each regular function a finite extension of
the local field contains the coordinates of all multiples. This
extension need not contain the base field k.
-/

open SAV Filter Topology
open scoped TensorProduct

namespace SectionConjecture.LogBound.SmallDivision

open AV AV.Local

noncomputable section

variable {k : Type} [Field k] {L : Type} [NormedField L] [Algebra k L]
  {G : AbVar k} {O : OriginChart G}

open IsUltrametricDist

namespace Disk

variable [IsUltrametricDist L] (B : Disk O L)

open scoped Classical
open Vertical.Coefficients

/-- All multiples use the same coefficients of the addition law. -/
theorem stable (F : Type) [Field F] [Algebra F L] :
    ∀ᶠ S : Finset L in atTop, ∀ x : B.Point, Defined F B.s S x.val →
      ∀ n, Defined F B.s S (B.mult n x).val := by
  choose v e hv using B.A.repr
  have h : ∀ᶠ S : Finset L in atTop, Defined F B.s S (O.atZero L) :=
    (eventually_all_finset B.s).mpr fun a _ => eventually_mem F (O.atZero L a)
  have he : ∀ᶠ S : Finset L in atTop, ∀ a ∈ B.s, ∀ y z : O.R →ₐ[k] L,
      Defined F B.s S y → Defined F B.s S z → pair y z (v a) ∈ field F S :=
    (eventually_all_finset B.s).mpr fun a _ => product F B.spans (v a)
  filter_upwards [h, he, product F B.spans B.A.den] with S h₀ hn hd x hx n
  have h₁ : Defined F B.s S (B.mult 1 x).val := by rwa [B.mult_one]
  induction n with
  | zero => rwa [B.mult_zero]
  | succ n ih =>
    intro a ha
    rw [← B.sum x n 1, hv _ _ (B.den _ _)]
    exact (field F S).div_mem (hn a ha _ _ ih h₁) (pow_mem (hd _ _ ih h₁) (e a))

theorem defined (F : Type) [Field F] [Algebra F L] (x : B.Point) :
    ∀ᶠ S : Finset L in atTop, ∀ n, Defined F B.s S (B.mult n x).val := by
  have h : ∀ᶠ S : Finset L in atTop, Defined F B.s S x.val :=
    (eventually_all_finset B.s).mpr fun a _ => eventually_mem F (x.val a)
  filter_upwards [B.stable F, h] with S hh hx using hh x hx

theorem of_algebraic (F : Type) [NontriviallyNormedField F] [CompleteSpace F]
    [NormedAlgebra F L] [Algebra.IsAlgebraic F L] : B.CompleteMultiples := by
  intro x a
  obtain ⟨S, h, ha⟩ := ((B.defined F x).and (regular F B.spans a)).exists
  let E := field F S
  have : FiniteDimensional F E :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  have hc : IsComplete (E : Set L) :=
    completeSpace_coe_iff_isComplete.mp (FiniteDimensional.complete F E)
  exact ⟨_, hc, fun n => ha _ (h n)⟩

theorem padic {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)]
    (D : Disk O (PadicAlgCl p)) : D.CompleteMultiples :=
  D.of_algebraic ℚ_[p]

end Disk

end
end SectionConjecture.LogBound.SmallDivision
