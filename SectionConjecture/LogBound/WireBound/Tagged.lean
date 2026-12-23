import SectionConjecture.LogBound.WireBound.Wire

/-!
# The actual two branches of a wire switch

[S], Proposition `prop:cloud-templates`, at the finite place.
Here the first tag holds the shifted input and the second holds
the baseline. Extract the two matrices on the same tagged layout.
-/

open Matrix

namespace SectionConjecture.LogBound.WireBound

noncomputable section

open OAI.NumberTheory.Transcendence
open Tensor Tensor.Flat Schanuel Schanuel.Presentation
open PadicSchanuel.LocalWeights PadicSchanuel.LocalWeights.UltrametricAbsoluteValue
open OAI.Analysis
open scoped Classical Kronecker

open Schanuel.ShiftedLattice Filter WireTensor

variable [HasFullValueGroup]

variable (X : Type) [Fintype X] [Nonempty X] [DecidableEq X]

/-- Presentation of a switch with baseline at `a` and shifted wire at `b`. -/
abbrev tagged (a b t s : ℝ) : PP X :=
  ((PP.wire b X).shiftₚ t s).merge (PP.wire a X) 1

/-- The two port layouts for the binary sum. -/
abbrev legs (a b t s : ℝ) : Bool → PortLayout :=
  PP.pairLayout ((PP.wire b X).shiftₚ t s) (PP.wire a X)

/-- Keep the output rows of the tagged sum. -/
abbrev hub (a b t s : ℝ) : Gen X :=
  (tagged X a b t s).gen.rows _ Sum.inr_injective

/-- The radius of the tagged presentation does not depend on its score. -/
theorem radius (a b t s : ℝ) :
    (hub X a b t s).portLayout.rad ≤ max |b| |a| :=
  (PP.rad_sum_le ((PP.wire b X).shiftₚ t s) (PP.wire a X)).trans
    (max_le_max (PortLayout.rad_atom_le b X) (PortLayout.rad_atom_le a X))

/-- The zero-padded selector of either branch, with the common
output index type exposed. -/
def selector (a b t s : ℝ) : Bool → Matrix X (hub X a b t s).portLayout.port ℂ
  | false => PortLayout.tagOut (legs X a b t s) false
  | true => PortLayout.tagOut (legs X a b t s) true

/-- Both selectors cost zero, independent of the hub or wire size. -/
theorem selector_cost (a b t s : ℝ) (i : Bool) :
    ValuedColumnCost t (hub X a b t s).portLayout (.atom (if i then a else b) X)
      (selector X a b t s i) 0 := by
  cases i with
  | false => exact ValuedColumnCost.tagOut t (legs X a b t s) false
  | true => exact ValuedColumnCost.tagOut t (legs X a b t s) true

/-- The generator uses precisely the two scored selectors. -/
theorem matrix (a b t s : ℝ) :
    (hub X a b t s).mat =
      dilationₚ t s X * selector X a b t s false +
      (1 : Matrix X X ℂ) * selector X a b t s true := by
  apply Matrix.ext_of_mulVec_single
  intro j
  let v : (hub X a b t s).portLayout.port → ℂ := Pi.single j 1
  let z := (hub X a b t s).mat *ᵥ v
  have h : (tagged X a b t s).Sol v z := by
    ext (⟨_ | _, e⟩ | i)
    · exact Empty.elim e
    · exact Empty.elim e
    · rfl
  obtain ⟨x, hx, hz⟩ := (PP.sol_push
    (((PP.wire b X).shiftₚ t s).sum (PP.wire a X)) _
    (Surj.codiag (1 : Matrix X X ℂ)) v z).mp h
  rw [fromCols_mulVec, one_mulVec, one_mulVec] at hz
  rw [PP.sol_sum'] at hx
  obtain ⟨h₁, h₂⟩ := hx
  obtain ⟨y, hy, he⟩ :=
    (PP.sol_push (PP.wire b X) _ (Surj.dilationₚ t s X) _ _).mp h₁
  have wire_sol (c : ℝ) (w u : X → ℂ) (k : (PP.wire c X).Sol w u) : w = u := by
    have hw := (PP.sol_pp (Gen.wire c X) w u).mp k
    rwa [Gen.wire_mat, one_mulVec] at hw
  have hy' := wire_sol b _ _ hy
  have h₂' := wire_sol a _ _ h₂
  rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, one_mulVec]
  exact hz.symm.trans (congrArg₂ (· + ·)
    (he.symm.trans (congrArg (dilationₚ t s X *ᵥ ·) hy'.symm)) h₂'.symm)

end
end SectionConjecture.LogBound.WireBound
