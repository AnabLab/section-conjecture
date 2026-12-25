import SectionConjecture.LogBound.TapPrices.Track

/-!
# An actual metric point for every tested presentation

Section 16. Extend the partially defined map from tests to the
origin component by the origin elsewhere. For every measured pair
prove membership for both points and compute their actual distance.
-/

namespace SectionConjecture.LogBound.TapPrices

noncomputable section
open Matrix
open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation
open PadicSchanuel.LocalWeights PadicSchanuel.LocalWeights.UltrametricAbsoluteValue
open PadicSchanuel.LatticeGeometry Schanuel.ShiftedLattice
open OAI.Analysis Filter
open scoped Classical ValuedScan
open ValuedCenter

open PeriodBounds Schanuel.Circuit FlagTests TapTemplates
open scoped Topology

variable [OperatorBounds] [HasFullValueGroup] {ι : Type} {b : ChargeScale ι}
    {k : DenseValueField} (s : ι → Side) (p : ∀ i, NonarchimedeanPrice ℂ (b.t i))
    {X : Safe (b.frost k)}

local notation "C₀" => PriceSystem.frost b k s p

section
variable {η : Type} {V : ValuedEnvironment η} {D : Reg η}
    [ValuedLatticeLaws]

/-- The centered lattice belongs to the finite-distance component. -/
def Here (r : ValuedPresentation V D.bulk D) : Prop :=
  Same (originₚ V D) (center r.lat)

/-- A total function on presentations, including any untested ones. -/
def realize (r : ValuedPresentation V D.bulk D) : ValuedOriginComponent V D :=
  if h : Here r then ⟨_,h⟩ else valuedComponentOrigin V D

omit [OperatorBounds] in
/-- The extension agrees on its domain of definition. -/
theorem Here.realized {r : ValuedPresentation V D.bulk D} (h : Here r) :
    (realize r).val = center r.lat := by
  rw [realize, dite_eq_left h]

end

variable {R S : ∀ i, Tests (X i)} {r t : ValuedPresentation (b.envₚ s p) X.bulk X}

/-- Agreement with an existing realization in the price space. -/
theorem point {x : Hall C₀ X} (hx : Shows x R) (hr : TapTemplates.Represents r R) :
    Here r ∧ realize r = x.point := by
  have e := value s p hx hr
  have h : Here r := by
    unfold Here
    rw [← e]
    exact x.point.same
  exact ⟨h, Component.ext (h.realized.trans e.symm)⟩

/-- The measured distance belongs to the actual, canonically
centered, unmarked presentations. -/
theorem measured {d : ℝ} (h : Pair C₀ X R S d)
    (hr : TapTemplates.Represents r R) (ht : TapTemplates.Represents t S) :
    Here r ∧ Here t ∧ dist (realize r) (realize t) ^ 2 = d := by
  obtain ⟨x, y, hx, hy, _, e⟩ := h
  obtain ⟨ar,er⟩ := point s p hx hr
  obtain ⟨at',et⟩ := point s p hy ht
  exact ⟨ar, at', by rw [er, et]; exact e⟩

end
end SectionConjecture.LogBound.TapPrices
