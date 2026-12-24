import SectionConjecture.LogBound.SpecializedProjection.Selection

/-!
# Uniform local precision at a fixed list depth

Proposition 12.1 and Lemma 12.2. Bound the errors on any
additional fixed coordinates of the original algebra.
-/

namespace SectionConjecture.LogBound.MarkedLimits

noncomputable section

open SAV IntermediateField Filter Topology
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV Marking AffinePackets Fibres SmallDivision
open Counterexample.Coordinates.Prepared

attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}
  {B : Disk l.T ℂ_[p]} {W : Set (D.S → ℂ_[p])}
  {t i : ℕ}


open AV.Local

/-- Uniform on the original graph point and on all selected
representatives. The family of coordinates is fixed at the
list depth, before the common scale and the packet. -/
def Accurate (r : Stages f C₁) (D : s.Ring c) (z : Finset D.S) (i : ℕ) : Prop :=
  (∀ Q : D.Centre b (r.round.index i),
    Near z D.localPoint Q.ambient (Real.exp (-r.accuracy i / 2))) ∧
  ∀ g : D.S →ₐ[k] ℂ_[p], D.gap g ≤ Real.exp (-r.accuracy i) →
    Near z D.localPoint g (Real.exp (-r.accuracy i / 2))

/-- Repeated lifting does not introduce a factor equal to the
number of representatives. The same scale threshold suffices
for every closed point and every box at this depth. -/
theorem precise (r : Stages f C₁) (D : s.Ring c) (z : Finset D.S) :
    ∀ᶠ i in atTop, Accurate r D z i := by
  filter_upwards [D.precise z r.accuracy_grows, r.centre] with i hi h
  refine ⟨fun Q => hi Q.ambient ?_, hi⟩
  have he : Q.ambient ∘ D.inputSlot = b.model.point (r.round.index i) :=
    funext Q.entry
  rw [Counterexample.Original.Charts.Multiple.Ring.gap, he]
  exact h

end
end SectionConjecture.LogBound.MarkedLimits
