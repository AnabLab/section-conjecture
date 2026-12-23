import SectionConjecture.LogBound.SpecializedProjection.Completion
import SectionConjecture.LogBound.SpecializedProjection.Selection

/-!
# Supply of samples for the two successive divisions

Proposition 12.1 (`prop:two`). The coefficient field and cost in
binary digits are fixed independently of the stage. We can restrict
to any one prescribed neighborhood of the original tuple, for
example the locus on which the pivot of Lemma 12.2 is nonzero.
-/

open Topology
open SAV IntermediateField Filter
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds

namespace SectionConjecture.LogBound.Counterexample.Coordinates.Prepared.Stages

open AV Marking AffinePackets Fibres

noncomputable section

attribute [local instance] completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}

open Projection.Geometry

open SmallDivision AV.Local

/-- Start from the actual local data and allow further fixed arithmetic
coefficients before determining the binary index. Only the value of
the successful stage varies with the open conditions. -/
theorem Affine.supply [CharZero k] [Algebra.IsAlgebraic ℚ k] (ha : r.Affine)
    {σ α : Type} {u : σ → l.T.R} {T : Division.Tower l.sectionAtZero u}
    {z : α → l.T.R} {J : Finset (PadicAlgCl p)} {A : Patch T (PadicAlgCl p)}
    {B : Disk l.T ℂ_[p]} (h : Original.Charts.Nested A B)
    (a : Original.Charts.LocalData A z J s)
    (E₀ : IntermediateField f.π.F ℂ_[p]) [FiniteDimensional f.π.F E₀] :
    ∃ (D : s.Ring c) (E : IntermediateField f.π.F ℂ_[p]) (d : ℕ),
      FiniteDimensional f.π.F E ∧ E₀ ≤ E ∧
      ∀ W ∈ 𝓝 (D.localPoint : D.S → ℂ_[p]),
        ∀ᶠ i in atTop, Nonempty (r.Selected E D B W d i) := by
  obtain ⟨D, ⟨F⟩⟩ := Original.Charts.Multiple.Ring.with_chart s c
  obtain ⟨H⟩ := D.tests F
  obtain ⟨E, hE, he, hc⟩ := H.enlarge E₀
  let d := Module.finrank f.π.F E * s.M
  refine ⟨D, E, d, hE, he, fun W hW => ?_⟩
  exact ha.select H hc (Nat.lt_two_pow_self (n := d)).le B (h.small a D) hW


end
end SectionConjecture.LogBound.Counterexample.Coordinates.Prepared.Stages
