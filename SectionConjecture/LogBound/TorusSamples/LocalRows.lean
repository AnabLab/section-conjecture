import SectionConjecture.LogBound.TorusSamples.Reserved
import SectionConjecture.LogBound.TorusCharts.Equations

/-!
# The reserved equations at the genuine divided point

Trperiod 875–912. Vanishing is first checked in the algebraic
closure of the local field, including the additional torus slots.
Pass to the completion after descending the equations to F.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusSamples

noncomputable section

open SAV Filter Topology OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV SmallDivision Vertical Division Complexity Equations JetHeight
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open Projection.Geometry
attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k]
  [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}
  {σ ρ : Type} {u : σ → l.T.R} {z : ρ → l.T.R} {T : Tower l.sectionAtZero u}
  {α : Rate T.forms} {K : IntermediateField ℚ k} {e : ℕ}
  {H : D.ListOnOpen z α K e}

open OAI.NumberTheory.Transcendence.Groups JointPlan.Centres
open RationalJets
open scoped Classical

open TorusCharts Counterexample.Original.Charts MvPolynomial

variable {τ : Type} {V : TorusCharts.Values l.T τ} {P : V.Presentation u}
  [Finite σ] [Finite ρ] [Finite τ]
  {J : Finset (PadicAlgCl p)} {A : Patch T (PadicAlgCl p)} {B : Disk l.T ℂ_[p]}
  (hv : V.Fits B) (ha : Nested A B) (d : LocalData A z J s)
  (L : RationalRows.ListBound H (P.slots ρ f.π.a))

/-- The original point equations hold even after padding the list. -/
theorem reserved_vanish (n R : ℕ) (j) :
    aeval (input hv ha d n) (reservedRows L n R j) = 0 := by
  let W := Reserved.points (Slots σ ρ f.π.a) τ
  by_cases hj : j ∈ Set.range (position H τ W 1 1 R)
  · obtain ⟨i, rfl⟩ := hj
    rw [reserved_at]
    exact local_vanish hv ha d P H L n R i
  · rw [reserved_zero L W 1 1 n R hj, map_zero]

variable {F : Type} [Field F] (ι : F →+* k) {ψ : F →+* ℂ_[p]}

/-- Every lift of the same reserved equation vanishes at the completed
point under the specified embedding of F. -/
theorem reserved_eval (he : ψ = (algebraMap k ℂ_[p]).comp ι) (n R : ℕ) (j)
    (g : MvPolynomial (Slots σ ρ f.π.a ⊕ τ) F) (hg : map ι g = reservedRows L n R j) :
    eval₂ ψ (completion k p ∘ input hv ha d n) g = 0 := by
  have h := congrArg (completion k p) (reserved_vanish hv ha d L n R j)
  rw [map_zero, aeval_def] at h
  change (algebraMap (PadicAlgCl p) ℂ_[p]) (eval₂ _ _ _) = 0 at h
  rw [hom_eval₂, ← hg, eval₂_map] at h
  rw [he]
  exact h

end
end SectionConjecture.LogBound.TorusSamples
