import SectionConjecture.LogBound.MarkedTransfer.Logarithms
import SectionConjecture.LogBound.MarkedTransfer.Point
import SectionConjecture.LogBound.MarkedTransfer.Vertical
import SectionConjecture.LogBound.MarkedTransfer.Least

/-!
# A fixed coefficient condition for the whole tuple

Sections 12 and 17.3. Transport the ordinary algebraic centre
to the receiver using its original input and the equality
of the projected points.
-/

namespace SectionConjecture.LogBound.MarkedTransfer

noncomputable section

open SAV Filter Topology OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV Vertical Division Complexity Equations JetHeight
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open Projection.Geometry CategoryTheory AlgebraicGeometry Limits
attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k]
  [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {P : Projector G p} {l : o.Charts P} {s : l.Multiple} {D : s.Ring c}
  {σ ρ : Type} {u : σ → l.T.R} {z : ρ → l.T.R} {T : Tower l.sectionAtZero u}
  {α : Rate T.forms} {K : IntermediateField ℚ k} {e : ℕ}
  (H : D.ListOnOpen z α K e)

/-- The scalar transport needed for (12.5). A single finite
coefficient condition suffices for every enlarged model, point,
embedding and dyadic depth. No field of definition for the
complex logarithms is used. -/
def Controls (W : Finset k) : Prop :=
  ∀ (D' : s.Ring c), D.S ≤ D'.S →
    ∀ (ψ : k →+* ℂ_[p]), (∀ a ∈ W, ψ a = algebraMap k ℂ_[p] a) →
    (∀ b : P.F, ψ (P.incl b) = (b : ℂ_[p])) →
    ∀ (f : D'.S →ₐ[k] k) (g : D'.S →ₐ[k] ℂ_[p]), D'.restrict g H.avoid ≠ 0 →
    (∀ b, ψ (f (D'.inputSlot b)) = g (D'.inputSlot b)) →
    ∀ (r : ℕ) (q : l.T.R →ₐ[k] k) (q' : l.T.R →ₐ[k] ℂ_[p]),
      2 ^ r • l.T.toChart.point q = l.T.toChart.point (f.comp D'.projected) →
      2 ^ r • l.T.toChart.point q' = l.T.toChart.point (g.comp D'.projected) →
      T.Allowed r q →
      Spec.map (CommRingCat.ofHom ψ) ≫ (Additive.toMul (l.T.toChart.point q)).left ≫
          pullback.fst P.A.sch.hom (ground P) =
        (Additive.toMul (down P (l.T.toChart.point q'))).left →
        ψ ∘ ((D'.evaluate f z).divide l.sectionAtZero (2 ^ r) q).entries u =
          ((D'.evaluate g z).divide l.sectionAtZero (2 ^ r) q').entries u

/-- Choose the coefficient list before all enlarged models and
all division levels. -/
theorem transport [Finite σ] [Finite ρ] : ∃ W, Controls H W := by
  classical
  obtain ⟨Y, hY⟩ := logarithms H
  obtain ⟨X, hX⟩ := projected P l.T.toChart (Set.finite_range u).toFinset
  refine ⟨X ∪ Y ∪ α.finite.toFinset, ?_⟩
  intro D' hd ψ hw hf f g hg h r q q' hq hq' ha he
  have hx := hX ψ (fun a h => hw a (Finset.mem_union_left _
    (Finset.mem_union_left Y h))) hf q q' he
  obtain ⟨hz, hv⟩ := hY D' hd ψ (fun a h => hw a (Finset.mem_union_left _
    (Finset.mem_union_right X h))) f g hg h
  exact divided α ψ (fun a h => hw a (Finset.mem_union_right _
    (α.finite.mem_toFinset.mpr h))) (D'.evaluate f z) q (D'.evaluate g z) q' hq hq' ha
    (fun j => hx (u j) ((Set.finite_range u).mem_toFinset.mpr (Set.mem_range_self j))) hz hv

end
end SectionConjecture.LogBound.MarkedTransfer
