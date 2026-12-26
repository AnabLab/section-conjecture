import SectionConjecture.LogBound.TorusSelection.GateShape
import SectionConjecture.LogBound.TorusCharts.ActualValues

/-!
# The translated chart on the fixed scalar registers

Trperiod 1129–1155, trmark 95–119, trrank 17–36 and 50–64. The
index separated on the translated cover supplies the anchor for
all repeated logarithms. The values at every point of the principal
open are independent of the additional output variables.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusSelection

noncomputable section

open SAV AV Vertical TorusCharts MvPolynomial GenericData
open OAI.NumberTheory.Transcendence
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared

attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Algebra.IsAlgebraic ℚ k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {X : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {c₀ : Counterexample G X m y} {c : c₀.Coordinates} {o : c₀.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {l : o.Charts f.π.toProjector}
  {U : ScalarOpen l.φ.W.family}

open Division MarkedWindows JointPlan.Centres Groups PeriodBounds
open scoped Classical

variable {N : ℕ} {K L' : Type} [Field K] [Field L']
  [Algebra (MvPolynomial (Fin f.π.a) U.C.R) K] [Algebra K L'] {B : Centre U N K L'}
  {J I H : Type} {D : B.Paths J I H} {σ : k →+* ℂ}
  (e : Setup l) (r : D.OnCover l.sectionAtZero (fun a : e.Y => a.val) σ)
  (i : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim))
  {A : Type} [CommRing A] [Algebra k A]

/-- The separated coordinate from the route construction stays
separated over all algebras on the principal open. -/
theorem actual_anchor (hi : IsUnit ((r.P.values.coord i).val - 1))
    (q : l.T.R →ₐ[k] A) (hq : IsUnit (q (actualValues r).den)) :
    IsUnit ((actualValues r).atPoint q hq (chartIndex.symm i) - 1) := by
  rw [actualValues_atPoint r q hq (chartIndex.symm i), Equiv.apply_symm_apply]
  simpa only [Values.atPoint, map_sub, map_one] using
    hi.map (Fractions.lift r.P.values.den q hq)

/-- The point part of the scalar output, followed by the algebraic
basis letter and the six physical slots. -/
def actualOutput (x : Tuple l.T e.Y f.π.a A)
    (hx : IsUnit (x.q (actualValues r).den)) (b : A) (u : Fin 6 → A) :
    Coding.OutputJets.output e.gatePoints → A :=
  Sum.elim (Sum.elim
    (Sum.elim (x.entries (fun a : e.Y => a.val)) ((actualValues r).atPoint x.q hx))
    (fun _ => b)) u

/-- Both changes, all the selectors and the polynomial equations on
the original slots at once. In particular every duplicate uses the
chosen separated coordinate. -/
theorem actual_gate (hi : IsUnit ((r.P.values.coord i).val - 1))
    (W : FI) (d : ℕ) {R : ℕ} (hR : 1 < R) (x : Tuple l.T e.Y f.π.a A)
    (hx : IsUnit (x.q (actualValues r).den)) (b : A) (u : Fin 6 → A) :
    let a := chartIndex.symm i
    let g := (actualPresentation r).slots e.Y f.π.a
    let z := x.entries (fun a : e.Y => a.val)
    let L := e.gateLayout W d hR a
    g.Defined z ∧ g.Solves z ((actualValues r).atPoint x.q hx) ∧
    ∀ T : PhysicalTape e.gatePoints (e.gateParameters W hR a) (Request (2 * f.π.a) d),
      T.coord = Equiv.refl (Coding.OutputJets.output e.gatePoints) →
      let value := actualOutput e r x hx b u ∘ T.coord.symm
      (∀ s, FinalReturns.tape L (T.base s) T.w T.r = T.step s) ∧
      (∀ j, value (L.shape.sel (.inl j)) = r.P.values.atPoint x.q hx (chartIndex j)) ∧
      ∀ j, IsUnit (value (L.shape.sel (.inr j)) - 1) := by
  intro a g z L
  refine ⟨(actualPresentation r).defined_slots x hx,
    (actualPresentation r).solves_slots x hx, ?_⟩
  intro T hT value
  obtain ⟨move, sel⟩ := e.gate_tape W d hR a T hT
  refine ⟨move, fun j => ?_, fun j => ?_⟩
  · refine (congrArg value (sel (.inl j))).trans ?_
    exact (congrArg (actualOutput e r x hx b u) (T.coord.symm_apply_apply _)).trans
      (actualValues_atPoint r x.q hx j)
  · have h : value (L.shape.sel (.inr j)) = (actualValues r).atPoint x.q hx a :=
      (congrArg value (sel (.inr j))).trans
        (congrArg (actualOutput e r x hx b u) (T.coord.symm_apply_apply _))
    exact h.symm ▸ actual_anchor e r i hi x.q hx

end
end SectionConjecture.LogBound.TorusSelection
