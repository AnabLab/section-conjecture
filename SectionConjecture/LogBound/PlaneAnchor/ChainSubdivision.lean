import SectionConjecture.LogBound.PlaneAnchor.CompleteReading
import SectionConjecture.LogBound.PlaneAnchor.PlaneChain
import SectionConjecture.LogBound.PlaneAnchor.MarkedPeriods

/-!
# The marked plane period on a common chain of arcs

Use the coordinate formulas of the original arcs for the de Rham readings.
For the rational duality test it suffices to add their readings on the
complete curve. Both calculations concern the same smooth representative.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneTest.MarkedPlane

open AlgebraicGeometry
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeometricFamilies Betti
open PlaneAnchor

variable {n : Type} [Fintype n] [DecidableEq n] {H : Hall} (P : MarkedPlane H n)
  {s : H.Mark} {Y : SchFT ℂ} (b : SFT.Cart (Sp.map (H.eval s)) Y P.V)
  (h : (Sp.map (H.eval s)).pt (Sp.pt (RingHom.id ℂ)) = Sp.pt (H.eval s))
  {k : n → ℕ} {F : ∀ i, n → Fin (k i) → ℝ → ℂ}

/-- The same affine coordinates and differentials on every piece of a row. -/
abbrev Row {l : ℕ} (f : n → Fin l → ℝ → ℂ) :=
  Clock.Chain (Y := Y) (b.hom.appTop.hom P.x) (b.hom.appTop.hom P.y)
    (b.hom.appTop.hom P.p) (b.hom.appTop.hom P.q) (fun j => b.hom.appTop.hom (P.A j)) f

variable [Smooth Y.π] [IsAffine Y.X]
  (gen : Function.Surjective (MvPolynomial.eval₂Hom (Sp.adj Y.π)
    ![b.hom.appTop.hom P.x, b.hom.appTop.hom P.y]))
  (hk : ∀ i, 0 < k i) (R : ∀ i, P.Row b (F i))
  (closed : ∀ i, (R i).vertex 0 = (R i).vertex (Fin.last (k i)))

include gen closed hk in
/-- The local representatives can be chosen independently of the global smooth loops
in the definition of the marked plane. Their rational readings fix the marking. -/
theorem subdivides_of_chains
    (dual : ∀ i j, ∃ c : (cochain ℚ (P.X.pt (Sp.pt (H.eval s)))).E 1,
      (cochain ℚ _).Cycle c ∧
      (cochain ℚ _).cl c = Cell.singleB _ ℚ 1 P.X (P.m.b s j) ∧
      (R i).reading ((P.j.an _).comp (b.an h)) c = if j = i then 1 else 0) :
    P.Subdivides s F := by
  let L : GeometricLoop (Cell.singleMap P.j) P.m s := {
    Y := Y
    smooth := inferInstance
    v := Cell.Along.singleCart b
    cart := Cell.Along.isCart_singleCart b
    h := h
    point := fun i => (R i).vertex 0
    path := fun i => Clock.join (R i).edge
    loop := fun i => Clock.loop (R i).edge (hk i) (closed i)
    hs := fun i => (R i).coords.smooth (hk i) gen (R i).analytic
    hp := fun i => Clock.loop_apply (R i).edge (hk i) (closed i)
    dual_rat := by
      intro i j
      obtain ⟨c, hc, hcl, hr⟩ := dual i j
      exact (P.complete_reading b h (R i).edge (hk i) (closed i) j hc hcl).trans hr
  }
  exact ⟨L, b, rfl, fun i => ⟨(R i).pieces (hk i)⟩⟩

include gen closed hk in
/-- In particular the rows can replace the original complete-fibre loops
by any sequence of arc replacements preserving their cocycle readings. -/
theorem subdivides_of_loops {x : n → P.X.pt (Sp.pt (H.eval s))}
    (L : ∀ i, Path (x i) (x i))
    (dual : ∀ i j, loopValue (L i) (Cell.singleB _ ℚ 1 P.X (P.m.b s j)) =
      if j = i then 1 else 0)
    (same : ∀ i (c : (cochain ℚ (P.X.pt (Sp.pt (H.eval s)))).E 1),
      (cochain ℚ _).Cycle c →
      (R i).reading ((P.j.an _).comp (b.an h)) c = pathEval (L i) c) :
    P.Subdivides s F := by
  refine P.subdivides_of_chains b h gen hk R closed fun i j => ?_
  obtain ⟨c, hc, he⟩ := Cx.cl_surj (Cell.singleB _ ℚ 1 P.X (P.m.b s j))
  refine ⟨c, hc, he, ?_⟩
  exact (same i c hc).trans ((loopValue_cl _ hc).symm.trans
    ((congrArg (loopValue (L i)) he).trans (dual i j)))

end SectionConjecture.LogBound.PlaneTest.MarkedPlane
