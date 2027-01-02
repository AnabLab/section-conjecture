import SectionConjecture.LogBound.PlaneAnchor.PlacedLabels
import SectionConjecture.LogBound.PlaneAnchor.PlacedLegs

/-!
# Affine paths and their endpoint labels on either marked product

For trperiod, Lemma `lem:gen`, C2.12–15. The paths are chosen on the
normalization and avoid the poles there. Their lifts use the labels
of the selected central slice, independently of the free coefficient.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source.AxisDomains
namespace NormalizedPaths

open AlgebraicGeometry CategoryTheory Metric Set Smoothing PlaneEquation
open OAI.NumberTheory.Transcendence Analytic PeriodBounds MarkedSystems
open scoped unitInterval

variable {H J : Hall} {s₀ : H.Mark} {S : PlaneSpread H.A (H.loc s₀).toRingHom}
    {d : ℕ} {W : S.Source d} {r : W.Restriction J} {x : J.Pt}
    {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
    {e : B → J.A →+* ℂ} {p : B} {b : Terms d → J.A}
    {D : FamilyAxes r x e p b} {A : AxisDomains D}
    {N : Type} [DecidableEq N] {M : ComponentBasis N (branchEnds r x ∪ atInfinity r x)}
    {u : ℝ} (T : A.NormalizedPaths M u)

local notation "G" => ((S.o ⊕ S.a) ⊕ Unit)
local notation "pt" => J.seat x

/-- The component representatives avoid both the nodes and infinity. -/
theorem component_inChart (i : N) (t : I) :
    PSpace.InChart (r.planeView x ((r.I.c ≫ r.I.π).an pt (T.component i t).val)) 1 := by
  by_contra h
  exact M.avoids i t (Or.inr h)

/-- All choices of the other end of the curve leg stay in the affine chart. -/
theorem curveArc_inChart (i : G) (j : Option G ⊕ {k // pencilSigns S k ≠ 1}) (t : I) :
    PSpace.InChart (r.planeView x ((r.I.c ≫ r.I.π).an pt (T.curveArc i j t).val)) 1 := by
  by_contra h
  exact (T.curve.outside (A.curve (.inl (some i))) (A.curve j) t).1 h

/-- The return along the joining line stays in the same affine chart. -/
theorem lineArc_inChart (i : {k // pencilSigns S k = 1}) (t : I) :
    PSpace.InChart (r.planeView x ((r.I.l ≫ r.I.π).an pt (T.lineArc i t).val)) 1 := by
  by_contra h
  exact (T.line.outside (A.line none) (A.line (some i)) t).1 h

local notation "F" => analyticPencil e (r.p.ψ ∘ W.a) b
local notation "par" => (B × (Terms d → ℂ) × ℂ)

variable {O : Type} [TopologicalSpace O] {g : Terms d → ℂ}
    {U K V : Set (B × (Terms d → ℂ) × ℂ)} {ρ : ℝ}
    {Hc : Node.Chart.Cuts (analyticPencil e (r.p.ψ ∘ W.a) b)
      (fun i : Option ((S.o ⊕ S.a) ⊕ Unit) => (D.chart i).chart g)
      U K ρ (fun _ => u) (fun _ => u)}
    {f : (B × (Terms d → ℂ) × ℂ) → Terms d → ℂ}
    {C₀ : Completion (analyticPencil e (r.p.ψ ∘ W.a) b) U f}
    {i : C(r.I.Z.pt (J.seat x), total U f)}
    {P : Hc.Product (fun t : total U f => t.val.1) C₀.j V O}
    {h : (p, g, (0 : ℂ)) ∈ V} (Z : P.Slice ⟨(p, g, 0), h⟩ i)

/-- The curve leg starts on the upper rim. Its target is the upper
rim of the tree node for a joining edge, and its own lower rim for
a self-edge. -/
theorem curveArc_labels [CompactSpace O] [T2Space (r.I.Z.pt pt)]
    (image : ∀ y, (i y).val = ((p, g, 0), r.planeView x y))
    (E : A.Exteriors (O := O) u Z.old P.label)
    (read : ∀ z ∈ closedBall (0 : ℂ) u, A.Reads g z) (j : G) :
    (E.curve.comp (T.curveArc j (legEnd S j))) 0 = P.label (some j, true) 1 ∧
    (E.curve.comp (T.curveArc j (legEnd S j))) 1 =
      P.label (if pencilSigns S j = 1 then (none, true) else (some j, false)) 1 := by
  have hu : A.Reads g u := read u (by simp [mem_closedBall, abs_of_pos T.positive])
  simp only [ContinuousMap.comp_apply]
  refine And.intro ?_ ?_
  · exact A.curve_high Z image E hu (some j) (T.curveArc j (legEnd S j) 0)
      (T.curve.ext (A.curve (.inl (some j))) (A.curve (legEnd S j))).source
  by_cases hj : pencilSigns S j = 1
  · have he : legEnd S j = .inl none := by simp [legEnd, hj]
    rw [ite_eq_left hj, he]
    exact A.curve_high Z image E hu none (T.curveArc j (.inl none) 1)
      (T.curve.ext (A.curve (.inl (some j))) (A.curve (.inl none))).target
  · have he : legEnd S j = .inr ⟨j, hj⟩ := by simp [legEnd, hj]
    rw [ite_eq_right hj, he]
    exact A.curve_low Z image E hu ⟨j, hj⟩ (T.curveArc j (.inr ⟨j, hj⟩) 1)
      (T.curve.ext (A.curve (.inl (some j))) (A.curve (.inr ⟨j, hj⟩))).target

/-- The line leg runs from the lower tree rim to the lower attachment rim. -/
theorem lineArc_labels (E : A.Exteriors (O := O) u Z.old P.label)
    (j : {k // pencilSigns S k = 1}) :
    (E.line.comp (T.lineArc j)) 0 = P.label (none, false) 1 ∧
    (E.line.comp (T.lineArc j)) 1 = P.label (some j.val, false) 1 := by
  simp only [ContinuousMap.comp_apply]
  exact ⟨A.line_low Z E none (T.lineArc j 0) (T.line.ext (A.line none) (A.line (some j))).source,
    A.line_low Z E (some j) (T.lineArc j 1) (T.line.ext (A.line none) (A.line (some j))).target⟩

end NormalizedPaths
end SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source.AxisDomains
