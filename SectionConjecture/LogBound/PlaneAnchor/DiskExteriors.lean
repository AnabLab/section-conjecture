import SectionConjecture.LogBound.PlaneAnchor.AxisDomains
import SectionConjecture.LogBound.PlaneAnchor.AxisImages
import SectionConjecture.LogBound.PlaneAnchor.OutsideImages

/-!
# The two normalized exteriors on the completed fibre

For trperiod, Lemma `lem:gen`, C2.12–16. Remove open disks on each
normalization component. Both maps back to the product exterior are
determined by their projective images. On the line, every point of each
boundary circle has the prescribed lower angular coordinate.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source.AxisDomains

open AlgebraicGeometry CategoryTheory Filter Topology Metric Set Smoothing PlaneEquation
open OAI.NumberTheory.Transcendence Analytic PeriodBounds MarkedSystems

variable {H J : Hall} {s₀ : H.Mark} {S : PlaneSpread H.A (H.loc s₀).toRingHom}
    {d : ℕ} {W : S.Source d} {r : W.Restriction J} {x : J.Pt}
    {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
    {e : B → J.A →+* ℂ} {p : B} {b : Terms d → J.A}
    {D : FamilyAxes r x e p b} (A : AxisDomains D) {u : ℝ}

local notation "G" => ((S.o ⊕ S.a) ⊕ Unit)
local notation "pt" => J.seat x

/-- No point of the retained part is identified with a deleted point,
even at an attachment to the other component. -/
theorem avoids (hu : 0 < u) :
    (∀ y ∈ (A.curveDisks u)ᶜ, (r.I.c ≫ r.I.π).an pt y ∉ A.deleted u) ∧
    (∀ y ∈ (A.lineDisks u)ᶜ, (r.I.l ≫ r.I.π).an pt y ∉ A.deleted u) := by
  obtain ⟨hc, hl⟩ := r.I.outside_images pt (U := A.curveDisks u) (V := A.lineDisks u)
    (fun y h => mem_iUnion.mpr ⟨⟨y, h⟩, 0, mem_ball_self hu, (A.c ⟨y, h⟩).center⟩)
    (fun y h => mem_iUnion.mpr ⟨⟨y, h⟩, 0, mem_ball_self hu, (A.k ⟨y, h⟩).center⟩)
  exact ⟨fun _ h hy => h (hc.subset hy), fun _ h hy => h (hl.subset hy)⟩

variable {O : Type} [TopologicalSpace O]

/-- Both inclusions into the exterior, with the same map to the central fibre. -/
structure Exteriors (u : ℝ) (old : C(O, r.I.Z.pt pt)) (label : Option G × Bool → Circle → O) where
  curve : C(↥((A.curveDisks u)ᶜ), O)
  line : C(↥((A.lineDisks u)ᶜ), O)
  curve_eq : ∀ y, old (curve y) = (r.I.c ≫ r.I.π).an pt y.val
  line_eq : ∀ y, old (line y) = (r.I.l ≫ r.I.π).an pt y.val
  seam : ∀ a (z : Circle) (y : ↥((A.lineDisks u)ᶜ)),
    y.val = (A.k (A.line a)).map (u * (z : ℂ)) → line y = label (a.map Subtype.val, false) z

local notation "F" => analyticPencil e (r.p.ψ ∘ W.a) b
local notation "par" => (B × (Terms d → ℂ) × ℂ)

/-- Lift the component exteriors to the central slice of this product.
The lower coordinate on the line follows the positive circle. -/
theorem exteriors
    {g : Terms d → ℂ} {U K V : Set par} {ρ : ℝ}
    {Hc : Node.Chart.Cuts F (fun i : Option ((S.o ⊕ S.a) ⊕ Unit) => (D.chart i).chart g)
      U K ρ (fun _ => u) (fun _ => u)}
    {f : par → Terms d → ℂ} {C₀ : Completion F U f} {i : C(r.I.Z.pt pt, total U f)}
    {P : Hc.Product (fun t : total U f => t.val.1) C₀.j V O}
    {h : (p, g, (0 : ℂ)) ∈ V} (L : P.Slice ⟨(p, g, 0), h⟩ i)
    [CompactSpace O] [T2Space (r.I.Z.pt pt)]
    (image : ∀ y, (i y).val = ((p, g, 0), r.planeView x y))
    (hu : 0 < u) (read : ∀ z ∈ closedBall (0 : ℂ) u, A.Reads g z) :
    Nonempty (A.Exteriors (O := O) u L.old P.label) := by
  have cut := L.axis_images image (r.planeView_injective x) hu
    (fun j z hz => (read z (ball_subset_closedBall hz)).lower_image j hz)
    (fun j z hz => (read z (ball_subset_closedBall hz)).upper_image j hz)
  obtain ⟨hc, hl⟩ := A.avoids hu
  obtain ⟨c, ec⟩ := L.outside ((r.I.c ≫ r.I.π).an pt) _ _ cut hc
  obtain ⟨l, el⟩ := L.outside ((r.I.l ≫ r.I.π).an pt) _ _ cut hl
  refine ⟨⟨c, l, ec, el, fun a z y hy => ?_⟩⟩
  have le : (u : ℂ) * (z : ℂ) ∈ closedBall (0 : ℂ) u := by
    simp [mem_closedBall, abs_of_pos hu]
  apply L.label_eq image
  rw [el, hy]
  simpa only [Node.Chart.Cuts.point, Node.Chart.lower, zero_mul, zero_div] using
    (read _ le).line a

end SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source.AxisDomains
