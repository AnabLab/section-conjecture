import SectionConjecture.LogBound.PlaneAnchor.DiskExteriors
import SectionConjecture.LogBound.PlaneAnchor.MarkedLabels

/-!
# The node and its two labels in every cut fibre

For trperiod, Lemma `lem:gen`, C2.5 and C2.12–16. The chart at its
origin gives the same marked incidence as the plane model. The two
curve endpoints and the lower line endpoint give the actual product
labels. Keep their order even when the free coefficients change.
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

variable {O : Type} [TopologicalSpace O]

local notation "F" => analyticPencil e (r.p.ψ ∘ W.a) b
local notation "par" => (B × (Terms d → ℂ) × ℂ)

open Node Smoothing.Necks
open scoped unitInterval

/-- The collapsed waist is the labelled node of the original model. -/
theorem placed_index
    {g : Terms d → ℂ} {U K V : Set par} {ρ : ℝ}
    {Hc : Node.Chart.Cuts F (fun i : Option ((S.o ⊕ S.a) ⊕ Unit) => (D.chart i).chart g)
      U K ρ (fun _ => u) (fun _ => u)}
    {f : par → Terms d → ℂ} {C₀ : Completion F U f} {i : C(r.I.Z.pt pt, total U f)}
    {P : Hc.Product (fun t : total U f => t.val.1) C₀.j V O}
    {h : (p, g, (0 : ℂ)) ∈ V} (D₀ : P.Slice ⟨(p, g, 0), h⟩ i)
    [CompactSpace O] [T2Space (r.I.Z.pt pt)]
    (image : ∀ y, (i y).val = ((p, g, 0), r.planeView x y))
    [TopologicalSpace (Option G)] [DiscreteTopology (Option G)]
    (he : e p = x.toRingHom) (labels : CutLabels r x)
    (c : ∀ j : Option G, ((D.chart j).chart g).Cylinder F (p, g, 0) u u (cone u u))
    (j : Option G) :
    placedNodes c D₀.affine j = r.I.i.an pt (labels.nodes j) := by
  apply r.planeView_injective x
  let z := (c j).lift (waistTime, 1)
  change r.planeView x (D₀.affine z) = _
  have a := D₀.affine_rep image z
  have hz : z.val = cutCentre r e j p :=
    ((c j).node (s := (waistTime, 1)) rfl).trans ((D.chart j).valid g).face.self_of_nhds.1
  rw [hz, cutCentre, he] at a
  exact a.unique (labels.reps j)

/-- The upper endpoint is on the curve at every node. -/
theorem curve_high
    {g : Terms d → ℂ} {U K V : Set par} {ρ : ℝ}
    {Hc : Node.Chart.Cuts F (fun i : Option ((S.o ⊕ S.a) ⊕ Unit) => (D.chart i).chart g)
      U K ρ (fun _ => u) (fun _ => u)}
    {f : par → Terms d → ℂ} {C₀ : Completion F U f} {i : C(r.I.Z.pt pt, total U f)}
    {P : Hc.Product (fun t : total U f => t.val.1) C₀.j V O}
    {h : (p, g, (0 : ℂ)) ∈ V} (D₀ : P.Slice ⟨(p, g, 0), h⟩ i)
    [CompactSpace O] [T2Space (r.I.Z.pt pt)]
    (image : ∀ y, (i y).val = ((p, g, 0), r.planeView x y))
    (E : A.Exteriors (O := O) u D₀.old P.label) (read : A.Reads g u)
    (j : Option G) (y : ↥((A.curveDisks u)ᶜ))
    (hy : y.val = (A.c (A.curve (.inl j))).map u) :
    E.curve y = P.label (j, true) 1 := by
  apply D₀.label_eq image
  rw [E.curve_eq, hy]
  simpa [Chart.Cuts.point, Chart.upper] using read.high j

/-- At a self-node the lower endpoint stays on the curve. -/
theorem curve_low
    {g : Terms d → ℂ} {U K V : Set par} {ρ : ℝ}
    {Hc : Node.Chart.Cuts F (fun i : Option ((S.o ⊕ S.a) ⊕ Unit) => (D.chart i).chart g)
      U K ρ (fun _ => u) (fun _ => u)}
    {f : par → Terms d → ℂ} {C₀ : Completion F U f} {i : C(r.I.Z.pt pt, total U f)}
    {P : Hc.Product (fun t : total U f => t.val.1) C₀.j V O}
    {h : (p, g, (0 : ℂ)) ∈ V} (D₀ : P.Slice ⟨(p, g, 0), h⟩ i)
    [CompactSpace O] [T2Space (r.I.Z.pt pt)]
    (image : ∀ y, (i y).val = ((p, g, 0), r.planeView x y))
    (E : A.Exteriors (O := O) u D₀.old P.label) (read : A.Reads g u)
    (j : {i // pencilSigns S i ≠ 1}) (y : ↥((A.curveDisks u)ᶜ))
    (hy : y.val = (A.c (A.curve (.inr j))).map u) :
    E.curve y = P.label (some j.val, false) 1 := by
  apply D₀.label_eq image
  rw [E.curve_eq, hy]
  simpa [Chart.Cuts.point, Chart.lower] using read.self j

/-- On the joining line the same label covers P and every attachment. -/
theorem line_low
    {g : Terms d → ℂ} {U K V : Set par} {ρ : ℝ}
    {Hc : Node.Chart.Cuts F (fun i : Option ((S.o ⊕ S.a) ⊕ Unit) => (D.chart i).chart g)
      U K ρ (fun _ => u) (fun _ => u)}
    {f : par → Terms d → ℂ} {C₀ : Completion F U f} {i : C(r.I.Z.pt pt, total U f)}
    {P : Hc.Product (fun t : total U f => t.val.1) C₀.j V O}
    {h : (p, g, (0 : ℂ)) ∈ V} (D₀ : P.Slice ⟨(p, g, 0), h⟩ i)
    (E : A.Exteriors (O := O) u D₀.old P.label)
    (j : Option {i // pencilSigns S i = 1}) (y : ↥((A.lineDisks u)ᶜ))
    (hy : y.val = (A.k (A.line j)).map u) :
    E.line y = P.label (j.map Subtype.val, false) 1 :=
  E.seam j 1 y (by simpa using hy)

end SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source.AxisDomains
