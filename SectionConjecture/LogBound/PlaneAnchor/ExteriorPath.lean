import SectionConjecture.LogBound.PlaneAnchor.ExteriorLocation
import SectionConjecture.LogBound.PlaneAnchor.FamilyAxes
import SectionConjecture.LogBound.PlaneAnchor.LocalForm
import SectionConjecture.LogBound.PlaneAnchor.OrderedNodal

/-!
# Locate the common exterior path on either central slice

For trperiod, Lemma `lem:gen`, C2.12–16. Read the path in the original
projective model before applying the two subdivisions. The retained
part of either product excludes every labelled point.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source

open AlgebraicGeometry Topology Set PlaneEquation
open OAI.NumberTheory.Transcendence Analytic PeriodBounds MarkedSystems
open scoped unitInterval

variable {H J : Hall} {s₀ : H.Mark} {S : PlaneSpread H.A (H.loc s₀).toRingHom}
    {d : ℕ} {W : S.Source d} {r : W.Restriction J} {x : J.Pt}
    {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
    {e : B → J.A →+* ℂ} {p : B} {b : Terms d → J.A}
    {D : FamilyAxes r x e p b}

local notation "G" => ((S.o ⊕ S.a) ⊕ Unit)
local notation "F" => analyticPencil e (r.p.ψ ∘ W.a) b
local notation "par" => (B × (Terms d → ℂ) × ℂ)
local notation "fam" => localForm e (r.p.ψ ∘ W.a) b
local notation "pt" => J.seat x

/-- A lift to the product gives the two affine coordinates and excludes
all the nodes, including P. The underlying path is on the given spread. -/
theorem exterior_path {g : Terms d → ℂ} {U K V : Set par} {ρ u : ℝ}
    {Hc : Node.Chart.Cuts F (fun i : Option G => (D.chart i).chart g)
      U K ρ (fun _ => u) (fun _ => u)}
    {C₀ : Completion F U fam} {O : Type} [TopologicalSpace O]
    {P : Hc.Product (fun t : total U fam => t.val.1) C₀.j V O}
    {i : C(r.I.Z.pt pt, total U fam)} {h : (p, g, (0 : ℂ)) ∈ V}
    (Z : P.Slice ⟨(p, g, 0), h⟩ i)
    (image : ∀ z, (i z).val = ((p, g, 0), r.planeView x z))
    (he : e p = x.toRingHom) (γ : C(I, r.I.Z.pt pt)) (δ : C(I, O))
    (lift : ∀ t, Z.old (δ t) = γ t)
    (aff : ∀ t, PSpace.InChart (r.planeView x (γ t)) 1) :
    (∀ t, r.planeView x (γ t) ∈ (model (e p ∘ r.p.ψ ∘ W.a)).image
      (Sp.pt (RingHom.id ℂ))) ∧
    (∀ t j, ¬ PSpace.Rep (r.planeView x (γ t)) (triple false (cutCentre r e j p))) ∧
    ∀ t, P.AtPoint ⟨(p, g, 0), h⟩ (δ t)
      (PSpace.normVec 1 (r.planeView x (γ t)) 2, PSpace.normVec 1 (r.planeView x (γ t)) 0) := by
  have data (t : I) := C₀.central_location P (fun j => (D.chart j).valid g) Z (δ t)
    (show (i (Z.old (δ t))).val.2 = r.planeView x (γ t) by rw [lift, image]) (aff t)
  refine ⟨fun t => ?_, fun t => (data t).2, fun t => (data t).1⟩
  rw [he]
  exact r.planeView_mem x _

end SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source
