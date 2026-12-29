import SectionConjecture.LogBound.PlaneAnchor.DiskExteriors
import SectionConjecture.LogBound.PlaneAnchor.CentralSlice

/-!
# Place the normalized disks in the chosen projective family

For trperiod, Lemma `lem:gen`, C2.12–16, use the original comparison
with the descended plane model. This provides both the exterior for
the loop construction and the central comparison for the radial sweep.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source.AxisDomains

open AlgebraicGeometry CategoryTheory Topology Metric Set PlaneEquation
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Tangent

variable [Current] {H J : Hall} {s₀ : H.Mark} {S : PlaneSpread H.A (H.loc s₀).toRingHom}
    {d : ℕ} {W : S.Source d} {r : W.Restriction J} {x : J.Pt}
    {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
    {e : B → J.A →+* ℂ} {p : B} {b : Terms d → J.A}
    {D : FamilyAxes r x e p b} (A : AxisDomains D) {u : ℝ}
    {ι : Type} [Finite ι] {y : ι → J.A}
    {q : SFT.Cart (Sp.map r.p.ψ) r.I.Z (model W.a).sft} (L : PencilFamily y b q)

local notation "F" => analyticPencil e (r.p.ψ ∘ W.a) b
local notation "par" => (B × (Terms d → ℂ) × ℂ)
local notation "fam" => localForm e (r.p.ψ ∘ W.a) b

set_option maxHeartbeats 400000 in
/-- The same inclusion reads both the normalized components and the
original projective family at the central parameter. -/
theorem placed_disks
    {g : Terms d → ℂ} {U K V : Set par} {ρ : ℝ}
    {Hc : Node.Chart.Cuts F (fun i : Option ((S.o ⊕ S.a) ⊕ Unit) => (D.chart i).chart g)
      U K ρ (fun _ => u) (fun _ => u)}
    {C₀ : Completion F U fam} {O : Type} [TopologicalSpace O] [CompactSpace O]
    (P : Hc.Product (fun t : total U fam => t.val.1) C₀.j V O)
    [T2Space (r.I.Z.pt (J.seat x))]
    (hq : q.hom = r.z.hom ≫ W.m.hom.hom) (he : e p = x.toRingHom)
    (h : (p, g, (0 : ℂ)) ∈ V) (hu : 0 < u)
    (read : ∀ z ∈ closedBall (0 : ℂ) u, A.Reads g z) :
    ∃ (i : C(r.I.Z.pt (J.seat x), total U fam)) (Z : P.Slice ⟨(p, g, 0), h⟩ i),
      (∀ z, (i z).val = ((p, g, 0), r.planeView x z)) ∧
      (∀ z : r.I.Z.pt (J.seat x), (i z).val.2 =
        (model (pencil L.P (r.p.ψ ∘ W.a) b)).j.pt (L.central.hom.pt z.val)) ∧
      Nonempty (A.Exteriors (O := O) u Z.old P.label) := by
  obtain ⟨i, emb, im, proj, comp⟩ := L.central_slice e x he (Hc.sub (P.sub h))
  obtain ⟨Z⟩ := P.slice C₀.embed.injective C₀.base ⟨(p, g, 0), h⟩ i emb im
  have image (z) : (i z).val = ((p, g, 0), r.planeView x z) := by
    rw [proj, hq, Scheme.pt.pt_comp]
    rfl
  exact ⟨i, Z, image, fun z => congrArg Prod.snd (comp z), A.exteriors Z image hu read⟩

end SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source.AxisDomains
