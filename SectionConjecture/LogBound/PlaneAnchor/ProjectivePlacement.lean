import SectionConjecture.LogBound.PlaneAnchor.CentralSlice
import SectionConjecture.LogBound.PlaneAnchor.SheetPlacement
import SectionConjecture.LogBound.PlaneAnchor.TotalAffine

/-!
# Placing the actual projective fibre along a chosen marked ray

For C2.5 and C2.16 of trperiod, Lemma `lem:gen`. The mark of the
positive ray need only have the location of the logarithmic sheet.
Retain the projective image for the radial probe.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneEquation.PencilFamily

open AlgebraicGeometry CategoryTheory Set Topology
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Tangent

variable [Current] {J : Hall} {d : ℕ} {ι R : Type} [Finite ι] [CommRing R]
  {Z : SchFT J.A} {p : R →+* J.A} {a : Terms d → R}
  {z : ι → J.A} {b : Terms d → J.A}
  {q : SFT.Cart (Sp.map p) Z (model a).sft} (L : PencilFamily z b q)

open MvPolynomial Node Node.Chart.Cuts.Product
open OAI.AlgebraicGeometry.ZilberPink.Transport (splice)
open OAI.NumberTheory.Transcendence Betti PeriodBounds MarkedSystems GeometricFamilies

local notation "D" => L.P.star.U.H
local notation "Y" => model (L.P.star.loc.ψ ∘ pencil L.P (p ∘ a) b)

variable {B E O N : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [TopologicalSpace O]
    {e : B → J.A →+* ℂ} {h : B} {g : Terms d → ℂ}

local notation "par" => (B × (Terms d → ℂ) × ℂ)
local notation "coeff" => localForm e (p ∘ a) b

/-- Place all of the chosen fibre, with the same sheet inverse.
An arbitrary second mark over the same location is allowed. -/
theorem projective_placement [TracePurity]
    {A : Option E → Node.Chart B (Terms d → ℂ)}
    {u v c : Option E → ℂ} {U K V : Set par} {ρ : ℝ}
    {F : Pencil B (Terms d → ℂ)} {H : Node.Chart.Cuts F A U K ρ u v}
    {C₀ : Completion F U coeff}
    (P : H.Product (fun t : total U coeff => t.val.1) C₀.j V O)
    {f : N → par × ℂ × ℂ → ℂ}
    {R' : ∀ i, Reading (A i) h g f (u i) (v i) (c i)}
    {W : Set (par × ℂ)} {loc : ↥W → (D).Pt}
    (Z' : Sheets F R' (fun t : total U coeff => t.val.1) V (Y).sft loc)
    (w : ↥W) (s s' : (D).Mark) (same : (D).loc s = (D).loc s')
    (coord : L.P.coords ((D).loc s) =
      eval₂Hom (e w.val.1.1) (splice w.val.1.2.1 w.val.1.2.2))
    (lift : ∃ i : C((Y).sft.pt ((D).seat ((D).loc s')), total U coeff),
      (∀ y, (i y).val = (w.val.1, (Y).j.pt y.val)) ∧
      ∀ y h, Z'.map ⟨i y, h⟩ = y.val) :
    ∃ Q : Z'.Placement P w s, ∀ y, (Q.i y).val = (w.val.1, (Y).j.pt y.val) := by
  rw [← same] at lift
  obtain ⟨i, proj, inc⟩ := lift
  have read : ((Sp.map L.P.star.loc.ψ).pt ((D).seat ((D).loc s))).toRingHom ∘
      pencil L.P (p ∘ a) b = localForm e (p ∘ a) b w.val.1 := by
    change ((Sp.map _).pt (Sp.pt ((D).loc s).toRingHom)).toRingHom ∘ _ = _
    rw [Sp.map_pt, Sp.toRingHom_pt, Sp.toRingHom_pt]
    exact localForm_star L.P (p ∘ a) b _ coord
  obtain ⟨j, emb, im, rep⟩ := projective_slice _ L.generic ((D).seat ((D).loc s))
    (H.sub (P.sub (Z'.sub w))) read
  have eq : i = j := by
    apply ContinuousMap.ext
    intro y
    apply Subtype.ext
    rw [proj, rep, L.star_image]
  subst j
  obtain ⟨slice⟩ := P.slice C₀.embed.injective C₀.base (Z'.point w) i emb im
  have := L.smooth
  have := L.connected
  obtain ⟨-, -, paths, -⟩ := Smoothing.projective_curve_data (Y).sft L.dimension
    ((D).seat ((D).loc s))
  let x := slice.affine ((Z'.valid w none).some.cylinder.lift (0, 1))
  exact ⟨⟨i, slice, inc, fun j => (Z'.valid w j).some, x,
    fun y => PathConnectedSpace.somePath x y⟩, proj⟩

end SectionConjecture.LogBound.PlaneAnchor.PlaneEquation.PencilFamily
