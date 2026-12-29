import SectionConjecture.LogBound.PlaneAnchor.ExteriorTests
import SectionConjecture.LogBound.PlaneAnchor.LoopSheets

/-!
# Exterior rows on every lift in one parameter neighbourhood

For trperiod, Lemma `lem:gen`, C2.12–15. The comparison on the exterior
uses a neighbourhood in the cut product. Take its preimage in the family
before quantifying over the lifts of logarithmic time. No upper bound on
their imaginary or real parts is needed.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneTest.MarkedPlane

open AlgebraicGeometry PlaneAnchor Node NeckBlocks Smoothing Necks
open OAI.NumberTheory.Transcendence Betti PeriodBounds MarkedSystems GeometricFamilies
open scoped unitInterval

variable {D : Hall} {E B O OC OJ X : Type} [TopologicalSpace (Option E)]
    [DiscreteTopology (Option E)] [TopologicalSpace O] [TopologicalSpace X]
    [TopologicalSpace OC] [TopologicalSpace OJ]
    [Fintype E] [DecidableEq E] [Fintype B] [DecidableEq B]
    (P : MarkedPlane D (E ⊕ B ⊕ E))
    {s₀ s s' : D.Mark} {t : I} {a : C(OC, O)} {b : C(OJ, O)}
    {join : E → Prop}
    {S G : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {p : S} {g : G} {A A₀ : Option E → Chart S G} {u v c : Option E → ℂ}
    {N : (E ⊕ B ⊕ E) → (S × G × ℂ) × ℂ × ℂ → ℂ}
    {F : Pencil S G} {U V K : Set (S × G × ℂ)} {r : ℝ}
    {π : X → S × G × ℂ} {j : C(F.locus U, X)} {H : Chart.Cuts F A U K r u v}
    {W : Set ((S × G × ℂ) × ℂ)} {loc : ↥W → D.Pt} {w₀ w : ↥W}
    {T : H.Product π j V O}
    (R : NeckBlocks A A₀ p g N u v c) (comp : B → ArcBlock E B p g)
    (curve : E → ArcBlock E B p g) (line : ∀ i, join i → ArcBlock E B p g)
    (Z : Chart.Cuts.Product.Sheets F R.moving π V P.X loc)
    (L₀ : Z.Placement T w₀ s₀) (C₀ : Loops B L₀.slice.old L₀.neck t a b join L₀.x)

open Filter Topology

/-- Drop the subtype restriction without changing the witness of membership. -/
private theorem on_window {Y : Type} [TopologicalSpace Y] {U : Set Y} {y : U}
    {Q : U → Prop} (h : ∀ᶠ x in 𝓝 y, Q x) :
    ∀ᶠ x in 𝓝 y.val, ∀ hx : x ∈ U, Q ⟨x, hx⟩ := by
  obtain ⟨V, good, op, mem⟩ := eventually_nhds_iff.mp h
  obtain ⟨A, openA, rfl⟩ := isOpen_induced_iff.mp op
  exact (show ∀ᶠ x in 𝓝 y.val, x ∈ A from openA.mem_nhds mem).mono
    fun x hx h => good ⟨x, h⟩ hx

/-- Apply all the exterior comparisons on the same complete fibres
used by the mark transport. This supplies the sheets in `uniform_sheets`. -/
theorem window_rows (h : (p, g, (0 : ℂ)) ∈ V)
    (hc : ∀ j, ∀ᶠ y in 𝓝 (⟨(p, g, 0), h⟩ : ↥V),
      T.ClosedTest N (comp j) y (a.comp (C₀.arc j).toContinuousMap))
    (hr : ∀ j, ∀ᶠ y in 𝓝 (⟨(p, g, 0), h⟩ : ↥V),
      T.LegTest N (curve j) y (a.comp (C₀.legs j).exteriorArcs.1))
    (hl : ∀ j hj δ, (C₀.legs j).exteriorArcs.2 = some δ →
      ∀ᶠ y in 𝓝 (⟨(p, g, 0), h⟩ : ↥V), T.LegTest N (line j hj) y (b.comp δ))
    (mark : S × G × ℂ → ℂ → D.Mark)
    (placements : ∀ w : ↥W, Nonempty (Z.Placement T w (mark w.val.1 w.val.2)))
    (read : ∀ᶠ y in 𝓝 (p, g, (0 : ℂ)), ∀ τ, Puiseux.q τ = y.2.2 →
      Presentation.SliceData P (P.cart (mark y τ)) F y N)
    (inc : ∀ w : ↥W, let s := mark w.val.1 w.val.2
      ∀ (L : Z.Placement T w s) (k : C(F.fibre w.val.1, (P.loops s).Y.pt (Sp.pt (RingHom.id ℂ)))),
      (∀ z, ((k z).val.evalΓ ((P.cart s).hom.appTop.hom P.x),
        (k z).val.evalΓ ((P.cart s).hom.appTop.hom P.y)) = z.val) →
      ∀ z, ((P.j.an _).comp ((P.cart s).an (P.loops s).h)) (k z) = L.slice.affine z) :
    ∀ᶠ y in 𝓝 (p, g, (0 : ℂ)), ∀ τ, Puiseux.q τ = y.2.2 →
      ∀ hy : (y, τ) ∈ W,
        Nonempty (P.AffineSheet R comp curve line Z L₀ C₀ ⟨(y, τ), hy⟩ (mark y τ)) := by
  have tests := T.exterior_tests C₀ (R.cycles comp curve line) hc hr hl
  filter_upwards [on_window tests, read] with y rows data
  intro τ hτ hy
  let w : ↥W := ⟨(y, τ), hy⟩
  obtain ⟨L⟩ := placements w
  exact P.sheet_of_slice R comp curve line Z L₀ C₀ L (data τ hτ) (inc w L)
    (rows (Z.sub w) _ L.i L.slice τ)

end SectionConjecture.LogBound.PlaneTest.MarkedPlane
