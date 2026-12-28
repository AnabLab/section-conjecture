import SectionConjecture.LogBound.PlaneAnchor.RayHomotopy
import SectionConjecture.LogBound.PlaneAnchor.SliceProbe

/-!
# The two actual endpoints of a short radial probe

A single bound on the transverse time suffices, before choosing the
Cartesian endpoint models, the lift of the smooth time or the class
on the ambient chart.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node.Chart.Cuts.Product

open Smoothing Necks AlgebraicGeometry Filter Topology
open OAI.NumberTheory.Transcendence
open scoped unitInterval

variable {S G E X O : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [TopologicalSpace X] [T2Space X]
    [TopologicalSpace O] [CompactSpace O] [TopologicalSpace E] [DiscreteTopology E] [Finite E]
    {F : Pencil S G} {A : E → Chart S G} {U K V : Set (S × G × ℂ)} {r : ℝ}
    {u v : E → ℂ} {π : X → S × G × ℂ} {j : C(F.locus U, X)} {H : Cuts F A U K r u v}
    {p : S} {g : G}

/-- The comparison can be requested after shortening for a given étale
chart. The two loops about the neck ends remain in the prescribed
exterior throughout this shortening. -/
theorem short_probes (P : H.Product π j V O) (hV : (p, g, (0 : ℂ)) ∈ interior V)
    (hj : Function.Injective j) (base : ∀ z, π (j z) = z.val.1) :
    ∀ᶠ w in 𝓝 (0 : ℂ), ∃ inside : (∀ t, rayParameter p g w t ∈ V),
      ∀ {Y Z : Type} [TopologicalSpace Y] [T2Space Y] [TopologicalSpace Z]
        {i : C(Y, X)} {i₀ : C(Z, X)} (D₀ : P.Slice (ray inside 0) i₀) (D : P.Slice (ray inside 1) i)
        (c : ∀ e, (A e).Cylinder F (ray inside 0).val (u e) (v e) (cone (u e) (v e)))
        {L : E → ℂ} (m : ∀ e, (A e).Cylinder F (ray inside 1).val (u e) (v e)
          (neck (u e) (v e) (L e))), (∀ e, (L e).re < 0) →
        ∀ (pinch : Pinch D₀.old D.old (Smoothing.Necks.assemble fun e => (c e).place D₀.affine)
          (Smoothing.Necks.assemble fun e => (m e).place D.affine) (placedNodes c D₀.affine)
          waistTime) {B : Scheme.{0}} (M : SFT B) (γ : C(I, B.pt ℂ))
          (s : C(Y, M.pt (γ 1))) (r : C(Z, M.pt (γ 0))) (k : C(X, M.X.pt ℂ)),
          (∀ t x, π x = (ray inside t).val → M.π.pt (k x) = γ t) →
          (∀ y, k (i y) = (s y).val) → (∀ z, k (i₀ z) = (r z).val) →
          Nonempty (Necks.Probe pinch M γ s r {q : X × I // π q.1 = (ray inside q.2).val}) := by
  filter_upwards [P.box_control hV] with w box
  obtain ⟨inside, contract⟩ := box
  refine ⟨inside, ?_⟩
  intro Y Z _ _ _ i i₀ D₀ D c L m hl pinch B M γ s r k proj hi hi₀
  have h := homotopy inside base hj D₀ D c m hl pinch contract
  exact ⟨probeOfMap base (ray inside) D₀ D pinch k proj hi hi₀ h⟩

end SectionConjecture.LogBound.PlaneAnchor.Node.Chart.Cuts.Product
