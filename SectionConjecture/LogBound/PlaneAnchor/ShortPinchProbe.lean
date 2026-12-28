import SectionConjecture.LogBound.PlaneAnchor.RadialProbe
import SectionConjecture.LogBound.PlaneAnchor.CutCollars

/-!
# A pinch and radial probe on specified slices

For C2.16 of #2920, choose the time bound before the two slices. Transporting
their parameters to the endpoints of the ray lets the collar construction
use the given cone and the same logarithms as the radial probe.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node.Chart.Cuts.Product

open Smoothing Necks AlgebraicGeometry Filter Topology
open OAI.NumberTheory.Transcendence Betti
open scoped unitInterval

variable {S G E X O : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [TopologicalSpace X] [T2Space X]
    [TopologicalSpace O] [CompactSpace O] [TopologicalSpace E] [DiscreteTopology E] [Finite E]
    {F : Pencil S G} {A : E → Chart S G} {U K V : Set (S × G × ℂ)} {r : ℝ}
    {u v : E → ℂ} {π : X → S × G × ℂ} {j : C(F.locus U, X)} {H : Cuts F A U K r u v}
    {p : S} {g : G}

/-- At a short enough time, on the specified slices of the complete
family, choose a pinch equipped with the radial probe. -/
theorem short_pinch_probe (P : H.Product π j V O)
    (hV : (p, g, (0 : ℂ)) ∈ interior V)
    (hj : Function.Injective j) (base : ∀ z, π (j z) = z.val.1) :
    ∀ᶠ w in 𝓝 (0 : ℂ), ∀ {Y Z : Type} [TopologicalSpace Y] [CompactSpace Y]
      [TopologicalSpace Z] (_ : BettiRegular Y) (_ : BettiRegular Z)
      {i : C(Y, X)} {i₀ : C(Z, X)} {a b : ↥V},
      a.val = (p, g, (0 : ℂ)) → b.val = (p, g, w) →
      ∀ (D₀ : P.Slice a i₀) (D : P.Slice b i)
        (c : ∀ e, (A e).Cylinder F a.val (u e) (v e) (cone (u e) (v e)))
        {L : E → ℂ} (m : ∀ e, (A e).Cylinder F b.val (u e) (v e)
          (neck (u e) (v e) (L e))), (∀ e, (L e).re < 0) →
        ∀ {B : Scheme.{0}} (M : SFT B) (γ : C(I, B.pt ℂ))
          (s : C(Y, M.pt (γ 1))) (r : C(Z, M.pt (γ 0))) (k : C(X, M.X.pt ℂ)),
          (∀ t x, π x = rayParameter p g w t → M.π.pt (k x) = γ t) →
          (∀ y, k (i y) = (s y).val) → (∀ z, k (i₀ z) = (r z).val) →
          ∃ pinch : Pinch D₀.old D.old
            (Smoothing.Necks.assemble fun e => (c e).place D₀.affine)
            (Smoothing.Necks.assemble fun e => (m e).place D.affine)
            (placedNodes c D₀.affine) waistTime,
            Nonempty (Necks.Probe pinch M γ s r {q : X × I // π q.1 = rayParameter p g w q.2}) := by
  filter_upwards [P.short_probes hV hj base] with w hw
  obtain ⟨inside, probes⟩ := hw
  intro Y Z _ _ _ regY regZ i i₀ a b ha hb
  have ea : a = ray inside 0 := by
    apply Subtype.ext
    change a.val = (p, g, ((0 : I) : ℂ) * w)
    simpa using ha
  have eb : b = ray inside 1 := by
    apply Subtype.ext
    change b.val = (p, g, ((1 : I) : ℂ) * w)
    simpa using hb
  subst a b
  intro D₀ D c L m hl B M γ s r k proj hi hi₀
  have := regY.t2
  obtain ⟨pinch⟩ := (D₀.collars D c m hl).pinch regZ regY
  exact ⟨pinch, probes D₀ D c m hl pinch M γ s r k proj hi hi₀⟩

end SectionConjecture.LogBound.PlaneAnchor.Node.Chart.Cuts.Product
