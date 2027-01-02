import SectionConjecture.LogBound.PlaneAnchor.ShortPinchProbe

/-!
# Probes on the pullback to the short segment

In C2.16 of #2920 the projective pencil gives an ambient comparison
on each radial segment by `pencil_radial`. The segment need not cover
the whole domain of the analytic coordinates.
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

/-- The probe uses the two Cartesian slices of a single segment.
The ambient comparison may depend on the time as well as the point. -/
theorem segment_probe (P : H.Product π j V O)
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
          (s : C(Y, M.pt (γ 1))) (r : C(Z, M.pt (γ 0)))
          (k : C({q : X × I // π q.1 = rayParameter p g w q.2}, M.X.pt ℂ)),
          (∀ q, M.π.pt (k q) = γ q.val.2) →
          (∀ y h, k ⟨(i y, 1), h⟩ = (s y).val) → (∀ z h, k ⟨(i₀ z, 0), h⟩ = (r z).val) →
          ∃ pinch : Pinch D₀.old D.old
            (Smoothing.Necks.assemble fun e => (c e).place D₀.affine)
            (Smoothing.Necks.assemble fun e => (m e).place D.affine)
            (placedNodes c D₀.affine) waistTime,
            Nonempty (Necks.Probe pinch M γ s r {q : X × I // π q.1 = rayParameter p g w q.2}) := by
  filter_upwards [P.box_control hV] with w hw
  obtain ⟨inside, boxes⟩ := hw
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
  have h := homotopy inside base hj D₀ D c m hl pinch boxes
  exact ⟨pinch, ⟨probe base (ray inside) D₀ D pinch k proj
    (fun y => hi y _) (fun z => hi₀ z _) h⟩⟩

end SectionConjecture.LogBound.PlaneAnchor.Node.Chart.Cuts.Product
