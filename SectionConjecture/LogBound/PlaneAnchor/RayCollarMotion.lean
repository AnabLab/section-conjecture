import SectionConjecture.LogBound.PlaneAnchor.RadialProduct
import SectionConjecture.LogBound.PlaneAnchor.TotalRay

/-!
# A radial motion with the prescribed pinch and smooth endpoint

For trperiod.tex 1145–1151 and #2721 C2.5, C2.16.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source

open AlgebraicGeometry MvPolynomial
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Tangent
open OAI.AlgebraicGeometry.ZilberPink.Transport (splice)
open PlaneEquation Smoothing
open scoped unitInterval

variable [Current] {H J : Hall} {s₀ : H.Mark} {S : PlaneSpread H.A (H.loc s₀).toRingHom}
  {d : ℕ} {W : S.Source d} (r : W.Restriction J)
  {ι : Type} [Finite ι] {y : ι → J.A} {b : Terms d → J.A}
  {q : SFT.Cart (Sp.map r.p.ψ) r.I.Z (model W.a).sft} (L : PencilFamily y b q)
  {x : J.Pt} (D : RayCut r L x)

open Node Smoothing.Necks Filter Topology

local notation "Y₁" => SFT.pt (PSpace.Embedded.sft (model L.coeffsAt))
  (L.P.star.U.H.seat (L.P.star.U.H.loc (D.ray.lift 1)))

/-- Use `P.radial_product` for all the collars. For the exterior use
`P.map` on the given parameter segment. Apply `D.of_total` with this
pair, using `pinch.outside` at zero and `Slice.eq` at both endpoints.
The projection to the plane is the given one at each end. Medium. -/
theorem RayCut.of_collars {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (e : B → J.A →+* ℂ) (p : B) (he : e p = x.toRingHom)
    {U K V : Set (B × (Terms d → ℂ) × ℂ)}
    {E O : Type} [TopologicalSpace E] [DiscreteTopology E] [Finite E]
    [TopologicalSpace O] [CompactSpace O]
    {F : Pencil B (Terms d → ℂ)} {A : E → Node.Chart B (Terms d → ℂ)}
    {u v : E → ℂ} {ρ : ℝ} {cuts : Node.Chart.Cuts F A U K ρ u v} :
    let X := total U (localForm e (r.p.ψ ∘ W.a) b)
    let π := fun z : X => z.val.1
    ∀ {j : C(F.locus U, ↥X)} (P : cuts.Product π j V O),
    (∀ z, π (j z) = z.val.1) → ∀ (a : C(I, ↥V)),
    (∀ t, 0 < t → (a t).val = (p, 0, Puiseux.q (D.ray.ray.z t))) →
    ∀ (i₀ : C(r.I.Z.pt (J.seat x), ↥X)) (i : C(Y₁, ↥X)),
      (∀ z, (i₀ z).val.2 = (model W.a).incl ((W.m.hom.an _) (r.z.pt z))) →
      (∀ z, (i z).val.2 = (model L.coeffsAt).j.pt z.val) →
      ∀ (L' : E → I → ℂ), (∀ j, ContinuousOn (L' j) (Set.Ioi (0 : I))) →
      (∀ j t, 0 < t → (L' j t).re < 0) →
      (∀ j, Tendsto (fun t => (L' j t).re) (𝓝[>] (0 : I)) atBot) →
      (∀ j, ∃ b : ℝ, Tendsto (fun t => (L' j t).im) (𝓝[>] (0 : I)) (𝓝 b)) →
      ∀ (m : ∀ j, (A j).Cylinder F (a 0).val (u j) (v j) (cone (u j) (v j)))
        (n : ∀ j t, 0 < t → (A j).Cylinder F (a t).val (u j) (v j) (neck (u j) (v j) (L' j t)))
        (T : P.Slice (a 0) i₀) (T' : P.Slice (a 1) i)
        {node : C(E, r.I.Z.pt (J.seat x))} {s : I},
      let central := assemble fun j => (m j).place T.affine
      let smooth := assemble fun j => (n j 1 zero_lt_one).place T'.affine
      CollarInputs T.old T'.old central smooth node s →
      ∀ pinch : Pinch T.old T'.old central smooth node s,
      pinch.f = D.f → Nonempty (RayMotion r L D) := by
  intro X π j P base a ha i₀ i proj₀ proj log hc hn hr hi m n T T' node s
    central smooth collars pinch same
  obtain ⟨g, covers, first, last, seam⟩ :=
    P.radial_product base a log hc hn hr hi m n T T' collars pinch
  let f : C(I × O, ↥X) := P.map.comp
    ⟨fun z => (a z.1, z.2), (a.continuous.comp continuous_fst).prodMk continuous_snd⟩
  refine D.of_total r L e p he U T'.old smooth collars.ha collars.hn collars.hy
    i₀ i proj₀ proj f g seam ?_ (fun o => (T'.eq o).symm) ?_ last ?_ ?_
  · intro o
    rw [← same, pinch.outside]
    exact (T.eq o).symm
  · intro z
    rw [← same]
    exact first z
  · exact fun t ht o => (P.base (a t) o).trans (ha t ht)
  · exact fun t ht z => (covers t z).trans (ha t ht)

end SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source
