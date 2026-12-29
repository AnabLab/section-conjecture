import SectionConjecture.LogBound.PlaneAnchor.CollarMotion
import SectionConjecture.LogBound.PlaneAnchor.PencilSlices
import SectionConjecture.LogBound.PlaneAnchor.RayGeometry

/-!
# Lift the radial motion on the original plane model

For trperiod, Lemma `lem:gen`, the two endpoints of the projected
homotopy read the same points as the pinch and the initial embedding.
On the positive ray the prescribed marked lift determines the point
of the smooth family uniquely from its projective image.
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

private abbrev outer :=
  (model L.coeffsAt).sft.pt (L.P.star.U.H.seat (L.P.star.U.H.loc (D.ray.lift 1)))

local notation "Y" => outer r L D
local notation "H₊" => L.P.star.U.H
local notation "V" => model L.coeffsAt

/-- Only the projective map is needed at zero. The source of the
sweep is the actual marked fibre at the outer endpoint. -/
theorem RayCut.of_projected {B : Type} (e : B → J.A →+* ℂ) (u : B) (he : e u = x.toRingHom)
    (U : Set (B × (Terms d → ℂ) × ℂ))
    {O N : Type} [TopologicalSpace O] [CompactSpace O] [TopologicalSpace N] [CompactSpace N]
    (a : C(O, Y)) (c : C(N, Y)) (ha : Function.Injective a) (hc : Function.Injective c)
    (cover : ∀ y, y ∈ Set.range a ∨ y ∈ Set.range c)
    (f : C(I × O, (PSpace (Fin 3)).pt ℂ)) (g : C(I × N, (PSpace (Fin 3)).pt ℂ))
    (seam : ∀ i j, a i = c j → ∀ t, f (t, i) = g (t, j))
    (left : ∀ i, f (0, i) = (model W.a).incl ((W.m.hom.an _) (r.z.pt (D.f (a i)))) ∧
      f (1, i) = (V).j.pt (a i).val ∧ ∀ t : I, 0 < t →
        ((u, 0, Puiseux.q (D.ray.ray.z t)), f (t, i)) ∈ total U (localForm e (r.p.ψ ∘ W.a) b))
    (right : ∀ j, g (0, j) = (model W.a).incl ((W.m.hom.an _) (r.z.pt (D.f (c j)))) ∧
      g (1, j) = (V).j.pt (c j).val ∧ ∀ t : I, 0 < t →
        ((u, 0, Puiseux.q (D.ray.ray.z t)), g (t, j)) ∈ total U (localForm e (r.p.ψ ∘ W.a) b)) :
    Nonempty (RayMotion r L D) := by
  let lift : C(↥(Set.Ioi (0 : I)), (H₊).Mark) :=
    ⟨_, continuousOn_iff_continuous_domRestrict.mp D.ray.cont⟩
  let loc := (H₊).seat.comp ((H₊).loc.comp lift)
  have ok (t : ↥(Set.Ioi (0 : I))) (v : (PSpace (Fin 3)).pt ℂ)
      (mem : ((u, 0, Puiseux.q (D.ray.ray.z t.val)), v) ∈ total U (localForm e (r.p.ψ ∘ W.a) b)) :
      v ∈ (V).image (loc t) := by
    apply (total_iff L.coeffsAt (c := localForm e (r.p.ψ ∘ W.a) b) mem.1 _ _).mp mem
    change (Sp.pt ((H₊).loc (lift t)).toRingHom).toRingHom ∘ _ = _
    rw [Sp.toRingHom_pt]
    apply localForm_star
    change L.P.coords ((H₊).loc (D.ray.lift t.val)) = eval₂Hom (e u) _
    rw [he]
    exact D.star _ t.property
  obtain ⟨move, project, covers, start, onStar, atZero⟩ :=
    collar_motion V loc (fun y : Y => y.val) (fun y => y.property)
      (fun y => (model W.a).incl ((W.m.hom.an _) (r.z.pt (D.f y))))
      a c ha hc cover f g seam
      (fun i => ⟨(left i).1, (left i).2.1, fun t => ok t _ ((left i).2.2 _ t.property)⟩)
      (fun j => ⟨(right j).1, (right j).2.1, fun t => ok t _ ((right j).2.2 _ t.property)⟩)
  exact ⟨move, covers, start, project, onStar, atZero⟩

end SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source
