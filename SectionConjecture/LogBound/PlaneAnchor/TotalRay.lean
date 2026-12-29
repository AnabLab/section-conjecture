import SectionConjecture.LogBound.PlaneAnchor.ProjectedRay

/-!
# A collar motion in the total space of the plane equation

In the proof of trperiod, Lemma `lem:gen`, the relative exterior product
and the radial parametrization of the necks are given in the total locus.
Their rims agree before passing to the marked fibres.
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

private abbrev firstFibre :=
  (model L.coeffsAt).sft.pt (L.P.star.U.H.seat (L.P.star.U.H.loc (D.ray.lift 1)))

local notation "Y" => firstFibre r L D
local notation "V" => model L.coeffsAt

/-- Read a motion on the actual marked ray from the exterior and the
necks, using the same projection of the two endpoint slices. -/
theorem RayCut.of_total {B : Type} [TopologicalSpace B] (e : B → J.A →+* ℂ)
    (u : B) (he : e u = x.toRingHom) (U : Set (B × (Terms d → ℂ) × ℂ))
    {O N : Type} [TopologicalSpace O] [CompactSpace O] [TopologicalSpace N] [CompactSpace N]
    (a : C(O, Y)) (c : C(N, Y)) (ha : Function.Injective a) (hc : Function.Injective c)
    (cover : ∀ y, y ∈ Set.range a ∨ y ∈ Set.range c) :
    let X := total U (localForm e (r.p.ψ ∘ W.a) b)
    ∀ (i₀ : C(r.I.Z.pt (J.seat x), ↥X)) (i : C(Y, ↥X)),
      (∀ z, (i₀ z).val.2 = (model W.a).incl ((W.m.hom.an _) (r.z.pt z))) →
      (∀ z, (i z).val.2 = (V).j.pt z.val) →
      ∀ (f : C(I × O, ↥X)) (g : C(I × N, ↥X)),
        (∀ j k, a j = c k → ∀ t, f (t, j) = g (t, k)) →
        (∀ j, f (0, j) = i₀ (D.f (a j))) → (∀ j, f (1, j) = i (a j)) →
        (∀ k, g (0, k) = i₀ (D.f (c k))) → (∀ k, g (1, k) = i (c k)) →
        (∀ t : I, 0 < t → ∀ j, (f (t, j)).val.1 = (u, 0, Puiseux.q (D.ray.ray.z t))) →
        (∀ t : I, 0 < t → ∀ k, (g (t, k)).val.1 = (u, 0, Puiseux.q (D.ray.ray.z t))) →
        Nonempty (RayMotion r L D) := by
  intro X i₀ i proj₀ proj f g seam left₀ left right₀ right hf hg
  let image : C(↥X, (PSpace (Fin 3)).pt ℂ) := ⟨_, continuous_subtype_val.snd⟩
  refine D.of_projected r L e u he U a c ha hc cover (image.comp f) (image.comp g)
    (fun j k h t => congrArg image (seam j k h t)) ?_ ?_
  · intro j
    refine ⟨(congrArg image (left₀ j)).trans (proj₀ _), (congrArg image (left j)).trans
      (proj _), fun t ht => ?_⟩
    rw [← hf t ht j]
    exact (f (t, j)).property
  · intro k
    refine ⟨(congrArg image (right₀ k)).trans (proj₀ _), (congrArg image (right k)).trans
      (proj _), fun t ht => ?_⟩
    rw [← hg t ht k]
    exact (g (t, k)).property

end SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source
