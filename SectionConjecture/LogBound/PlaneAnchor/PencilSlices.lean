import SectionConjecture.LogBound.PlaneAnchor.LocalForm
import SectionConjecture.LogBound.PlaneAnchor.ProjectiveSlice

/-!
# Smooth sweeps with the original marking

A location on the punctured parameter neighbourhood lifts every projective
point continuously. Every slice of this lift is the inverse of the embedding
of the given smooth model. Thus the sweep acts on the marked fibre itself.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneEquation

open AlgebraicGeometry CategoryTheory MvPolynomial Topology Set
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi
open OAI.AlgebraicGeometry.ZilberPink.Transport (splice)

variable {d : ℕ} {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {ι : Type}
    {H : AffineChart E} {z : ι → H.A} {F : MvPolynomial (Option (Terms d)) H.A}
    {B : Type} [TopologicalSpace B] [T2Space B] (e : B → H.A →+* ℂ)
    (P : PlaneChart H z F) (a b : Terms d → H.A)
    {W : SchFT P.star.U.H.A} {U V : Set (B × (Terms d → ℂ) × ℂ)}

/-- Invert the projective slices over a whole punctured neighbourhood
with the prescribed location on the star. -/
theorem pencil_slices
    (q : SFT.Cart (Sp.map P.star.loc.ψ) W (model (pencil P a b)).sft)
    (v : C({t // t ∈ V ∧ t.2.2 ≠ 0}, P.star.U.H.Pt))
    (hv : ∀ t, P.coords (v t) = eval₂Hom (e t.val.1) (splice t.val.2.1 t.val.2.2)) :
    let X := total U (localForm e a b)
    let π := fun x : X => x.val.1
    let s := P.star.U.H.seat.comp v
    ∃ m : C({x : X // π x ∈ V ∧ (π x).2.2 ≠ 0}, W.X.pt ℂ),
      (∀ x, W.π.pt (m x) = s ⟨π x.val, x.property⟩) ∧
      ∀ t, t.val ∈ U →
        ∃ i : C(W.pt (s t), X), IsEmbedding i ∧ range i = {x | π x = t.val} ∧
          (∀ y, (i y).val = (t.val, (model (pencil P a b)).j.pt (q.hom.pt y.val))) ∧
          ∀ y h, m ⟨i y, h⟩ = y.val := by
  intro X π s
  have read (t) :
      ((Sp.map P.star.loc.ψ).pt (s t)).toRingHom ∘ pencil P a b =
        localForm e a b t.val := by
    change ((Sp.map _).pt (Sp.pt (v t).toRingHom)).toRingHom ∘ _ = _
    rw [Sp.map_pt, Sp.toRingHom_pt, Sp.toRingHom_pt]
    exact localForm_star P a b (v t) (hv t)
  let Y := {x : X // π x ∈ V ∧ (π x).2.2 ≠ 0}
  let f : C(Y, {t // t ∈ V ∧ t.2.2 ≠ 0}) :=
    ⟨fun x => ⟨π x.val, x.property⟩,
      (continuous_subtype_val.comp continuous_subtype_val).fst.subtype_mk _⟩
  let g : C(Y, X) := ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨m, hm, -, uniq⟩ := lift_total _ q (s.comp f) g (fun x => read (f x))
  refine ⟨m, hm, fun t ht => ?_⟩
  obtain ⟨i, hi, im, rep⟩ := projective_slice _ q (s t) ht (read t)
  refine ⟨i, hi, im, rep, fun y h => uniq ⟨i y, h⟩ y.val ?_ ?_⟩
  · exact y.property.trans (congrArg s (Subtype.ext (congrArg Prod.fst (rep y)).symm))
  · exact (congrArg Prod.snd (rep y)).symm

open scoped unitInterval

omit [T2Space B] in
/-- The radial probe, with values prescribed on every Cartesian slice.
In particular this fixes both endpoints for the collapse homotopy. -/
theorem pencil_radial (v : I → B × (Terms d → ℂ) × ℂ)
    (γ : C(I, (Sp P.Y.A).pt ℂ))
    (hγ : ∀ t, (γ t).toRingHom.comp P.p.toRingHom =
      eval₂Hom (e (v t).1) (splice (v t).2.1 (v t).2.2)) :
    let M := model (pencil P a b)
    let X := total U (localForm e a b)
    let Y := {q : X × I // q.1.val.1 = v q.2}
    ∃ g : C(Y, M.X.pt ℂ),
      (∀ t, M.π.pt (g t) = γ t.val.2) ∧
      ∀ {T : Scheme.{0}} {f : T ⟶ Sp P.Y.A} {D : SFT T} (q : SFT.Cart f D M.sft)
        (t : Y) (r : T.pt ℂ), f.pt r = γ t.val.2 →
        ∀ y : D.pt r, M.j.pt (q.hom.pt y.val) = t.val.1.val.2 → g t = q.hom.pt y.val := by
  intro M X Y
  let time : C(Y, I) := ⟨fun t => t.val.2, continuous_subtype_val.snd⟩
  let point : C(Y, X) := ⟨fun t => t.val.1, continuous_subtype_val.fst⟩
  obtain ⟨g, hg, -, at_slice⟩ :=
    lift_ambient (pencil P a b) (γ.comp time) point (fun t => by
      change (γ t.val.2).toRingHom ∘ _ = localForm e a b t.val.1.val.1
      rw [t.property]
      exact localForm_ambient P a b _ (hγ _))
  exact ⟨g, hg, at_slice⟩

end SectionConjecture.LogBound.PlaneAnchor.PlaneEquation
