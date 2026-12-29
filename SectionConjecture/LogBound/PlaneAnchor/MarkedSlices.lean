import SectionConjecture.LogBound.PlaneAnchor.PencilLocations
import SectionConjecture.LogBound.PlaneAnchor.PencilSlices

/-!
# Slices in the prescribed marking

In C2.12–16 of trperiod, Lemma `lem:gen`, choose the inverse on the
punctured total family once. Pull it back at the mark given by each
positive cut and at the mark for each branch of logarithmic time.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneEquation

open AlgebraicGeometry CategoryTheory MvPolynomial Set Topology
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi
open OAI.AlgebraicGeometry.ZilberPink.Transport (splice)

variable {d : ℕ} {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {ι : Type}
    {H : AffineChart E} {z : ι → H.A} {F : MvPolynomial (Option (Terms d)) H.A}
    {B : Type} [TopologicalSpace B] [T2Space B] (e : B → H.H.Pt)
    (P : PlaneChart H z F) (a b : Terms d → H.A)
    {W : SchFT P.star.U.H.A} {U V : Set (B × (Terms d → ℂ) × ℂ)}

/-- In particular the projection of the original sheet suffices,
independently of the lift of the preceding turn. -/
theorem marked_slices
    (q : SFT.Cart (Sp.map P.star.loc.ψ) W (model (pencil P a b)).sft)
    (he : Continuous fun t : V => e t.val.1)
    (ok : ∀ t : V, eval₂ (e t.val.1).toRingHom (splice t.val.2.1 t.val.2.2) F ≠ 0)
    (sub : V ⊆ U) :
    let X := total U (localForm (fun s => (e s).toRingHom) a b)
    let π := fun x : X => x.val.1
    ∃ m : C({x : X // π x ∈ V ∧ (π x).2.2 ≠ 0}, W.X.pt ℂ),
      ∀ (t : B × (Terms d → ℂ) × ℂ) (_ : t ∈ V) (_ : t.2.2 ≠ 0) (r : P.star.U.H.Pt),
        P.coords r = eval₂Hom (e t.1).toRingHom (splice t.2.1 t.2.2) →
          (∀ y : {x : X // π x ∈ V ∧ (π x).2.2 ≠ 0}, π y.val = t →
            W.π.pt (m y) = P.star.U.H.seat r) ∧
          ∃ i : C(W.pt (P.star.U.H.seat r), X), IsEmbedding i ∧
            range i = {x | π x = t} ∧
            (∀ y, (i y).val = (t, (model (pencil P a b)).j.pt (q.hom.pt y.val))) ∧
            ∀ y h, m ⟨i y, h⟩ = y.val := by
  intro X π
  obtain ⟨v, hv⟩ := P.locations e he ok
  obtain ⟨m, proj, slice⟩ := pencil_slices (U := U) (fun s => (e s).toRingHom) P a b q v hv
  refine ⟨m, fun t ht hn r hr => ?_⟩
  let t' : {t // t ∈ V ∧ t.2.2 ≠ 0} := ⟨t, ht, hn⟩
  have eq : r = v t' := P.coords_inj (hr.trans (hv t').symm)
  subst r
  refine ⟨fun y hy => ?_, slice t' (sub ht)⟩
  exact (proj y).trans (congrArg (P.star.U.H.seat.comp v) (Subtype.ext hy))

end SectionConjecture.LogBound.PlaneAnchor.PlaneEquation
