import SectionConjecture.LogBound.PlaneAnchor.MeasuredTrials
import SectionConjecture.LogBound.PlaneAnchor.PlanePartials
import SectionConjecture.LogBound.PlaneAnchor.SheetEvaluation

/-!
# Read the two vertical derivatives in a presented chart

For trperiod, Lemma `lem:gen`, C2.12–15. Use the equations on one fibre
for both the local derivative and the image of the affine open. The
chosen numerators and the base change are the same for every node.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneTest.MarkedPlane.Presentation

open AlgebraicGeometry Topology MvPolynomial PlaneAnchor.Node
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems

variable {H : Hall} {n : Type} [Fintype n] [DecidableEq n] {P : MarkedPlane H n}
    {f : MvPolynomial (Fin 2) H.A} (D : P.Presentation f)
    {s : H.Mark} {Y : SchFT ℂ} (b : SFT.Cart (Sp.map (H.eval s)) Y P.V)
    (h : (Sp.map (H.eval s)).pt (Sp.pt (RingHom.id ℂ)) = Sp.pt (H.eval s))
    {S G : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {F : Pencil S G} {t : S × G × ℂ} {B : n → (S × G × ℂ) × ℂ × ℂ → ℂ}

/-- Coordinates on a single analytic fibre and their evaluations in the
affine chart of the original marked plane. -/
def SliceData (P : MarkedPlane H n) (b : SFT.Cart (Sp.map (H.eval s)) Y P.V)
    (F : Pencil S G) (t : S × G × ℂ) (B : n → (S × G × ℂ) × ℂ × ℂ → ℂ) : Prop :=
    IsAffine Y.X ∧
      Function.Surjective (eval₂Hom (Sp.adj Y.π) ![b.hom.appTop.hom P.x, b.hom.appTop.hom P.y]) ∧
      ∃ k : F.fibre t ≃ₜ Y.pt (Sp.pt (RingHom.id ℂ)),
        AffineEvaluation (Y := Y) F t B ⟨k, k.continuous⟩
          (b.hom.appTop.hom P.x) (b.hom.appTop.hom P.y)
          (b.hom.appTop.hom P.p) (b.hom.appTop.hom P.q) (fun i => b.hom.appTop.hom (P.A i))

include D h in
/-- Specialize a presentation on one sheet, retaining the Cartesian
coordinates on the very fibre used to read the affine paths. -/
theorem slice_evaluation
    (g : n → MvPolynomial (Fin 2) H.A)
    (ha : ∀ j, P.A j = planeEval P.V P.x P.y (g j))
    (der : ∀ z : F.fibre t, DifferentiableAt ℂ F.equation (t, z.val))
    (eq : ∀ z : ℂ × ℂ, F.equation (t, z) = eval₂ (H.eval s) ![z.1, z.2] f)
    (num : ∀ (z : F.fibre t) j, B j (t, z.val) = eval₂ (H.eval s) ![z.val.1, z.val.2] (g j)) :
    SliceData P b F t B := by
  unfold SliceData
  have := D.aff
  obtain ⟨aff, gen⟩ := plane_generators (H.eval s) b P.x P.y D.gen
  refine ⟨aff, gen, P.sheet_evaluation b h (plane_embedding P.V P.x P.y D.gen)
    (fun z => ?_) f g D.xdir D.ydir ha (fun z => ?_) num⟩
  · change F.equation (t, z) = 0 ↔ _
    rw [eq]
    simpa only [Sp.toRingHom_pt] using
      plane_solutions P.V P.x P.y f D.gen D.ker (Sp.pt (H.eval s)) z.1 z.2
  · exact plane_partials (H.eval s) f (der z) (Filter.Eventually.of_forall eq)

end SectionConjecture.LogBound.PlaneTest.MarkedPlane.Presentation
