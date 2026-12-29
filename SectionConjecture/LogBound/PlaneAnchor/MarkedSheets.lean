import SectionConjecture.LogBound.PlaneAnchor.AnalyticPencil
import SectionConjecture.LogBound.PlaneAnchor.MarkedSlices
import SectionConjecture.LogBound.PlaneAnchor.SheetMotion
import SectionConjecture.LogBound.PlaneAnchor.SheetWindow

/-!
# The complete family over logarithmic time

For C2.12–16 of trperiod, Lemma `lem:gen`, the upper end of the radial
motion and every sheet of the moving pencil use the same inverse on the
punctured family. Only the parameter of the cylinder depends on the lift
of the logarithm.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneEquation

open AlgebraicGeometry MvPolynomial Set Topology
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi
open OAI.AlgebraicGeometry.ZilberPink.Transport (splice)
open Node Chart.Cuts.Product

variable {d : ℕ} {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {ι : Type}
    {H : AffineChart E} {z : ι → H.A} {F : MvPolynomial (Option (Terms d)) H.A}
    {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] (e : B → H.H.Pt)
    (P : PlaneChart H z F) (a b : Terms d → H.A)
    {M : SchFT P.star.U.H.A} {U V : Set (B × (Terms d → ℂ) × ℂ)}
    {J I : Type} {p : B} {g : Terms d → ℂ} {A : Option I → Node.Chart B (Terms d → ℂ)}
    {u v c : Option I → ℂ} {N : J → (B × (Terms d → ℂ) × ℂ) × ℂ × ℂ → ℂ}
    (R : ∀ i, Reading (A i) p g N (u i) (v i) (c i))

local notation "W" => Transport.sheetDomain V
local notation "L" => analyticPencil (fun s => Sol.toRingHom (e s)) a b

/-- Retain the prescribed location at each lift and the original projective
image. These are needed for both the turn and the short segments. -/
theorem marked_sheets
    (q : SFT.Cart (Sp.map P.star.loc.ψ) M (model (pencil P a b)).sft)
    (he : Continuous fun t : V => e t.val.1)
    (ok : ∀ t : V, eval₂ (e t.val.1).toRingHom (splice t.val.2.1 t.val.2.2) F ≠ 0)
    (sub : V ⊆ U)
    (valid : ∀ (w : ↥W) i, Nonempty ((R i).Realization L w.val.1 w.val.2))
    (reg : ∀ i, Continuous (fun w : ↥W => (R i).log w.val.1)) :
    let X := total U (localForm (fun s => (e s).toRingHom) a b)
    let π := fun x : X => x.val.1
    ∃ (loc : C(↥W, P.star.U.H.Pt)) (Z : Sheets L R π V M loc),
      (∀ w, P.coords (loc w) =
        eval₂Hom (e w.val.1.1).toRingHom (splice w.val.1.2.1 w.val.1.2.2)) ∧
      ∀ w : ↥W, ∀ t : P.star.U.H.Pt, t = loc w →
        ∃ i : C(M.pt (P.star.U.H.seat t), X), IsEmbedding i ∧
          range i = {x | π x = w.val.1} ∧
          (∀ y, (i y).val = (w.val.1, (model (pencil P a b)).j.pt (q.hom.pt y.val))) ∧
          ∀ y h, Z.map ⟨i y, h⟩ = y.val := by
  intro X π
  obtain ⟨l, hl⟩ := P.locations e he ok
  have nz (w : ↥W) : w.val.1.2.2 ≠ 0 := w.property.2 ▸ Puiseux.q_ne _
  let idx : C(↥W, {t // t ∈ V ∧ t.2.2 ≠ 0}) :=
    ⟨fun w => ⟨w.val.1, w.property.1, nz w⟩, continuous_subtype_val.fst.subtype_mk _⟩
  let loc := l.comp idx
  obtain ⟨m, hm⟩ := marked_slices e P a b q he ok sub
  refine ⟨loc, ⟨fun w => w.property.1, fun w => w.property.2, valid, reg, m,
    fun w => (hm w.val.1 w.property.1 (nz w) (loc w) (hl (idx w))).1⟩,
    fun w => hl (idx w), ?_⟩
  rintro w _ rfl
  exact (hm w.val.1 w.property.1 (nz w) (loc w) (hl (idx w))).2

end SectionConjecture.LogBound.PlaneAnchor.PlaneEquation
