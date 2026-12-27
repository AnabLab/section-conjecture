import SectionConjecture.LogBound.GeneratingLine.GeneratingModel
import OAI.NumberTheory.Transcendence.Shared.DenseNF

/-!
# The detector through the two horizontal inputs

The fixed arithmetic variation supplies its own centre. The two
vertical coordinates have first derivative one, and all horizontal
coordinates have first derivative zero.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.GeneratingLine

open OAI.AlgebraicGeometry.ZilberPink Transport FlagGeneration.CurveDetection
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds MarkedSystems
open MarkedCharts.HallFrames
open SectionConjecture.LogBound.LegendreBlock
open Polynomial

variable {F₀ F : IntermediateField ℚ ℂ} [FiniteDimensional ℚ F₀]
    {ι : Type} [Fintype ι] {B : BoundaryPair F₀ ι}
    {n : Type} [DecidableEq n] [Fintype n]

variable {k E R : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Algebra.IsAlgebraic ℚ k] [CommRing E] [CommRing R] [IsDomain R] {g : ℕ}
    {f : MvPolynomial (Fin g) k →+* E} {p : E[X] →+* R}
    {q : R →+* E} {z : E →+* ℂ}
    (σ : k →+* ℂ) (hz : ∀ x : k, z (f (MvPolynomial.C x)) = σ x)
    (u u' : ι → R)

/-- Combine the two horizontal maps with zero vertical coordinates. -/
def pairedBase {A : Type} [Zero A] (a b : ι → A) : Option ι ⊕ Option ι → A :=
  Sum.elim (splice a 0) (splice b 0)

/-- The two vertical coordinates increase at unit speed. -/
def pairedNormal (F : IntermediateField ℚ ℂ) (ι : Type) : Option ι ⊕ Option ι → F :=
  Sum.elim (splice (fun _ => 0) 1) (splice (fun _ => 0) 1)

/-- The auxiliary section uses the same centre in each copy. -/
def pairedCentre (G : VariationBase B) (h : F₀ ≤ F) : Option ι ⊕ Option ι → F :=
  let x := IntermediateField.inclusion h ∘ G.center
  Sum.elim x x

set_option maxHeartbeats 400000 in
/-- The generating line for two prescribed horizontal maps at the chosen
point, before the vertices and the rest of the finite descent data. -/
theorem paired_model (V : ArithmeticSystem 2 B.U n)
    (G : VariationBase B) (gen : G.Generates V)
    (hf : f.Etale) (hp : p.Etale) (hq : q.comp p = evalRingHom 0)
    (left : z ∘ q ∘ u ∈ B.face.good) (right : z ∘ q ∘ u' ∈ B.face.good) :
    ∃ (F : IntermediateField ℚ ℂ) (_ : FiniteDimensional ℚ F) (h : F₀ ≤ F)
      (P : Formula (pairedCentre G h) (pairedNormal F ι)),
      ∀ {J : Type} [Finite J] (w : J → E) (s : Set E) (_ : s.Finite) (t : Set R) (_ : t.Finite),
      ∃ d : OrderedPair (p := p) (q := q) B σ hz w (pairedBase u u') s t P,
        d.legs.Everywhere V := by
  let : NumberField F₀ := NumberField.of_module_finite ℚ _
  obtain ⟨F, hF, h, hd⟩ := exists_dense_nf F₀
  have dense : DenseRange (algebraMap F ℂ) := hd.denseRange_val
  refine ⟨F, hF.to_finiteDimensional, h, generating_model σ hz (pairedBase u u') V G gen h dense hf hp hq
    rfl rfl rfl rfl ?_ ?_⟩
  · have eq : z ∘ q ∘ pairedBase u u' =
        Sum.elim (splice (z ∘ q ∘ u) 0) (splice (z ∘ q ∘ u') 0) := by
      funext i
      rcases i with (i | i) <;> cases i <;> simp [pairedBase, splice]
    rw [eq]
    exact (boundaryProduct_face B h _ _).mpr ⟨left, right⟩
  · rw [G.coord]
    funext i
    cases i <;> rfl

end SectionConjecture.LogBound.SeedEstimates.GeneratingLine
