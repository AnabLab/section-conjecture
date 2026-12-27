import SectionConjecture.LogBound.GeneratingLine.GeneratingModel
import Mathlib.Analysis.Complex.IsIntegral
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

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

open IntermediateField

/-- Adjoining the imaginary unit gives a number field containing all
complex numbers with rational real and imaginary parts. -/
theorem dense_extension (F₀ : IntermediateField ℚ ℂ) [FiniteDimensional ℚ F₀] :
    ∃ (F : IntermediateField ℚ ℂ) (_ : FiniteDimensional ℚ F),
      F₀ ≤ F ∧ DenseRange (algebraMap F ℂ) := by
  let F := F₀ ⊔ ℚ⟮Complex.I⟯
  have : FiniteDimensional ℚ ℚ⟮Complex.I⟯ := adjoin.finiteDimensional (Complex.isIntegral_I ℚ)
  refine ⟨F, IntermediateField.finiteDimensional_sup _ _, le_sup_left, ?_⟩
  have hi : Complex.I ∈ F := (le_sup_right : ℚ⟮Complex.I⟯ ≤ F) (mem_adjoin_simple_self _ _)
  let f : ℝ × ℝ → ℂ := fun z => z.1 + z.2 * Complex.I
  have hf : Function.Surjective f := fun z => ⟨(z.re, z.im), Complex.re_add_im z⟩
  have hQ : DenseRange ((↑) : ℚ → ℝ) := Rat.denseRange_cast
  refine hf.denseRange.dense_of_mapsTo (by unfold f; fun_prop) (hQ.prodMap hQ) ?_
  rintro _ ⟨⟨a, b⟩, rfl⟩
  refine ⟨(a : F) + b * (⟨Complex.I, hi⟩ : F), ?_⟩
  simp [f]

variable {F₀ F : IntermediateField ℚ ℂ} [FiniteDimensional ℚ F₀]
    {ι : Type} [Fintype ι] {B : BoundaryPair F₀ ι}
    {n : Type} [DecidableEq n] [Fintype n]

variable {k E R : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Algebra.IsAlgebraic ℚ k] [CommRing E] [CommRing R] [IsDomain R] {g : ℕ}
    {f : MvPolynomial (Fin g) k →+* E} {p : E[X] →+* R}
    {q : R →+* E} {z : E →+* ℂ}
    (σ : k →+* ℂ) (hz : ∀ x : k, z (f (MvPolynomial.C x)) = σ x)
    (u u' : ι → R)

def pairedBase {A : Type} [Zero A] (a b : ι → A) : Option ι ⊕ Option ι → A :=
  Sum.elim (splice a 0) (splice b 0)

def pairedNormal (F : IntermediateField ℚ ℂ) (ι : Type) : Option ι ⊕ Option ι → F :=
  Sum.elim (splice (fun _ => 0) 1) (splice (fun _ => 0) 1)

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
  obtain ⟨F, hF, h, dense⟩ := dense_extension F₀
  refine ⟨F, hF, h, generating_model σ hz (pairedBase u u') V G gen h dense hf hp hq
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
