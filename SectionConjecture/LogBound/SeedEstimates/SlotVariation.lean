import SectionConjecture.LogBound.SeedEstimates.SlotPresentations
import SectionConjecture.LogBound.SeedEstimates.PresentationDual
import OAI.AlgebraicGeometry.ZilberPink.Transport.TensorVariation.Combination

/-!
# Centered variation of the whole ordered presentation

Track the dual at every step. The two orientations of a primitive
pair use the two excitation statements for the same seed family.
A tensor uses independent arms of the product base, including when
the two primitive requests coincide.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Transport Period Nonstandard Grid PadCalculus
open scoped LaurentSeries

universe z v

variable {K : IntermediateField ℚ ℂ} {P : Desk K → Prop} {d D E : Subtype P}
    [Tangent.Current] {N : Generators d} {B : Tests N}

namespace GradePresentation

/-- Both orientations with a common bound. -/
def Bright {m : FI} (t : GradePresentation m) (d : ℕ) : Prop :=
  t.V.CenteredVariation d ∧ t.V.dual.CenteredVariation d

omit [Tangent.Current] in
theorem Bright.reindex {m n : FI} (e : m = n)
    {A : GradePresentation m} {k : ℕ} (h : A.Bright k) :
    Bright (m := n) (e ▸ A) k := by
  subst n
  exact h

omit [Tangent.Current] in
theorem Bright.unit : GradePresentation.unit.Bright 2 := by
  unfold Bright GradePresentation.unit
  dsimp only
  rw [presentation_dual_unit]
  exact ⟨TensorPresentation.bright_unit Unit, TensorPresentation.bright_unit Unit⟩

omit [Tangent.Current] in
theorem Bright.dual {m : FI} {t : GradePresentation m} {k : ℕ} (h : t.Bright k) :
    t.dual.Bright k := by
  refine ⟨h.2, ?_⟩
  change t.V.dual.dual.CenteredVariation k
  rw [presentation_dual_dual]
  exact h.1

omit [Tangent.Current] in
theorem Bright.tensor {m n : FI} {A : GradePresentation m} {B : GradePresentation n}
    {k j : ℕ} (a : A.Bright k) (b : B.Bright j) :
    (A.tensor B).Bright (k + j + k * j) := by
  refine ⟨a.1.tensor b.1, ?_⟩
  change (A.V.tensor B.V).dual.CenteredVariation _
  rw [presentation_dual_tensor]
  exact a.2.tensor b.2

end GradePresentation

namespace Requests

variable {s : Input E.1.A (EmbeddingReturn E.1)} {q : Requests.{z,v} B E s} {a : q.Emission}

/-- A cost determined entirely by the ordinary construction and the
primitive costs. It does not depend on the arcs. -/
def Assembly.bound (h : Assembly q a) : (q.Slot → ℕ) → ℕ := by
  induction h with
  | pair _ => exact fun d => d ()
  | unit => exact fun _ => 2
  | dual _ ih => exact ih
  | tensor _ _ ih jh =>
    exact fun d =>
      let k := ih fun i => d (.inl i)
      let j := jh fun i => d (.inr i)
      k + j + k * j

theorem Assembly.bright (h : Assembly q a)
    (t : q.Presentations) (d : q.Slot → ℕ) (ht : ∀ j, (t j).Bright (d j)) :
    (h.presentation t).Bright (h.bound d) := by
  induction h with
  | pair r => exact GradePresentation.Bright.reindex r.frame_eq (ht ())
  | unit => exact GradePresentation.Bright.unit
  | dual _ ih => exact (ih t d ht).dual
  | tensor _ _ ih jh =>
    exact (ih (fun i => t (.inl i)) (fun i => d (.inl i)) (fun i => ht (.inl i))).tensor
      (jh (fun i => t (.inr i)) (fun i => d (.inr i)) (fun i => ht (.inr i)))

end Requests

end

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
