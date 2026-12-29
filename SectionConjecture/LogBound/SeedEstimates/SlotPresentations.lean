import SectionConjecture.LogBound.SeedEstimates.RequestSamples
import OAI.AlgebraicGeometry.ZilberPink.Transport.TensorVariation.Products
import OAI.AlgebraicGeometry.ZilberPink.Transport.TensorVariation.Constant

/-!
# One variation for the ordered sample of a fuel occurrence

Combine the presentations with the operations of the smooth sample.
The order of the tuple comes from the same derivation. An estimate
on two samples can be made with any relation preserved by these
operations, at one choice of parameters for all the slots.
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

structure GradePresentation (n : FI) where
  O : VariationTuple
  V : TensorPresentation O n.α

namespace GradePresentation

def unit : GradePresentation (FI.of Unit) :=
  ⟨VariationTuple.empty, TensorPresentation.unit _ _⟩

def dual {n : FI} (A : GradePresentation n) : GradePresentation n :=
  ⟨A.O, A.V.dual⟩

def tensor {m n : FI} (A : GradePresentation m) (B : GradePresentation n) :
    GradePresentation (FI.of (m.α × n.α)) :=
  ⟨A.O.join B.O, A.V.tensor B.V⟩

/-- Closure of a comparison at fixed parameters. -/
structure Stable (R : ∀ m : FI, GradePresentation m → Smooth m.α → Smooth m.α → Prop) : Prop where
  one : R _ unit (Smooth.unit Unit) (Smooth.unit Unit)
  neg {m A x y} : R m A x y → R _ A.dual x.dual y.dual
  mul {m n A B x y z w} : R m A x y → R n B z w →
    R _ (A.tensor B) (x.tensor z) (y.tensor w)

omit [Tangent.Current] in
private theorem reindex {R : ∀ m : FI, GradePresentation m → Smooth m.α → Smooth m.α → Prop}
    {m n : FI} (e : m = n) {A : GradePresentation m} {x y : Smooth m.α}
    (h : R m A x y) : R n (e ▸ A) (e ▸ x) (e ▸ y) := by
  subst n
  exact h

end GradePresentation

namespace Requests

variable {s : Input E.1.A (EmbeddingReturn E.1)} {q : Requests.{z,v} B E s} {a : q.Emission}

/-- One presentation per primitive position. -/
abbrev Presentations (q : Requests.{z,v} B E s) := ∀ i, GradePresentation (q.ask i).frame

/-- One presentation of the composite, with its exact output frame. -/
def Assembly.presentation (h : Assembly q a) : q.Presentations → GradePresentation s.n := by
  induction h with
  | pair r => exact fun t => r.frame_eq ▸ t ()
  | unit => exact fun _ => .unit
  | dual _ ih => exact fun t => (ih t).dual
  | tensor _ _ ih jh =>
    exact fun t => (ih fun i => t (.inl i)).tensor (jh fun i => t (.inr i))

/-- Apply the same comparison at every position, before taking the product.
No estimate for recentered primitive notes enters this step. -/
theorem Assembly.compare (h : Assembly q a)
    {R : ∀ m : FI, GradePresentation m → Smooth m.α → Smooth m.α → Prop}
    (stable : GradePresentation.Stable R) (t : q.Presentations) (x y : q.Samples)
    (hxy : ∀ i, R _ (t i) (x i) (y i)) :
    R _ (h.presentation t) (a.play x) (a.play y) := by
  induction h with
  | pair r => exact GradePresentation.reindex r.frame_eq (hxy ())
  | unit => exact stable.one
  | dual _ ih => exact stable.neg (ih t x y hxy)
  | tensor _ _ ih jh =>
    exact stable.mul
      (ih (fun i => t (.inl i)) (fun i => x (.inl i)) (fun i => y (.inl i))
        (fun i => hxy (.inl i)))
      (jh (fun i => t (.inr i)) (fun i => x (.inr i)) (fun i => y (.inr i))
        (fun i => hxy (.inr i)))

end Requests

end

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
