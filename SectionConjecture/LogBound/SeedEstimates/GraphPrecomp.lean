import SectionConjecture.LogBound.SeedEstimates.WireGraph

/-!
# Precomposing both sides of a measured relation

Trmark 298–318 and basischange 70–105. The anchors and the output of a
finite relation may be reindexed before the issued charts are applied.
The same reindexing is then made on the measured wires, whose underlying
types need not be presented in the same way.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds
open Nonstandard Grid Wire
open DigitWindows (PairedData)

/-- Reindex the input by `f` and the output by `h`. The relation read on the
measured wires is precomposed with the same two maps. -/
theorem WireGraph.precomp : ∀ᵂ M, ∀ {U V A B : Wire} {g k : ★(U.W → V.W → Prop)}
    {R : A.E → B.E → Prop} {f : Hom U U} {h : Hom V V} {F : Hom A A} {H : Hom B B},
    WireGraph g R → ☆(∀ x y, k x y ↔ g (f x) (h y)) → SameHom F f → SameHom H h →
    WireGraph k (fun x y => R (F x) (H y)) := by
  eventually M =>
  rintro U V A B g k R f h F H ⟨r, eq, read⟩ hk hF hH
  refine ⟨☆(fun (x : A.W) (y : B.W) => r (F x) (H y)), ?_, ?_⟩
  · unfold SameHom at hF hH
    transfer +merge [eq, hk, hF, hH]
    cases eq
    cases hF
    cases hH
    congr
    funext x y
    exact propext (hk x y).symm
  · intro x y
    simp only [read]
    transfer +merge
    rfl

end SectionConjecture.LogBound.SeedEstimates.CircleSeed
