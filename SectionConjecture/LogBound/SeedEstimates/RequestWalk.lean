import SectionConjecture.LogBound.SeedEstimates.RequestSamples

/-!
# The ordinary Hodge flags of one requested expression

At the supplied return each detector reads both walks at the same
landing. Evaluate the operations of the original request in order.
The result uses the input's original index, including repeated slots.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Transport Period
open scoped Classical

universe z v

variable {K : IntermediateField ℚ ℂ} {P : Desk K → Prop} {d E : Subtype P}
    [Tangent.Current] {N : Generators d} {B : Tests N}

namespace PairRequest

/-- Original detector order, active leg followed by dual constant leg. -/
def walkFlag (q : PairRequest B E) (p : EmbeddingReturn E.1) (s : ℂ) :
    ModuleFlag ℂ q.frame :=
  let x := (q.mark p).y
  let a := Pi.single q.axis (q.D.1.eval (q.chain.back p).y q.slope)
  ModuleFlag.tensor (q.Y.hodge (q.Y.walk x a s)) (dualF (q.Y.hodge (q.Y.walk x 0 s)))

end PairRequest

namespace Requests

variable {s t : Input E.1.A (EmbeddingReturn E.1)} {q : Requests.{z,v} B E s}
    {r : Requests.{z,v} B E t} {a : q.Emission} {b : r.Emission}

/-- Ordinary active flag at the given occurrence, without a change of basis. -/
def Assembly.walk (f : Assembly q a) (p : EmbeddingReturn E.1) (z : ℂ) : ModuleFlag ℂ s.n := by
  induction f with
  | pair h => exact h.frame_eq ▸ h.walkFlag p z
  | unit => exact ModuleFlag.jump 0
  | dual _ ih => exact dualF ih
  | tensor _ _ ih jh => exact ih.tensor jh

theorem Assembly.walk_pair (h : PairRequest B E) (p : EmbeddingReturn E.1) (z : ℂ) :
    (⟨h.input.n, (Assembly.pair.{z,v} h).walk p z⟩ : Σ n : FI, ModuleFlag ℂ n) =
      ⟨h.frame, h.walkFlag p z⟩ := by
  have move {i j : FI} (e : i = j) (F : ModuleFlag ℂ i) :
      (⟨j, e ▸ F⟩ : Σ n : FI, ModuleFlag ℂ n) = ⟨i, F⟩ := by
    subst j
    rfl
  exact move h.frame_eq (h.walkFlag p z)

theorem Assembly.walk_unit (p : EmbeddingReturn E.1) (z : ℂ) :
    (Assembly.unit.{z,v} (B := B) (E := E)).walk p z = ModuleFlag.jump 0 := rfl

theorem Assembly.walk_dual (f : Assembly q a) (p : EmbeddingReturn E.1) (z : ℂ) :
    f.dual.walk p z = dualF (f.walk p z) := rfl

theorem Assembly.walk_tensor (f : Assembly q a) (g : Assembly r b) (p : EmbeddingReturn E.1)
    (z : ℂ) : (f.tensor g).walk p z = (f.walk p z).tensor (g.walk p z) := rfl

end Requests
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
