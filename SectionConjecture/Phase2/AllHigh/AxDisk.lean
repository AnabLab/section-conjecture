import SectionConjecture.Phase2.AllHigh.AxPower
import SectionConjecture.Phase2.AllHigh.EndomorphismRank
import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Logarithmic disks and their algebraic closures

In §3, `lem:ax-product`, only strict positivity of the dimension of the analytic germ
is needed. It suffices to take a disk through the marked point with nonzero derivative.
We translate the marked point to the origin and use the logarithmic derivative, so the
statements do not depend on a choice of logarithmic chart.
-/

set_option autoImplicit false
noncomputable section

open SAV AlgebraicGeometry CategoryTheory

namespace SectionConjecture.Phase2.AllHigh

open AV HighProjection Module

/-- A holomorphic disk through the origin with logarithmic derivative `v`, immersed at zero.
We test the derivative at `z` by translating `a z` to the origin and evaluating regular germs.
The continuity condition ensures that the value of a germ only depends on its restriction
to a neighbourhood of the origin. -/
def IsLogDisk {P : AbVar ℂ} (r : ℝ) (a : ℂ → P.Point ℂ) (v : ℂ → LieC P) : Prop :=
  0 < r ∧ a 0 = 0 ∧ v 0 ≠ 0 ∧
  ContinuousOn (fun z => image (a z)) (Metric.ball 0 r) ∧
  ∀ z ∈ Metric.ball (0 : ℂ) r, ∀ b : P.sch.left.Raw, P.sch.left.RegAt (image (0 : P.Point ℂ)) b →
    HasDerivAt (fun t => (schemePt (a t - a z)).eval b) ((v z).raw b) z

/-- The derivative of the tuple of projections. -/
def powerDifferential (A : AbVar ℂ) (s : ℕ) :
    LieC (ambientPower A s) →ₗ[ℂ] (Fin s → LieC A) :=
  LinearMap.pi fun i => lieMap (represented_powerProjection A i)

/-- The inclusion of an abelian subvariety, as a represented homomorphism on points. -/
theorem represented_embedding {P : AbVar ℂ} (B : AV.Subvariety P) :
    Represented (B.embed (K := ℂ)) :=
  ⟨B.varietyInclusion, fun _ => rfl⟩

end SectionConjecture.Phase2.AllHigh
