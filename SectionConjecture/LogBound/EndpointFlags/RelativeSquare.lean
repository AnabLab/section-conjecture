import SectionConjecture.LogBound.EndpointFlags.Transport
import SectionConjecture.LogBound.ScalarGates.RelativeRun

/-!
# The commutation square for the relative products

manuscript/pojunction.tex (`prop:scajunction`), Theorem 19.1 (`thm:pair5`), part (2).
The shared steps at a paired endpoint are kept as the actual relative gates
(`TorusCovariance.Ordered.relProducts`): every evaluated gate is its step rescaled on its own
fresh modes. The rescalings commute with every relabelling of the labels, so the moving
relabelling stays passive (`Modes.relPassive`). The relative products then satisfy the same
comparison as the additive ones (`Shared.relComparison`), with the same output change
(`Paths.relChange`). This gives the square of `Cloud.square` for the relative gates
(`Cloud.relSquare`), in the form used by `Cloud.compare` (`Cloud.relSquare_eventually`).
-/

namespace SectionConjecture.LogBound.EndpointFlags

noncomputable section
open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds
open Nonstandard Grid ValuedLattice DigitWindows Groups
open scoped Alphabet
open Filter Topology
open Flags DigitBlocks ScalarCopy Ranks Realization

variable {h d : ℕ}

open MarkedWires ShortTranslations
open FlagChanges
open OAI.NumberTheory.Transcendence.PadicSchanuel
variable {K : Region} {Z : Systems} {S : Polylogarithm.Shape}

open PolyAction PolynomialFrames
variable {I : Type} [Fintype I] [DecidableEq I] {d₀ : ℕ}

open Matrix RegisterMatch JointFlags NominatedFrames TorusCovariance
open scoped Classical
attribute [local instance] TorusCovariance.Run.fin TorusCovariance.Run.dec

open TerminalFrames LocalWeights
variable [HasFullValueGroup]
open Tensor Schanuel Schanuel.Presentation Schanuel.ShiftedLattice Filter
open PadicSchanuel.LatticeGeometry
open OAI.Analysis
open scoped ValuedScan

namespace Modes

variable (b : RegisterMatch.Layout Z S I d₀) (J : Type) [Fintype J] [DecidableEq J]
  {v : AbsoluteValue ℂ ℝ} {o : Vertex b.shape (2 ^ K.len)}

omit [HasFullValueGroup] in
/-- **The moving relabellings stay passive for the relative products**, with the splitting
of `Modes.ordered`. -/
theorem relPassive : {x : Vertex b.shape (2 ^ K.len)} → (q : Ordered v o x) →
    ∀ u, (∀ g, u * act b J K g = act b J K g * u) →
      (q.relProducts (act b J K)).Passive (Ordered.repeatOn (ordered (K := K) b J q).split u)
  | _, .start, _, hu => ⟨hu, Commute.one_right _, Commute.one_right _⟩
  | _, .add q _ c D A B _ _, u, hu => (relPassive q u hu).nextRel v c D A B

end Modes

variable {b : RegisterMatch.Layout Z S I d₀} {i : S.Q} {C : b.shape.Code}

namespace Shared

variable (a : Shared b K C i)

/-- The two ordered products of the relative gates, on the labels of `run`. -/
abbrev relRun := a.steps.relProducts (act b a.positions.α K)

/-- The moving change is passive for both relative products. -/
theorem relPassive (M : AddAut (Columns Z.moving.α K)) :
    a.relRun.Passive (a.indices.move M) :=
  Modes.relPassive (K := K) b a.positions.α a.steps
    ((labels M a.positions.α).prodCongr (Equiv.refl _)) (fun _ => rfl)

/-- **The relative product on the arc after the moving relabelling** is the shared
permutation times the relative product on the common branch, as in `comparison`. -/
theorem relComparison (M : AddAut (Columns Z.moving.α K)) :
    a.relRun.arc * matrix (a.indices.move M) =
      matrix (a.indices.bridge a.common a.final.reference.left M) * a.relRun.common := by
  have hv : Radicals.Tame (2 ^ K.len) LocalWeights.UltrametricAbsoluteValue.ν :=
    Or.inr ⟨LocalWeights.UltrametricAbsoluteValue.ultrametric,
      IntegralFrames.tame K.len a.final.odd⟩
  have he := a.steps.relIdentity (act b a.positions.α K) hv a.initial
  change a.relRun.arc = label a.relRun.act a.common a.final.reference.left * a.relRun.common
    at he
  rw [← (a.relPassive M).2.2.eq, he, label, ← mul_assoc, ← map_mul]
  rfl

end Shared

namespace Paths
attribute [local instance] group

variable {q : Shared b K C i} (a : Paths q h d)

/-- **The output change of the paths also compares the relative products.** -/
theorem relChange : q.relRun.arc * matrix a.input = matrix a.output * q.relRun.common := by
  have h1 : q.run.arc * matrix a.input = matrix a.output * q.run.common :=
    a.exists_change.choose_spec.1
  have h2 := q.comparison (a.a.raw a.c)
  have h3 : matrix a.output =
      matrix (q.indices.bridge q.common q.final.reference.left (a.a.raw a.c)) :=
    mul_right_cancel (h1.symm.trans h2)
  rw [h3]
  exact q.relComparison (a.a.raw a.c)

end Paths

variable {ι : Type}

open scoped Kronecker
namespace Cloud

variable {a : Cloud b K C i ι} (v : ∀ k, Paths (a.data k) h d)

/-- **Both relative products in the order of the final register**, as in `square`. -/
theorem relSquare (W : ValuedEnvironment ι) (k : ι) :
    ((a.data k).relRun.arc.val ⊗ₖ (1 : Matrix (a.sweep.modes k) (a.sweep.modes k) ℂ)) *
        (TapChanges.move (R := a.labels) W a.sweep.modes (fun l => (v l).input)).mat k =
      (TapChanges.move (R := a.labels) W a.sweep.modes (fun l => (v l).output)).mat k *
        ((a.data k).relRun.common.val ⊗ₖ (1 : Matrix (a.sweep.modes k) (a.sweep.modes k) ℂ)) :=
  extra_modes (Y := a.sweep.modes k) _ _ _ _ (v k).relChange

/-- **The eventual square for gates realizing the relative products**, the hypothesis of the
cloud comparison with the actual relative gates. -/
theorem relSquare_eventually {W : ValuedEnvironment ι}
    {P Q : ValuedAction.Gate W (a.labels.prod a.sweep.modes)}
    (hp' : ∀ᶠ k in W.U, P.mat k = (a.data k).relRun.arc.val ⊗ₖ
      (1 : Matrix (a.sweep.modes k) (a.sweep.modes k) ℂ))
    (hq' : ∀ᶠ k in W.U, Q.mat k = (a.data k).relRun.common.val ⊗ₖ
      (1 : Matrix (a.sweep.modes k) (a.sweep.modes k) ℂ)) :
    ∀ᶠ k in W.U, P.mat k *
        (TapChanges.move (R := a.labels) W a.sweep.modes (fun k => (v k).input)).mat k =
      (TapChanges.move (R := a.labels) W a.sweep.modes (fun k => (v k).output)).mat k *
        Q.mat k := by
  filter_upwards [hp', hq'] with k hk he
  rw [hk, he]
  exact relSquare v W k

end Cloud

end
end SectionConjecture.LogBound.EndpointFlags
