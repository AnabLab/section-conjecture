import SectionConjecture.LogBound.EndpointFlags.Actual
import SectionConjecture.LogBound.TerminalFrames.Aligned

/-!
# The actual relative terminal gate on the cloud

Theorem 19.1 (`thm:pair5`), part (2), equation (21.5)
(`eq:strip5`), for the actual relative terminal gate. The terminal
correction at each index is aligned (`TerminalFrames.Correction.Aligned`),
and the two evaluated steps agree eventually with `Route.basic` along
the two routes, with the jet rescaling on the right of the first step.

* `Cloud.collects_actual`: the actual units are collected in both directions over the
  returns of the first code.
* `Cloud.actualGate`: the bounded gate of the actual units.
* `Cloud.compare_actual`: the four receiving-place distances for the actual gate.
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
variable {K : Region} {Z : Systems} {S : Polylogarithm.Shape} {A : Type} [AddCommGroup A]
    {Y : A} {y : S.Q → ℂˣ}

open PolyAction PolynomialFrames
variable {I : Type} [Fintype I] [DecidableEq I] {d₀ : ℕ}

open Matrix RegisterMatch JointFlags NominatedFrames TorusCovariance
open scoped Classical
attribute [local instance] TorusCovariance.Run.fin TorusCovariance.Run.dec

open TerminalFrames LocalWeights LocalWeights.UltrametricAbsoluteValue
variable [HasFullValueGroup]
    {b : RegisterMatch.Layout Z S I d₀} {i : S.Q} {C : b.shape.Code}
open Tensor Schanuel Schanuel.Presentation Schanuel.ShiftedLattice Filter
open PadicSchanuel.LatticeGeometry
open OAI.Analysis
open scoped ValuedScan

variable {ι : Type} {W : ValuedEnvironment ι}

open scoped Kronecker
namespace Cloud

section Collects

variable (a : Cloud b K C i ι)
    (T₁ : ∀ k, GL (Fin (a.first k) × (a.data k).run.labels) ℂ)
    (T₂ : ∀ k, GL (Fin (a.second k) × Fin (a.first k) × (a.data k).run.labels) ℂ)

/-- **The actual terminal units are collected.** If the terminal corrections are eventually
aligned, and the evaluated first and second steps eventually agree with `Route.basic` along
the first and second routes, with the jet rescaling `diag((x_i)^k)` on the right of the
first step, then the actual units and their inverses are collected over the returns of the
first code. -/
theorem collects_actual (ha : ∀ᶠ k in W.U, (a.data k).final.Aligned)
    (hT₁ : ∀ᶠ k in W.U, ((T₁ k : GL _ ℂ) : Matrix _ _ ℂ) *
        (ScalarGates.modeScale (a.first k) ((a.data k).final.start i : ℂ) ⊗ₖ
          (1 : Matrix (a.data k).run.labels (a.data k).run.labels ℂ)) =
      (Route.basic (a.data k).run.act ν C (a.first k) (a.data k).final.firstRoute :
        Matrix _ _ ℂ))
    (hT₂ : ∀ᶠ k in W.U, ((T₂ k : GL _ ℂ) : Matrix _ _ ℂ) =
      (Route.basic (extend (a.data k).run.act (a.first k)) ν (a.data k).final.second
        (a.second k) (a.data k).final.secondRoute :
        Matrix (Fin (a.second k) × Fin (a.first k) × (a.data k).run.labels)
          (Fin (a.second k) × Fin (a.first k) × (a.data k).run.labels) ℂ)) :
    a.sweep.Collects W (fun k => (Correction.actual (T₁ k) (T₂ k)).val) ∧
      a.sweep.Collects W (fun k => (Correction.actual (T₁ k) (T₂ k)).inv) := by
  constructor
  · filter_upwards [ha, hT₁, hT₂] with k h1 h2 h3
    exact ((a.data k).final.collected_actual h1 (a.data k).run.act h2 h3).1
  · filter_upwards [ha, hT₁, hT₂] with k h1 h2 h3
    exact ((a.data k).final.collected_actual h1 (a.data k).run.act h2 h3).2

/-- The bounded gate of the actual terminal units. -/
def actualGate (ha : ∀ᶠ k in W.U, (a.data k).final.Aligned)
    (hT₁ : ∀ᶠ k in W.U, ((T₁ k : GL _ ℂ) : Matrix _ _ ℂ) *
        (ScalarGates.modeScale (a.first k) ((a.data k).final.start i : ℂ) ⊗ₖ
          (1 : Matrix (a.data k).run.labels (a.data k).run.labels ℂ)) =
      (Route.basic (a.data k).run.act ν C (a.first k) (a.data k).final.firstRoute :
        Matrix _ _ ℂ))
    (hT₂ : ∀ᶠ k in W.U, ((T₂ k : GL _ ℂ) : Matrix _ _ ℂ) =
      (Route.basic (extend (a.data k).run.act (a.first k)) ν (a.data k).final.second
        (a.second k) (a.data k).final.secondRoute :
        Matrix (Fin (a.second k) × Fin (a.first k) × (a.data k).run.labels)
          (Fin (a.second k) × Fin (a.first k) × (a.data k).run.labels) ℂ)) :
    ValuedAction.Gate W (a.labels.prod a.sweep.modes) :=
  a.sweep.gateOf (fun k => Correction.actual (T₁ k) (T₂ k))
    (a.collects_actual T₁ T₂ ha hT₁ hT₂).1 (a.collects_actual T₁ T₂ ha hT₁ hT₂).2

end Collects

open Polylogarithm FinalReturns
variable (p : S.O → S.S → MonomialWeights S.Q)
    (w : S.O → I → MonomialWeights S.Q)
    (N : Z.inputs.α → MonomialWeights S.Q)
    (hp : ∀ o j, Independent i (p o j)) (hw : ∀ o j, Independent i (w o j))
    (hi : ∀ j, S.sel j ≠ i) (hd : S.D - 1 ≤ d₀)
    (a : Cloud b K (tape b p w N) i ι)
    (v : ∀ k, Paths (a.data k) h d)
    (j : Test) (hj : j ≠ .H) (δ : Profile W)
    (T₁ : ∀ k, GL (Fin (a.first k) × (a.data k).run.labels) ℂ)
    (T₂ : ∀ k, GL (Fin (a.second k) × Fin (a.first k) × (a.data k).run.labels) ℂ)

variable [ValuedLatticeLaws]
    {P Q : ValuedAction.Gate W (a.labels.prod a.sweep.modes)}
    {x y : ValuedOriginComponent W (a.labels.prod a.sweep.modes)} {t : ℝ}

include hp hw hi hd hj

/-- **The four receiving-place distances for the actual terminal gate.** The terminal
corrections are aligned and the evaluated steps agree with `Route.basic`, as in
`collects_actual`. `P` and `Q` form an eventual square with the moving change on the input
and the change of taps on the output. The tested point is arbitrary. -/
theorem compare_actual (ha : ∀ᶠ k in W.U, (a.data k).final.Aligned)
    (hT₁ : ∀ᶠ k in W.U, ((T₁ k : GL _ ℂ) : Matrix _ _ ℂ) *
        (ScalarGates.modeScale (a.first k) ((a.data k).final.start i : ℂ) ⊗ₖ
          (1 : Matrix (a.data k).run.labels (a.data k).run.labels ℂ)) =
      (Route.basic (a.data k).run.act ν (tape b p w N) (a.first k) (a.data k).final.firstRoute :
        Matrix _ _ ℂ))
    (hT₂ : ∀ᶠ k in W.U, ((T₂ k : GL _ ℂ) : Matrix _ _ ℂ) =
      (Route.basic (extend (a.data k).run.act (a.first k)) ν (a.data k).final.second
        (a.second k) (a.data k).final.secondRoute :
        Matrix (Fin (a.second k) × Fin (a.first k) × (a.data k).run.labels)
          (Fin (a.second k) × Fin (a.first k) × (a.data k).run.labels) ℂ))
    (hs : ∀ᶠ k in W.U,
      P.mat k * (TapChanges.move (R := a.labels) W a.sweep.modes (fun k => (v k).input)).mat k =
        (TapChanges.move (R := a.labels) W a.sweep.modes (fun k => (v k).output)).mat k * Q.mat k)
    (hx : x.val = shift (ValuedCenter.center ((source v j δ).tapped a.sweep.modes).lat) t)
    (hy : y.val = shift (ValuedCenter.center ((target v j δ).tapped a.sweep.modes).lat) t)
    (z : ValuedOriginComponent W (a.labels.prod a.sweep.modes)) :
    dist ((a.actualGate T₁ T₂ ha hT₁ hT₂).act (P.act
      ((TapChanges.move (R := a.labels) W a.sweep.modes (fun k => (v k).input)).act z))) y =
        dist (Q.act z) x :=
  compare_of_collected p w N hp hw hi hd a v j hj δ (G := a.actualGate T₁ T₂ ha hT₁ hT₂)
    (a.collects_actual T₁ T₂ ha hT₁ hT₂).1
    (a.collects_actual T₁ T₂ ha hT₁ hT₂).2 hs hx hy z

end Cloud

end
end SectionConjecture.LogBound.EndpointFlags
