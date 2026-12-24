import SectionConjecture.LogBound.EndpointFlags.Transport
import SectionConjecture.LogBound.EndpointFlags.Finish

/-!
# Equality of the four distances at a paired endpoint

Theorem 19.1 (`thm:pair5`), part (2), equation (21.5)
(`eq:strip5`). This comparison is made on the full array of
shared modes and both terminal Taylor factors.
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

open TerminalFrames LocalWeights
variable [HasFullValueGroup]
    {b : RegisterMatch.Layout Z S I d₀} {i : S.Q} {C : b.shape.Code}
open Tensor Schanuel Schanuel.Presentation Schanuel.ShiftedLattice Filter
open PadicSchanuel.LatticeGeometry
open OAI.Analysis
open scoped ValuedScan

variable {ι : Type} {W : ValuedEnvironment ι}

open scoped Kronecker
namespace Cloud
open Polylogarithm FinalReturns
variable (p : S.O → S.S → MonomialWeights S.Q)
    (w : S.O → I → MonomialWeights S.Q)
    (N : Z.inputs.α → MonomialWeights S.Q)
    (hp : ∀ o j, Independent i (p o j)) (hw : ∀ o j, Independent i (w o j))
    (hi : ∀ j, S.sel j ≠ i) (hd : S.D - 1 ≤ d₀)
    (a : Cloud b K (tape b p w N) i ι)
    (v : ∀ k, Paths (a.data k) h d)
    (j : Test) (hj : j ≠ .H) (δ : Profile W)

variable [ValuedLatticeLaws]
    {P Q : ValuedAction.Gate W (a.labels.prod a.sweep.modes)}
    {x y : ValuedOriginComponent W (a.labels.prod a.sweep.modes)} {t : ℝ}

include hp hw hi hd hj

/-- The four receiving-place distances before averaging. P and Q
are bounded gates realizing the two ordered products. The input
on the arc differs by the moving change alone. The step D is
the actual terminal pair and all shifts in this statement agree. -/
theorem compare
    (hp' : ∀ᶠ k in W.U, P.mat k = (a.data k).run.arc.val ⊗ₖ
      (1 : Matrix (a.sweep.modes k) (a.sweep.modes k) ℂ))
    (hq' : ∀ᶠ k in W.U, Q.mat k = (a.data k).run.common.val ⊗ₖ
      (1 : Matrix (a.sweep.modes k) (a.sweep.modes k) ℂ))
    (hx : x.val = shift (ValuedCenter.center ((source v j δ).tapped a.sweep.modes).lat) t)
    (hy : y.val = shift (ValuedCenter.center ((target v j δ).tapped a.sweep.modes).lat) t)
    (z : ValuedOriginComponent W (a.labels.prod a.sweep.modes)) :
    dist ((a.sweep.gate W).act (P.act
      ((TapChanges.move (R := a.labels) W a.sweep.modes (fun k => (v k).input)).act z))) y =
        dist (Q.act z) x := by
  let M := TapChanges.move (R := a.labels) W a.sweep.modes (fun k => (v k).input)
  let D := TapChanges.move (R := a.labels) W a.sweep.modes (fun k => (v k).output)
  have hs : ∀ᶠ k in W.U, P.mat k * M.mat k = D.mat k * Q.mat k := by
    filter_upwards [hp', hq'] with k hk he
    rw [hk, he]
    exact square v W k
  have hd' : D.act x = y := Component.ext ((centered (along v j hj δ) hx).trans hy.symm)
  have ht : (a.sweep.gate W).act y = y := a.sweep.fixed _ (compatible p w N hp hw hi hd a
      (fun k => (v k).arc) (fun k => (v k).s) (fun _ => origin h d) j hj δ) hy
  rw [TapChanges.square hs]
  calc
    _ = dist (D.act (Q.act z)) y := by
      simpa only [ht] using (a.sweep.gate W).dist_eq (D.act (Q.act z)) y
    _ = dist (Q.act z) x := by simpa only [hd'] using D.dist_eq (Q.act z) x

end Cloud

end
end SectionConjecture.LogBound.EndpointFlags
