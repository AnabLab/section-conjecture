import SectionConjecture.LogBound.EndpointFlags.Removal

/-!
# The actual common and arc lists for one request

Section 21.7 (`sec:fivechecks`) and Theorem 19.1
(`thm:pair5`), part (2). The endpoints are fixed by the
ordered products and the seeds, before supplying the atlas.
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

variable [ValuedLatticeLaws] {X : Type} [PseudoMetricSpace X]

namespace Position
open Polylogarithm FinalReturns
variable (p : S.O → S.S → MonomialWeights S.Q)
    (w : S.O → I → MonomialWeights S.Q)
    (N : Z.inputs.α → MonomialWeights S.Q)
    (hp : ∀ o j, Independent i (p o j)) (hw : ∀ o j, Independent i (w o j))
    (hi : ∀ j, S.sel j ≠ i) (hd : S.D - 1 ≤ d₀)

variable {n : ℕ} (hn : 0 < n) (P : Flags.Presentation)
    [Finite P.registers.AB] (e : Equiv.Perm (Fin n))
    (A : Fin n → Flags.Atlas P.registers.AB X (2 * (P.s + 4)))
    (u : Fin n → Position b K (tape b p w N) i h d W X)
    (ht : ∀ j, j ≠ .H → ∀ k, (u k).Tapped j ((A (e k)).ray (P.registers.reference j)))

/-- Enumerate the full arc points, including at H. -/
def sample : Flags.Sample where
  p := P
  n := n
  pos := hn
  X := X
  atlas := A
  z k := (u (e.symm k)).endpoint

/-- Construct the transport used by the five readings. There
is no separate matching assumption on the common references or
the outputs of the correction. -/
def transport : Flags.Transport where
  arc := sample p w N hn P e A u
  e := e
  Y := X
  point k := (u k).point
  ref j k := (u k).ref ((A (e k)).ray (P.registers.reference j))
  shared k := (u k).shared
  iso k := (u k).iso
  carries j hj k := (u k).carries j _ hj (ht j hj k)
  D k := (u k).terminal
  strip j hj k := (u k).strip p w N hp hw hi hd j hj _ (ht j hj k)
  compose := fun (k : Fin n) =>
    ((u k).compose).trans (congrArg (fun j => (u j).endpoint) (e.symm_apply_apply k).symm)

end Position

end
end SectionConjecture.LogBound.EndpointFlags
