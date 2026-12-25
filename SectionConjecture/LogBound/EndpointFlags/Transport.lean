import SectionConjecture.LogBound.EndpointFlags.Paths
import SectionConjecture.LogBound.EndpointFlags.Passive
import SectionConjecture.LogBound.EndpointFlags.Cloud
import SectionConjecture.LogBound.TapChanges.Square

/-!
# The cloud comparison on the enlarged register

Theorem 19.1 (`thm:pair5`), part (2). Retain the
two final mode registers throughout the matrix square. The
same choice of changes works for every schedule.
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

/-- Change the marking *after* subtracting the individual
finite volumes. The same real translate may then be used on
either side. -/
theorem centered [ValuedLatticeLaws] {R Z : Reg ι}
    {F G : Taps.Family W R} {g : ∀ k, Equiv.Perm (R k)}
    {x : ValuedOriginComponent W (R.prod Z)} {t : ℝ}
    (h : TapChanges.Along F G g)
    (hx : x.val = shift (ValuedCenter.center (F.tapped Z).lat) t) :
    ((TapChanges.move W Z g).act x).val =
      shift (ValuedCenter.center (G.tapped Z).lat) t :=
  ValuedCenter.change (R := R.prod Z) (W := W) (r := x) (s := t)
    (x := (F.tapped Z).lat) (y := (G.tapped Z).lat)
    (fun k => (g k).prodCongr (Equiv.refl (Z k))) (h.push Z) hx

variable {a : Cloud b K C i ι}
    (v : ∀ k, Paths (a.data k) h d)

/-- The tapped common reference for a family of paths. -/
abbrev source (j : Test) (δ : Profile W) :=
  a.flag (fun k => (v k).common) (fun k => (v k).s) (fun k => (v k).ν) j δ

/-- The arc reference uses the constant coefficient conditions. -/
abbrev target (j : Test) (δ : Profile W) :=
  a.flag (fun k => (v k).arc) (fun k => (v k).s) (fun _ => origin h d) j δ

/-- All quotient labels agree along the output permutation. -/
theorem along (j : Test) (hj : j ≠ .H) (δ : Profile W) :
    TapChanges.Along (source v j δ) (target v j δ) (fun k => (v k).output) :=
  Eventually.of_forall fun k => (v k).exists_change.choose_spec.2 (δ.schedule k) j hj

/-- Put both actual products in the order of the final register. -/
theorem square (W : ValuedEnvironment ι) (k : ι) :
    ((a.data k).run.arc.val ⊗ₖ (1 : Matrix (a.sweep.modes k) (a.sweep.modes k) ℂ)) *
        (TapChanges.move (R := a.labels) W a.sweep.modes (fun l => (v l).input)).mat k =
      (TapChanges.move (R := a.labels) W a.sweep.modes (fun l => (v l).output)).mat k *
        ((a.data k).run.common.val ⊗ₖ (1 : Matrix (a.sweep.modes k) (a.sweep.modes k) ℂ)) :=
  extra_modes (Y := a.sweep.modes k) _ _ _ _ (v k).exists_change.choose_spec.1

end Cloud

end
end SectionConjecture.LogBound.EndpointFlags
