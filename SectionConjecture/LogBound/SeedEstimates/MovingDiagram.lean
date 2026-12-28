import SectionConjecture.LogBound.SeedEstimates.GeometricTree

/-!
# The ordinary moving diagram before specialization

Statement for #2721, trperiod 1129–1155 and trmark 7–18, 49–58, 95–111.
The generation and spreading input is still needed. This file fixes the
data that the chart, column and two-centre arguments must use in common.

The geometric construction supplies the order. The manuscript prescribes
no canonical list or association of sums. Use one chosen `d` with its
`D.Exhibits d` throughout. The lists of inputs and arrows alone do not
determine the parentheses or the tree. The systems of the scalar factor
and the central restriction and quotient are separate.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink Availability
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Nonstandard Grid Transport
open scoped LaurentSeries

variable {R P ι : Type} [CommRing R] [Tangent.Current] {φ : P → R →+* ℂ}
  {n : FI} {B : P → PointComparison n}
  {Y : ∀ (K : Type) [Field K], (R →+* K) → ModuleFlag K⸨X⸩ n}

/-- One factor, or the whole sum, in its original ordered coordinates.
The weight flag uses degree minus weight. -/
structure MovingSystem (R P : Type) [CommRing R] where
  n : FI
  shot : P → PointComparison n
  flag : ∀ (K : Type) [Field K], (R →+* K) → ModuleFlag K⸨X⸩ n
  weight : ModuleFlag ℚ n

/-- Ordinary data on a chosen open. Each entry of `blocks` is a factor of
the final direct sum before specialization. Its Boolean is true precisely
for a cold target adjoined for a central map. Every occurrence has its own
position. `inputs` lists fuel occurrences and `arrows` lists the arrows
in postorder, as in `Plan.inputs` and `Plan.arrows`. -/
structure Bare (R P ι : Type) [CommRing R] [Finite ι] where
  π : MvPolynomial ι ℚ →+* R
  onto : Function.Surjective π
  φ : P → R →+* ℂ
  inputs : List (Input R P)
  arrows : List (Σ i j, Arrow R i j)
  blocks : List (MovingSystem R P × Bool)
  root : MovingSystem R P

/-- The ordinary rational flag in the same Betti coordinates as every
marked comparison. -/
def WeightAt (B : P → PointComparison n) (W : ModuleFlag ℚ n) : Prop :=
  ∀ p k, (W.vecScale (Rat.castHom ℂ)) k = (B p).M.W (-k)

/-- Strictness for the rational weights along the arrows before specialization.
The image and inverse image use the very Betti matrices whose agreement
and rank are required by the corresponding plan constructors. The restriction
after specialization still needs the prescribed rational read image of #3905. -/
def Plan.Strict (d : Plan φ n B Y) : ModuleFlag ℚ n → Prop := by
  induction d with
  | fuel s => exact WeightAt s.shot
  | @plus _ _ X Z _ _ _ _ a b =>
    exact fun W => WeightAt (fun p => (X p).sum (Z p)) W ∧
      ∃ U V, a U ∧ b V ∧ W = U.plus V
  | @map _ _ _ Z _ _ f _ _ a =>
    exact fun W => WeightAt Z W ∧ ∃ U, a U ∧ W = U.map f.betti
  | @comap _ _ X _ _ _ f _ _ a =>
    exact fun W => WeightAt X W ∧ ∃ V, a V ∧ W = V.comap f.betti

/-- Cut only the top ordered sums of this plan. A block may itself have
been constructed using sums. No arrow is allowed above the cut. -/
inductive Cut {φ : P → R →+* ℂ} :
    {n : FI} → {B : P → PointComparison n} →
    {Y : ∀ (K : Type) [Field K], (R →+* K) → ModuleFlag K⸨X⸩ n} →
    Plan φ n B Y → ModuleFlag ℚ n → List (MovingSystem R P) → Prop
  | block {k : FI} {X F} (d : Plan φ k X F) (W : ModuleFlag ℚ k) (strict : d.Strict W) :
      Cut d W [⟨k, X, F, W⟩]
  | plus {i j : FI} {X Z F G} {a : Plan φ i X F} {b : Plan φ j Z G}
      {U V L L'} (left : Cut a U L) (right : Cut b V L') :
      Cut (a.plus b) (U.plus V) (L ++ L')

variable [Finite ι]

/-- The actual list of cold targets, in the supplied order and with repetitions. -/
def Bare.cold (D : Bare R P ι) : List (MovingSystem R P) :=
  (D.blocks.filter Prod.snd).map Prod.fst

/-- One and the same construction is required for the input charts and
both centre comparisons. Equality of roots includes the whole Laurent
family before specialization, the comparison and the original coordinates. -/
structure Bare.Exhibits (D : Bare R P ι)
    (d : Plan D.φ D.root.n D.root.shot D.root.flag) : Prop where
  inputs : d.inputs = D.inputs
  arrows : d.arrows = D.arrows
  sum : Cut d D.root.weight (D.blocks.map Prod.fst)
  still : ∀ p, (D.root.shot p).N = 0

/-- Geometric generation target for the prescribed ordinary data.
`Cut` sees only `D.blocks.map Prod.fst`, so changing the Boolean annotations
leaves this target unchanged. The producer must justify the cold labels
using the actual cold flags and target maps. -/
def Bare.Generated (D : Bare R P ι) : Prop :=
  ∃ d : Plan D.φ D.root.n D.root.shot D.root.flag, D.Exhibits d

/-- The state of the entire moving sum at zero in original de Rham coordinates.
The Betti table still needs the period and the fixed table change. -/
def Bare.atZero (D : Bare R P ι) (p : P) : ModuleFlag ℂ D.root.n :=
  (D.root.flag ℂ (D.φ p)).sp

/-- Reference lift target. Add the finite chart tests to all arrow entries.
One vector at the packet reference is required at every pick. There is no
twist hypothesis on analytic displacements. -/
def Bare.Lifts (D : Bare R P ι) : Prop :=
  ∀ (T : Set R), T.Finite →
    ∀ᵂ M, ∀ [BandRules M] [AutWorld M] {S : Transport.Scale}, Nonempty S.Pick →
      ∀ (mark : S.Pick → ★P) (x : ι → S.K),
      (∀ p j, S.twist p (x j) = ☆(D.φ ⬡(mark p) (D.π (MvPolynomial.X j)))) →
      ∃ ψ : R →+* S.K, (∀ j, ψ (D.π (MvPolynomial.X j)) = x j) ∧
        (∀ p, ∀ r ∈ T, S.twist p (ψ r) = ☆(D.φ ⬡(mark p) r)) ∧
        ∀ d : Plan D.φ D.root.n D.root.shot D.root.flag, D.Exhibits d →
          (Stage.mk ψ mark).entries d

end

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
