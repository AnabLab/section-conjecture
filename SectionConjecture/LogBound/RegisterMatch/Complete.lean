import SectionConjecture.LogBound.RegisterMatch.Ordered
import SectionConjecture.LogBound.NominatedFrames.Digits

/-!
# The full endpoint permutation

Proposition `prop:scajunction`. The moving and toric actions
are read in the same two frames on both lists. An optional
residual permutation acts on the target labels.
-/

namespace SectionConjecture.LogBound.RegisterMatch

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

namespace Layout

variable (b : Layout Z S I d₀)


open NominatedFrames JointFlags
variable (R : Ingress Z K h d) (r a c : Chart Z K h S Y y)
    {m j W s : ℕ} {ν : Request h d}

/-- Use just the changes determined by these endpoint charts. -/
def step : Transition (view b.dup R r a) (view b.dup R r c) :=
  transition b.dup R r a c (b.others a.torus c.torus)

omit [Fintype I] [DecidableEq I] in
/-- The full change of coordinates underlying all four flags
is the same as the one derived on the polynomial register. -/
theorem both :
    ((b.step R r a c).change s ν).both = b.change a.torus c.torus (a.raw c) := rfl

variable {J : Type} {D : Type}
    {B : Type} (e : D ≃ B × Labels (b.shape.Wire → Word K) J)
    (p : Equiv.Perm D)

/-- Read the transformed ambient labels and then apply the
residual permutation at the target. -/
def finish
    (M : Set (Move ((view b.dup R r c).central.registers s (origin h d))))
    (g : ((view b.dup R r c).central.shared s (origin h d)).Γ M)
    (u : Labels (Columns Z.moving.α K) J) (i : D) : Labels (Register Z K) J :=
  ((view b.dup R r c).central.shared s (origin h d)).ρ M J g
    (b.read (labels (a.raw c) J u) (e (p i)).2)

/-- The formula on the unreduced label set realizes the exact
permutation `total`, even if the enlarged data are redundant. -/
theorem complete
    (M : Set (Move ((view b.dup R r c).central.registers s (origin h d))))
    (g : ((view b.dup R r c).central.shared s (origin h d)).Γ M)
    (u : Labels (Columns Z.moving.α K) J) (i : D)
    (hi : b.read (labels (a.raw c) J u) (e (p i)).2 =
      labels (b.change a.torus c.torus (a.raw c)) J (b.read u (e i).2)) :
    b.finish R r a c e p M g u i =
      (b.step R r a c).total s ν J M g (b.read u (e i).2) := by
  unfold finish
  rw [hi]
  rfl

end Layout

end
end SectionConjecture.LogBound.RegisterMatch
