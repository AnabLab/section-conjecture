import SectionConjecture.LogBound.EndpointFlags.Modes
import SectionConjecture.LogBound.TorusCovariance.Modes

/-!
# The ordered splitting in literal mode coordinates

Lemma 21.5 (`lem:fixD`) and §21 on the frequency register.
Track the actual order of the coordinates in `Ordered.products`.
This identifies a new passive block without reordering the
previous ones.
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

variable (b : RegisterMatch.Layout Z S I d₀) (J : Type) [Fintype J] [DecidableEq J]

namespace Modes

variable {v : AbsoluteValue ℂ ℝ} {o : Vertex b.shape (2 ^ K.len)}

/-- The splitting of `Ordered.decompose` chosen recursively,
so that forgetting the last mode is the second projection. -/
def ordered : {x : Vertex b.shape (2 ^ K.len)} →
    (q : Ordered v o x) → Modes (K := K) b J (q.products (act b J K))
  | _, .start =>
    ⟨Unit, (Equiv.uniqueProd (Ambient b J K) Unit).symm, fun _ _ => rfl,
      fun _ h => ⟨h, Commute.one_right _, Commute.one_right _⟩⟩
  | _, .add q i c D A B _ _ =>
    let e := ordered q
    { base := Fin D × e.base
      split := ((Equiv.refl (Fin D)).prodCongr e.split).trans (Equiv.prodAssoc _ _ _).symm
      action := by
        intro g j
        change ((j.1, (e.split ((q.products (act b J K)).act g j.2)).1),
          (e.split ((q.products (act b J K)).act g j.2)).2) =
          ((j.1, (e.split j.2).1), act b J K g (e.split j.2).2)
        rw [e.action]
      passive := fun u hu => (e.passive u hu).next v c D A B }

end Modes

end
end SectionConjecture.LogBound.EndpointFlags
