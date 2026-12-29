import SectionConjecture.LogBound.RegisterMatch.DigitRead
import SectionConjecture.LogBound.EndpointFlags.Routing

/-!
# Measured alphabets on the ordered lifts

Section 21, Lemma 21.5 and the scalar junction in the appendix. Read
the original digits under all the accumulated Taylor indices. The
auxiliary coordinates remain passive under both transports.
-/

set_option autoImplicit false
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

open Schanuel

variable {b : RegisterMatch.Layout Z S I d₀} {J : Type} [Fintype J]

namespace Modes

variable {X : Type} [Fintype X] [DecidableEq X] {D : Type}
    {v : AbsoluteValue ℂ ℝ} {o : Vertex b.shape (2 ^ K.len)}
    (p : GL b.shape.Wire (Word K) →* Equiv.Perm X)
    (e : X ≃ D × Ambient b J K)
    (he : ∀ g x, e (p g x) = ((e x).1, act b J K g (e x).2))

/-- A fixed reading of the initial alphabet, including any passive
coordinates, extends along the actual ordering of the Taylor modes. -/
def fromAlphabet : {x : Vertex b.shape (2 ^ K.len)} →
    (q : Ordered v o x) → Modes (K := K) b J (q.products p)
  | _, .start =>
    { base := D
      split := e
      action := he
      passive := by
        intro u hu
        refine ⟨?_, Commute.one_right _, Commute.one_right _⟩
        intro g
        apply Equiv.ext
        intro x
        apply e.injective
        change e (Ordered.repeatOn e u (p g x)) = e (p g (Ordered.repeatOn e u x))
        have readout (t : X) : e (Ordered.repeatOn e u t) = ((e t).1, u (e t).2) :=
          e.apply_symm_apply _
        rw [readout, he g x, he]
        erw [readout x]
        exact Prod.ext rfl (Equiv.congr_fun (hu g) (e x).2) }
  | _, .add q i c n A B _ _ =>
    let f := fromAlphabet q
    { base := Fin n × f.base
      split := ((Equiv.refl (Fin n)).prodCongr f.split).trans (Equiv.prodAssoc _ _ _).symm
      action := by
        intro g j
        change ((j.1, (f.split ((q.products p).act g j.2)).1),
          (f.split ((q.products p).act g j.2)).2) =
          ((j.1, (f.split j.2).1), act b J K g (f.split j.2).2)
        rw [f.action]
      passive := fun u hu => (f.passive u hu).next v c n A B }

omit [Fintype J] in
/-- Even with extra Taylor indices, every original label is read if
the product has at least one entry. -/
theorem read_surjective {t : Run b.shape (2 ^ K.len)} (f : Modes (K := K) b J t)
    (live : Nonempty t.labels) : Function.Surjective f.read := by
  obtain ⟨x⟩ := live
  intro z
  obtain ⟨u, w, h⟩ := b.onto z
  refine ⟨f.split.symm ((f.split x).1, u, w), ?_⟩
  rw [read, Equiv.apply_symm_apply]
  exact h

end Modes

end
end SectionConjecture.LogBound.EndpointFlags
