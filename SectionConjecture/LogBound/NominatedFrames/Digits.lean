import SectionConjecture.LogBound.NominatedFrames.Transition
import SectionConjecture.LogBound.PathReadings.Pair

/-!
# Matched paths give the four reference changes

Lemma 20.2 and Lemma 21.5 (`lem:fixD`), Addendum Proposition
`prop:partitions` with erratum A-2. Start from the long lifts,
before reading their changes on the chosen band.
-/

namespace SectionConjecture.LogBound.NominatedFrames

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
variable {K : Region} {Z : Systems} {S : Polylogarithm.Shape} {A L : Type} [AddCommGroup A] [Field L]
    {Y : A} {y : S.Q → Lˣ}

variable {I : Type} (E : Z.duplicate.α ≃ I × S.Pin) (R : Ingress Z K h d)
  (r a b : Chart Z K h S Y y)

open JointFlags
variable (u : Others Z.shape K) {m j W s : ℕ} {ν : Request h d}
  {c f : PathCoordinates.Mark h (2 ^ (j + m)) Y} {T : A}
  (hc : PathReadings.Paired m j c T ν) (hf : f.root = T)
  (e : 2 ^ (j + m) = W * 2 ^ K.len) (hw : W ≠ 0)
  (ha : a.path = PathLifts.cut c e hw (by positivity))
  (hb : b.path = PathLifts.cut f e hw (by positivity))
  (hlen : ∀ i : ℕ, i ≤ s → Even.cut s K.len (i+1) - Even.cut s K.len i ≤ m)

include hc hf ha hb hlen

/-- The same change works at every level, with the digits supplied by
the marked division point and the projected arc root. -/
theorem aligned : Aligned ((transition E R r a b u).change s ν) := by
  apply Transition.aligned _ _ hlen
  change Agrees m ν (a.path.frame b.path (a.torus.ratio b.torus) S.D).c
  rw [ha, hb]
  exact hc.change f hf e hw _ _

/-- For a fixed residual element, one complete label permutation
preserves and reflects equality of restrictions at all four tests
and all levels. The statement also covers empty strings. -/
theorem classes (J : Type)
    (M : Set (Move ((view E R r b).central.registers s (origin h d))))
    (g : ((view E R r b).central.shared s (origin h d)).Γ M) :
    let v := view E R r a
    let w := view E R r b
    let p := (transition E R r a b u).total s ν J M g
    ∀ x z : JointFlags.Labels (v.central.registers s ν).AB J,
    ∀ t : Test, t ≠ .H → ∀ l : ℕ,
      restrict ((w.central.registers s (origin h d)).reference t l) (p x) =
        restrict ((w.central.registers s (origin h d)).reference t l) (p z) ↔
      restrict ((v.central.registers s ν).reference t l) x =
        restrict ((v.central.registers s ν).reference t l) z := by
  intro v w p x z t ht l
  obtain ⟨q, hq⟩ := (transition E R r a b u).simultaneous
    (aligned E R r a b u hc hf e hw ha hb hlen) J M g t ht l
  exact (congrArg₂ Eq (hq x).symm (hq z).symm).to_iff.trans q.injective.eq_iff

end
end SectionConjecture.LogBound.NominatedFrames
