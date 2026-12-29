import SectionConjecture.LogBound.TorusCovariance.EndpointSquare
import SectionConjecture.LogBound.EndpointFlags.DigitComparison

/-!
# The two changes on the original labels

Pojunction 154–201 and Lemma 21.5. Carry the moving permutation through
both ordered transports. Read the resulting changes on the same initial
alphabet at the beginning and the end, even when the markings at the
beginning are distinct.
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

variable {b : RegisterMatch.Layout Z S I d₀} {J : Type}

namespace Modes

variable {X : Type} [Fintype X] [DecidableEq X] {D : Type}
    {v : AbsoluteValue ℂ ℝ} {o : Vertex b.shape (2 ^ K.len)}
    (p : GL b.shape.Wire (Word K) →* Equiv.Perm X)
    (e : X ≃ D × Ambient b J K)
    (he : ∀ g x, e (p g x) = ((e x).1, act b J K g (e x).2))

open OAI.Analysis.Fourier

/-- The passive coordinates of a supplied splitting stay passive
through the rescalings on the new Taylor factors. -/
theorem fromAlphabet_relPassive : {x : Vertex b.shape (2 ^ K.len)} →
    (q : Ordered v o x) → ∀ u, (∀ g, u * act b J K g = act b J K g * u) →
      (q.relProducts p).Passive (Ordered.repeatOn
        (fromAlphabet (b := b) p e he q).split u)
  | _, .start, u, hu => (fromAlphabet (b := b) (v := v) (o := o) p e he .start).passive u hu
  | _, .add q _ c n A B _ _, u, hu => (fromAlphabet_relPassive q u hu).nextRel v c n A B

/-- Include a passive moving permutation in both endpoint changes. -/
theorem bridge_square {t : Run b.shape (2 ^ K.len)} {z : Vertex b.shape (2 ^ K.len)}
    (f : Modes (K := K) b J t) (M : AddAut (Columns Z.moving.α K))
    (pass : t.Passive (f.move M)) (square : t.EndpointSquare o z) :
    t.arc * matrix (f.bridge o.first o.second M) =
      matrix (f.bridge z.first z.second M) * t.common := by
  unfold Run.EndpointSquare label at square
  rw [bridge, bridge, map_mul, map_mul, ← mul_assoc, ← pass.2.2.eq, mul_assoc, square,
    mul_assoc]

/-- One pair of permutations works for the absolute and relative products.
At either end its action on the original labels is the corresponding
change, with the same moving relabelling on both sides. -/
theorem fromAlphabet_squares {z : Vertex b.shape (2 ^ K.len)} (q : Ordered v o z)
    (tame : Radicals.Tame (2 ^ K.len) v) (M : AddAut (Columns Z.moving.α K)) :
    let f := fromAlphabet (b := b) p e he q
    let start := f.bridge o.first o.second M
    let stop := f.bridge z.first z.second M
    (q.products p).arc * matrix start = matrix stop * (q.products p).common ∧
    (q.relProducts p).arc * matrix start = matrix stop * (q.relProducts p).common ∧
    (∀ x, f.read (start x) = labels (b.change o.first o.second M) J (f.read x)) ∧
    (∀ x, f.read (stop x) = labels (b.change z.first z.second M) J (f.read x)) := by
  intro f start stop
  obtain ⟨base, rel⟩ := q.endpoint_squares p tame
  have move : (q.products p).Passive (f.move M) :=
    f.passive ((labels M J).prodCongr (Equiv.refl _)) (fun _ => rfl)
  have change : (q.relProducts p).Passive (f.move M) :=
    fromAlphabet_relPassive (b := b) p e he q
      ((labels M J).prodCongr (Equiv.refl _)) (fun _ => rfl)
  refine ⟨f.bridge_square M move base, ?_, f.changed o.first o.second M, f.changed z.first z.second M⟩
  let g : Modes (K := K) b J (q.relProducts p) :=
    ⟨f.base, f.split, f.action, fromAlphabet_relPassive (b := b) p e he q⟩
  exact g.bridge_square M change rel

end Modes

end
end SectionConjecture.LogBound.EndpointFlags
