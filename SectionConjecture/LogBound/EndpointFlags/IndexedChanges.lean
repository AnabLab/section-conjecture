import SectionConjecture.LogBound.EndpointFlags.TwoChanges

/-!
# Endpoint changes in the coordinates of the paid gates

Pojunction 154–201 and Lemma 21.5. Use the same ordering of all the
accumulated modes for both products. Read the label after undoing that
ordering. This changes neither of the two permutations on the original
register.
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

open OAI.Analysis.PermutationMatrix

/-- Conjugate both label changes by the given ordering of the rows and columns. -/
theorem reindex_square {U V : Type} [Fintype U] [DecidableEq U]
    [Fintype V] [DecidableEq V] (f : U ≃ V) (x y : Equiv.Perm U) {G H : GL U ℂ}
    (square : H * matrix x = matrix y * G) :
    Matrix.reindex f f H.val * (f.permCongr x).pmat ℂ =
      (f.permCongr y).pmat ℂ * Matrix.reindex f f G.val := by
  have eq : H.val * x.pmat ℂ = y.pmat ℂ * G.val := congrArg Units.val square
  rw [mul_pmat, pmat_mul] at eq ⊢
  ext i j
  simpa only [Matrix.submatrix_apply, Matrix.reindex_apply, Equiv.permCongr_apply,
    show (f.permCongr y).symm = f.permCongr y.symm from rfl, Equiv.symm_apply_apply,
    id_eq] using congrFun (congrFun eq (f.symm i)) (f.symm j)

variable {b : RegisterMatch.Layout Z S I d₀} {J : Type}

namespace Modes

variable {X : Type} [Fintype X] [DecidableEq X] {D : Type}
    {v : AbsoluteValue ℂ ℝ} {o : Vertex b.shape (2 ^ K.len)}
    (p : GL b.shape.Wire (Word K) →* Equiv.Perm X)
    (e : X ≃ D × Ambient b J K)
    (he : ∀ g x, e (p g x) = ((e x).1, act b J K g (e x).2))

include he in
/-- On a nonempty gate alphabet, the two ordered products have a
single pair of endpoint changes with a surjective readout. The
absolute and relative products use the very same permutations. -/
theorem reindexed_squares {z : Vertex b.shape (2 ^ K.len)} (q : Ordered v o z)
    (tame : Radicals.Tame (2 ^ K.len) v) (M : AddAut (Columns Z.moving.α K))
    {U : Type} [Fintype U] [DecidableEq U] [Nonempty U] (f : (q.products p).labels ≃ U) :
    ∃ (start stop : Equiv.Perm U) (read : U → Labels (Register Z K) J),
      Function.Surjective read ∧
      Matrix.reindex f f (q.products p).arc.val * start.pmat ℂ =
        stop.pmat ℂ * Matrix.reindex f f (q.products p).common.val ∧
      Matrix.reindex f f (q.relProducts p).arc.val * start.pmat ℂ =
        stop.pmat ℂ * Matrix.reindex f f (q.relProducts p).common.val ∧
      (∀ x, read (start x) = labels (b.change o.first o.second M) J (read x)) ∧
      (∀ x, read (stop x) = labels (b.change z.first z.second M) J (read x)) := by
  let m := fromAlphabet (b := b) p e he q
  obtain ⟨sq, rel, first, last⟩ := fromAlphabet_squares (b := b) p e he q tame M
  refine ⟨f.permCongr (m.bridge o.first o.second M), f.permCongr (m.bridge z.first z.second M),
    m.read ∘ f.symm, (m.read_surjective (Nonempty.map f.symm inferInstance)).comp f.symm.surjective,
    reindex_square f _ _ sq, reindex_square f _ _ rel, ?_, ?_⟩
  · intro x
    rw [Function.comp_apply, Equiv.permCongr_apply, Equiv.symm_apply_apply]
    exact first _
  · intro x
    rw [Function.comp_apply, Equiv.permCongr_apply, Equiv.symm_apply_apply]
    exact last _

end Modes

end
end SectionConjecture.LogBound.EndpointFlags
