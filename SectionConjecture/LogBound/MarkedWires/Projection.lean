import SectionConjecture.LogBound.MarkedWires.Raw
import SectionConjecture.LogBound.JointFlags.Action

/-!
# Projection to the shared scalar columns

Section 21, Lemma 21.5 (`lem:fixD`) and Addendum, Proposition `prop:partitions`. The action keeps the whole moving register.
-/

namespace SectionConjecture.LogBound.MarkedWires

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds
open Nonstandard Grid ValuedLattice DigitWindows Groups
open scoped Alphabet
open Filter Topology
open Flags DigitBlocks ScalarCopy Ranks Realization

variable {h d : ℕ}

variable {S : Shape} {K : Region}

open JointFlags
namespace Central

variable (a : Central S K h d) (s : ℕ) (ν : Request h d)

/-- On the unreduced list the projection to the copied
coordinates is the literal second projection. -/
def shared : JointFlags.Projection (a.registers s ν) where
  p := AddMonoidHom.snd _ _
  project q y := by
    exact (a.coefficients.presentation s ν).project_combine (q, y)

/-- The extended scalar transport acts trivially on all
exclusive inputs, including the full central source. -/
theorem shared_apply (g : AddAut (S.short K)) (x : S.long K) :
    ((a.shared s ν).extend g) x = ((x.1, g x.2) : S.long K) := by
  let f : S.short K → S.long K := fun y => (a.registers s ν).f y
  have hf (y) : f y = (0, y) := a.scalar s ν y
  change x - f x.2 + f (g x.2) = _
  rw [hf, hf]
  exact Prod.ext (by simp) (by simp)

/-- On the actual raw registers the generated group respects
the restriction partitions for every level of E, F, V and Λ,
also at the translated hyperplane. -/
theorem partitions (M : Set (Move (a.registers s ν))) (I : Type)
    (g : (a.shared s ν).Γ M) (j : Test) (hj : j ≠ .H) (l : ℕ) :
    ∃ e : Equiv.Perm (JointFlags.Labels ((a.registers s ν).reference j l) I),
      ∀ x : JointFlags.Labels (a.registers s ν).AB I,
        e (restrict ((a.registers s ν).reference j l) x) =
          restrict ((a.registers s ν).reference j l) ((a.shared s ν).ρ M I g x) := by
  have : Finite (a.registers s ν).AB := by
    change Finite (S.long K × S.short K)
    infer_instance
  exact (a.shared s ν).partitions M I g j hj l

end Central

end
end SectionConjecture.LogBound.MarkedWires
