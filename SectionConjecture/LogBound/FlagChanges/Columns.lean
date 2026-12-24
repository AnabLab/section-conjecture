import SectionConjecture.LogBound.FlagChanges.Unpack
import SectionConjecture.LogBound.FlagChanges.Presented

/-!
# Raw coordinate transport on the two registers

Lemma 20.2 (`lem:nominated`) and Section 21.7 (`sec:fivechecks`).
-/

namespace SectionConjecture.LogBound.FlagChanges

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds
open Nonstandard Grid ValuedLattice DigitWindows Groups
open scoped Alphabet
open Filter Topology
open Flags DigitBlocks ScalarCopy Ranks Realization

variable {h d : ℕ}

open MarkedWires ShortTranslations

variable {S : Shape} {K : Region}
variable {m s : ℕ} {ν : Request h d} {a a' : Central S K h d}

variable {e : AddAut (Columns S.source.α K)} (he : Carries e a.raw a'.raw)
  (u : Others S K)

/-- Simultaneously change both scalar copies, with the same
automorphism as in the full source. -/
def columns (s : ℕ) (ν μ : Request h d) :
    Change (a.registers s ν) (a'.registers s μ) where
  left := (e.prodCongr u.eqs).prodCongr u.short
  right := u.short
  middle := reindex he u
  commutes z y := by
    obtain ⟨⟨x, i⟩, rfl⟩ := (unpack a).symm.surjective z
    change ((e.prodCongr u.eqs).prodCongr u.short)
        ((a.registers s ν).inc (a.core x i, y)) =
      (a'.registers s μ).inc (a'.core (he.restrict x) (u.eqs i), u.short y)
    exact (congrArg ((e.prodCongr u.eqs).prodCongr u.short)
      (a.include_core s ν x i y)).trans
      (a'.include_core s μ (he.restrict x) (u.eqs i) (u.short y)).symm
  c := (Carries.top _).prod (Carries.bot _)
  cx := (Carries.top _).prod ((Carries.top _).prod (Carries.bot _))
  cxo := (Carries.top _).prod
    ((Carries.top _).prod ((Carries.bot _).prod (Carries.top _)))

/-- The affine law needs to be checked only on the original
central source, before adding the equation inputs. -/
theorem aligned_columns (f : ShortTranslations.Frame h K.len) (hc : Agrees m ν f.c)
    (hp : ∀ x, a'.poly (he.restrict x) = f.act d (a.poly x))
    (hw : ∀ j : ℕ, j ≤ s → Even.cut s K.len (j+1) - Even.cut s K.len j ≤ m) :
    Aligned (columns he u s ν (origin h d)) := by
  apply aligned _ f hc _ hw
  intro x
  exact hp (a.rawValues x).1

end
end SectionConjecture.LogBound.FlagChanges
