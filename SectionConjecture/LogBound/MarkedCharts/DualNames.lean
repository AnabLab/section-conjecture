import SectionConjecture.LogBound.MarkedCharts.CharacterCover

/-!
# Read character coordinates without a second marking

Trmark 338–371. Reindex each named torsor once, then use the original
tuple for every visit on the character system. This is the convention
for the moving labels in `Smooth.rawSong`.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.MarkedCharts.SystemNames

open AlgebraicGeometry Matrix
open OAI.NumberTheory.Transcendence Groups
open PeriodBounds MarkedSystems
open EtalePathAction (Line)
open LevelTorsors TorusCharts.LevelMarkings

attribute [local instance] finite decidable

variable {R : Type} [CommRing R] [ConnectedSpace (PrimeSpectrum R)]
    {x y : R →+* ℂ} {J N : Type} {A : J → Type}
    [∀ j, CommRing (A j)] [∀ j, Algebra R (A j)]
    {b l : ℕ} (S : SystemNames A x N b)

/-- Name the dual systems using exactly the same factors of the original cover. -/
def dual : SystemNames A x N b where
  index := S.index
  size := S.size
  finite := S.finite
  decidable := S.decidable
  monodromy n := glDual.comp (S.monodromy n)
  cover n := characterCover (S.cover n)
  full n := (S.full n).character
  identify n := (S.full n).character_iso.choose.trans (S.identify n)

/-- The common and internal frames both obey this equation. In
particular a relative change on the labels requires no new section. -/
theorem dual_value (p : Line x y) (f : Frames A y) (hl : l ≤ b) (n : N) :
    S.dual.value p f hl n = glDual (S.value p f hl n) := by
  let u := (f (S.index n)).comp (S.identify n).toAlgHom
  change reduce hl ((S.full n).character.matrix p
    (u.comp (S.full n).character_iso.choose.toAlgHom)) =
    glDual (reduce hl ((S.full n).matrix p u))
  rw [(S.full n).character_iso.choose_spec, reduce_dual]

end SectionConjecture.LogBound.MarkedCharts.SystemNames
