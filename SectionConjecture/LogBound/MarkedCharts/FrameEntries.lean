import SectionConjecture.LogBound.MarkedCharts.Transported
import SectionConjecture.LogBound.MarkedCharts.LevelFactors

/-!
# The two system entries of the full level family

Read the fixed frame and the one transported from home on the
prescribed level torsors. A single name has one entry throughout
the sum. The other sections of the tuple may be kept verbatim.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.MarkedCharts.LevelFactors

open AlgebraicGeometry Matrix OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems TorusCharts.LevelMarkings LevelTorsors

variable {H : Hall} {N I : Type} {ι : N → Type} [∀ n, Fintype (ι n)]
    [∀ n, DecidableEq (ι n)] {b : ℕ}
    {X : ∀ n, ArithmeticSystem 2 H (ι n)} {h : ∀ n, (X n).Integral}
    {F : ∀ n, Torsor H.A (GL (ι n) (ZMod (2 ^ (b + 1))))}
    (full : ∀ n, IsFrameTorsor (h n).onAnchorZ (b + 1) (F n))
    (u : I → H.Aˣ)

/-- Use the prescribed torsors and the given anchor identifications. -/
def atAnchor : SystemNames (family F u) (H.loc H.zero).toRingHom N (b + 1) where
  index := Sum.inl
  size := ι
  monodromy n := (h n).onAnchorZ
  cover := F
  full := full
  identify _ := AlgEquiv.refl

variable {s t : H.Mark} (r : H.Route (H.loc s) (H.loc t))
    (a : Frames (family F u) (H.loc t).toRingHom)

/-- The continuous frame in the chart of the current mark. -/
def here : Frames (family F u) (H.loc t).toRingHom
  | .inl n => (full n).tag.frame t
  | .inr i => a (.inr i)

/-- Carry every home frame on the same arithmetic route. -/
def carried : Frames (family F u) (H.loc t).toRingHom
  | .inl n => by
    change Sol (H.loc t).toRingHom (F n).A
    exact r.sol ((full n).tag.frame s)
  | .inr i => a (.inr i)

/-- The transport hypothesis of the ordered comparison, with the
two entries taken in the original family. -/
theorem carried_here (n : N) :
    (F n).pushSol
      (GeneralLinearGroup.map (PadicInt.toZModPow (b + 1)) ((h n).trZ s t r))
      (carried full u r a (.inl n)) = here full u a (.inl n) := by
  have e := (full n).tag.frame_transport s t r
  have eq : level (h n).onAnchorZ (b + 1) (H.moor s t r) =
      GeneralLinearGroup.map (PadicInt.toZModPow (b + 1)) ((h n).trZ s t r) :=
    congrArg (GeneralLinearGroup.map (PadicInt.toZModPow (b + 1)))
      ((h n).onAnchorZ_moor s t r)
  exact (congrArg (fun d => (F n).pushSol d (carried full u r a (.inl n))) eq.symm).trans e

end SectionConjecture.LogBound.MarkedCharts.LevelFactors
