import SectionConjecture.LogBound.EndpointFlags.Tap

/-!
# A temperature schedule on a sequence of restrictions

Lemmas 21.4 and 21.5. The code reads the whole label at the
base temperature and records each intermediate temperature
by restricting the readout of the original two registers.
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

namespace Modes
variable {b : RegisterMatch.Layout Z S I d₀} {J : Type}
    {t : Run b.shape (2 ^ K.len)} (e : Modes (K := K) b J t)

open TerminalFrames
variable [Fintype J] (r : Central Z.shape K h d) (s : ℕ) (ν : Request h d)

/-- Quotient labels for one level are finite, including at
the two extremes of the filtration. -/
theorem finite (j : Test) (l : ℕ) :
    Finite (Labels ((r.registers s ν).reference j l) J) := by
  have : Finite (r.registers s ν).AB := by
    change Finite (Register Z K)
    infer_instance
  infer_instance

/-- All the level positions and their temperatures. -/
structure Schedule where
  length : ℕ
  level : Fin length → ℕ
  base : ℝ
  site : Fin length → ℝ

/-- Read on the actual label space, keeping all prior modes. -/
def flag (j : Test) (δ : Schedule) : Taps.Flag t.labels where
  J := Fin δ.length
  Q l := Labels ((r.registers s ν).reference j (δ.level l)) J
  fin l := @Fintype.ofFinite _ (finite (J := J) r s ν j (δ.level l))
  π l x := restrict ((r.registers s ν).reference j (δ.level l)) (e.read x)
  base := δ.base
  site := δ.site

end Modes

end
end SectionConjecture.LogBound.EndpointFlags
