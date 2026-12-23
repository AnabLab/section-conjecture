import SectionConjecture.LogBound.RankTests.Charge

/-!
# A restricted jet test in the two directions

Sections 14 and 17. The lower calculation requires morphisms
of both tapes. Only the upper calculation uses simultaneous
frames. The tape before charging the jets need not admit such
a frame.
-/

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence.PeriodBounds
open Nonstandard Grid ValuedLattice
open scoped Alphabet
open Filter Topology

namespace SectionConjecture.LogBound.RankTests

noncomputable section

open PadCalculus Availability Active
open FlagInterpolation hiding ht Maps
variable [M : World] [Arith M] [BandRules M]
variable {D E : Type} [DecidableEq D] [Fintype D] [DecidableEq E] [Fintype E]
variable {k β : ★ ℝ} {P R : ℕ} {v : E → ℝ} {Y : Case E} {f : Matrix E D (★ ℤ)}

/-- A choice of restricted flags and integer parametrization.
The active tape `before` is used for counting only. -/
structure Test (k : ★ ℝ) (P R : ℕ) (v : E → ℝ) (f : Matrix E D (★ ℤ)) where
  X : Case D
  w : D → ℝ
  markers : Markers k X w
  costs : X.Costs k P
  small : MaxEntry (Subpower k) (f.map zReal)
  lowers : Lowers w v (f.map zReal)
  before : Tape (★ ℂ) D
  finite : ∃ n, Fits n before
  jets : Jets before X.F R

namespace Test

variable (s : Test k P R v f)

/-- The weight and two height terms before imposing the jets. -/
def uncut (r η : ℝ) := gross s.w s.before s.X.G r η

/-- All the charges on these columns. -/
def net (r η : ℝ) := s.uncut r η - 2 * η * s.jets.total

/-- A map into the unrestricted list on both flags. -/
structure Preserves (Y : Case E) : Prop where
  active : FlagInterpolation.Maps s.X.F Y.F ((f.map zReal).map cxMap)
  dormant : FlagInterpolation.Maps s.X.G Y.G ((f.map zReal).map cxMap)

/-- The retractions preserving the two filtrations may be different
from each other and from the one preserving the marker bounds. -/
structure Frames (β : ★ ℝ) (Y : Case E) : Prop where
  active : SplitMono (Poly (swell k β)) s.X.F Y.F ((f.map zReal).map cxMap)
  dormant : SplitMono (Poly k) s.X.G Y.G ((f.map zReal).map cxMap)
  retract : ∃ r : Matrix D E (★ ℝ), r * f.map zReal = 1 ∧
    MaxEntry (Subpower k) r ∧ Lowers v s.w r

/-- The stronger hypothesis always suffices for the lower test, too. -/
theorem Frames.preserves {s : Test k P R v f} (g : s.Frames β Y) : s.Preserves Y :=
  ⟨g.active.maps, g.dormant.maps⟩

omit [DecidableEq E] [Fintype E] in
/-- The net value calculated by the jet equations. -/
theorem charge (r η : ℝ) : Active.charge s.w s.X r η = s.net r η :=
  s.jets.charge_eq s.costs s.finite.choose_spec s.w r η

variable [FrameIx D] [FrameIx E] {a : ★ Arena} {c : ℕ} (m : GridSystem k a c)
variable {J : Band}

/-- Lower estimate from the morphism property. -/
theorem lower (h : m.Generic β) (hw : Wide k (OrientationData.margin P) J)
    (hy : Markers k Y v) (gy : Y.Good k) (map : s.Preserves Y) :
    s.net (st (J.right (sLog k))) (length m β) ≤
      st (size (pull (J.zMap f) ((measure m h).run J Y))) := by
  rw [← s.charge]
  exact induced m h hw s.markers hy s.costs gy s.small s.lowers map.active map.dormant

/-- Exact common-centre reading from simultaneous frames. -/
theorem exact_value (h : m.Generic β) (hw : Wide k (OrientationData.margin P) J)
    (hy : Markers k Y v) (gy : Y.Costs k P) (split : s.Frames β Y) :
    st (size (pull (J.zMap f) ((measure m h).run J Y))) =
      s.net (st (J.right (sLog k))) (length m β) := by
  obtain ⟨r, hr, hb, hl⟩ := split.retract
  rw [← s.charge]
  exact restriction m h hw s.markers hy s.costs gy s.small s.lowers
    hr hb hl split.active split.dormant

end Test

end
end SectionConjecture.LogBound.RankTests
