import SectionConjecture.LogBound.Active.Arrows
import SectionConjecture.LogBound.ScalarCopy.Equations

/-!
# The scalar sublist is an arrow on every valid band

Lemma 17.3 (`lem:inclusion`). Use the integral inclusion with
no shift in the marker levels. The two flag tests may come
from different equations, or from a split dormant list.
-/

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence.PeriodBounds
open Nonstandard Grid ValuedLattice
open scoped Alphabet
open Filter Topology

namespace SectionConjecture.LogBound.ScalarCopy

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds Groups
open PadCalculus Availability Active

variable [M : World] [Arith M] [BandRules M]
variable {k β : ★ ℝ} {a : ★ Arena} {c : ℕ} (m : GridSystem k a c)
variable {I J : Type} [DecidableEq I] [Fintype I] [FrameIx I]
  [DecidableEq J] [Fintype J] [FrameIx J]
variable {L : Band} {X : Case J} {Y : Case (I ⊕ J)}
variable {w : J → ℝ} {v : I ⊕ J → ℝ}

omit [DecidableEq I] [Fintype I] [FrameIx I] [Fintype J] [FrameIx J] [BandRules M] in
/-- The only nonzero entries of the inclusion are the copied units. -/
theorem lowers (h : ∀ j, v (.inr j) = w j) :
    Lowers w v (matInr I J (★ ℝ)) := by
  rintro (i | j) k hk
  · simp [matInr] at hk
  · have e : j = k := by
      by_contra hne
      simp [matInr, hne] at hk
    exact (h j).le.trans_eq (congrArg w e)

/-- The shared scalar coordinates have the induced active and
dormant flags. We require this only on the full scalar sublist. -/
structure Shared (X : Case J) (Y : Case (I ⊕ J)) : Prop where
  active : FlagInterpolation.pull (matInr I J _) Y.F = X.F
  dormant : FlagInterpolation.pull (matInr I J _) Y.G = X.G

/-- Arrow on every valid band, before subquotients. In particular
no splitting of the underlying lattice is required. -/
theorem inclusion (g : m.Generic β) (hl : Valid k L)
    (hx : Markers k X w) (hy : Markers k Y v) (gx : X.Good k) (gy : Y.Good k)
    (h : ∀ j, v (.inr j) = w j) (s : Shared X Y) :
    Arr (L.inr (ixOf I) (ixOf J)) ((measure m g).run L X) ((measure m g).run L Y) := by
  have : Giant k := ⟨m.huge_k⟩
  rw [← Band.zMap_matInr L I J]
  refine Active.arrow m g hl hx hy gx gy ?_ ?_ ?_ ?_
  · rw [map_matInr]
    exact max_inr
  · rw [map_matInr]
    exact lowers h
  · rw [map_matInr, map_matInr, ← s.active]
    exact FlagInterpolation.Maps.of_pull
  · rw [map_matInr, map_matInr, ← s.dormant]
    exact FlagInterpolation.Maps.of_pull

end
end SectionConjecture.LogBound.ScalarCopy
