import SectionConjecture.LogBound.SeedEstimates.GradedPivot
import OAI.NumberTheory.Transcendence.Groups.RSys.RectField

/-!
# Filtered splittings in the original coordinates

For M3–M5 of the moving system. The graded minor is computed in numbered
coordinates. Returning to the given coordinates simply permutes the entries
of the filtered section or retraction, preserving their cost.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates

open OAI.AlgebraicGeometry.ZilberPink.Availability
open OAI.NumberTheory.Transcendence Groups Matrix MatrixApprox PeriodBounds
open FlagInterpolation

variable {K : Type} [Field K] {I J U V : Type}
    [Fintype I] [Fintype J] [Fintype U] [Fintype V] {A : Tape K U} {B : Tape K V}

omit [Fintype J] in
private theorem renumber_maps (e : U ≃ I) (f : V ≃ J) {g : Matrix V U K}
    (h : Maps A B g) :
    Maps (push (basisMap K e) A) (push (basisMap K f) B) (reindex f e g) := by
  rw [← push_le, ← push_mul, ← msq_basisMap f e, push_mul]
  exact (push_gc _).monotone_l (push_le.mpr h)

private theorem renumber_split [DecidableEq U] [DecidableEq I]
    (e : U ≃ I) (f : V ≃ J) {g : Matrix V U K} {r : Matrix U V K}
    (h : Split A B g r) :
    Split (push (basisMap K e) A) (push (basisMap K f) B) (reindex f e g) (reindex e f r) := by
  refine ⟨?_, renumber_maps e f h.maps, renumber_maps f e h.retract⟩
  rw [reindex_apply, reindex_apply, submatrix_mul_equiv, h.left, submatrix_one_equiv]

variable {L : Type} [Field L] [LinearOrder L] [IsStrictOrderedRing L]
    [Readout L K] {p : L → Prop} {g : Matrix J I K}

/-- The section chosen in numbered coordinates has the same cost in the original bases. -/
theorem splitEpi_renumber [DecidableEq V] [DecidableEq J] (e : U ≃ I) (f : V ≃ J)
    (h : SplitEpi p A B (g.submatrix f e)) :
    SplitEpi p (push (basisMap K e) A) (push (basisMap K f) B) g := by
  obtain ⟨r, hs, hc⟩ := h
  have h' := renumber_split f e hs
  have eq : reindex f e (g.submatrix f e) = g := (reindex f e).apply_symm_apply g
  rw [eq] at h'
  exact ⟨_, h', hc.reindex e f⟩

/-- The retraction chosen in numbered coordinates has the same cost in the original bases. -/
theorem splitMono_renumber [DecidableEq U] [DecidableEq I] (e : U ≃ I) (f : V ≃ J)
    (h : SplitMono p A B (g.submatrix f e)) :
    SplitMono p (push (basisMap K e) A) (push (basisMap K f) B) g := by
  obtain ⟨r, hs, hc⟩ := h
  have h' := renumber_split e f hs
  have eq : reindex f e (g.submatrix f e) = g := (reindex f e).apply_symm_apply g
  rw [eq] at h'
  exact ⟨_, h', hc.reindex e f⟩

end SectionConjecture.LogBound.SeedEstimates
