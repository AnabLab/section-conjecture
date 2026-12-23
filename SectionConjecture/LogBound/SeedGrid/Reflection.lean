import SectionConjecture.LogBound.SeedGrid.Edges

/-!
# Complex conjugation on the marker and real edge

[A, §F.8], used for the grid in Appendix A and §23.8.
Use opposite signs on the two copies of a real Maxwell state
and then the isometry in macroscopic order.
-/

namespace SectionConjecture.LogBound.SeedGrid

noncomputable section

open OAI.NumberTheory.Transcendence
open PeriodBounds CuspComparison LimitStates Schanuel.MovingFlags
open Filter Topology

local instance : FullBandLaws := FullBandLaws.holds
local instance : FullBand.Core := FullBand.Core.holds

variable [Digit] {α : Type} {B : Batch α} [B.VanishingBatch] {K : LogScale B.U}
variable {a b : Activation B} {t : Therm}

open Matrix


omit [B.VanishingBatch] in
/-- The two copies of a real state are fixed under the
reflection as soon as the state has Maxwell symmetry. -/
theorem fixed {A : Arena} [A.FlagInterpolation] [A.Fold]
    {x : StateSpace A t Unit} (h : x.RMaxwell) : x.toComplex.conj = x.toComplex := by
  let g : Bool → Matrix Unit Unit ℝ := fun i => if i then -1 else 1
  let M := (blockDiagonal g).submatrix Prod.swap Prod.swap
  let e := Equiv.prodComm Bool Unit
  have eq : Matrix.reindex e e M = conjMatrix Unit := by
    ext ⟨⟨⟩, i⟩ ⟨⟨⟩, j⟩
    cases i <;> cases j <;> simp [M, g, e, Matrix.reindex_apply, conjMatrix_def, Matrix.blockDiagonal_apply]
  have det : M.det ≠ 0 := by
    simpa using (eq ▸ conjMatrix_det_ne Unit : (Matrix.reindex e e M).det ≠ 0)
  have dg : ∀ i, (g i).det ≠ 0 := by
    intro i
    cases i <;> simp [g]
  have fix : (fun i => x.act (g i)) = fun _ => x := by
    funext i
    cases i
    · exact StateSpace.act_one x
    · exact StateSpace.RMaxwell_neg h
  unfold StateSpace.conj StateSpace.toComplex StateSpace.power
  rw [← eq, StateSpace.act_reindex det, StateSpace.act_pile dg, fix]

/-- The real square is fixed in macroscopic order. -/
theorem fixed_band {y : FullBand B t Unit} (hy : y.RMaxwell) :
    y.toComplex.conj = y.toComplex := by
  obtain ⟨u, hu, hm⟩ := hy
  exact hu.toComplex.conj.eq_of_eventuallyEq hu.toComplex (hm.mono fun _ => fixed)

/-- The particular complex marker is fixed by conjugation. -/
theorem fixed_marker (B : Batch α) [B.VanishingBatch] (t : Therm) :
    (B.MC t).conj = B.MC t :=
  fixed_band (marker B t).1.rMaxwell

/-- Edge data survive conjugation when the marker is fixed. -/
theorem reflected {x y : ComplexBand B t Unit}
    (hx : x.Pure) (he : x.conj = x) (h : Activation.Edge x y) :
    Activation.Edge x y.conj := by
  have le : x ≤ y.conj := he ▸ FullBand.conj_le_conj.mpr h.le
  have len : y.conj.length - x.length = algebraMap ℝ _ t.width := by
    rw [FullBand.length_conj, h.length]
  have hs : x.sq y.conj = algebraMap ℝ _ (t.width ^ 2) := by
    rw [← he, FullBand.sq_conj, h.sq]
  have l : x.Local y.conj :=
    ⟨t.width, by rw [FullBand.le_iff.mp le, zero_add, FullBand.D_of_le le, len]⟩
  have sat : x.Saturated y.conj :=
    FullBand.Saturated.of_sq_ge le l (by rw [len, hs, sq, map_mul])
  exact ⟨sat.pure_iff.mp hx, le, len, hs⟩

/-- The negative activation has the same gain and distance
from the common marker. -/
theorem minus_edge (ha : a.ActivatedSeed K) (hw : 0 < t.width) :
    Activation.Edge (B.MC t) (a.N t) := by
  have e := plus_edge ha hw
  obtain ⟨_, _, hm, hs⟩ := ha
  rw [minus hm hs hw]
  exact reflected (marker B t).2.pure (fixed_marker B t) e

end
end SectionConjecture.LogBound.SeedGrid
