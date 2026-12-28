import SectionConjecture.LogBound.JointPlan.Centres.SplitScalarFrame

/-!
# Free-output restrictions on the scalar summand

After the moving graph has been split off, the scalar remainder has
zero coefficient copy. Its four ordinary inputs may be kept or dropped
independently. No constraint is imposed on the output.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres.WireSide

open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows
open MarkedWires Restriction
open scoped Alphabet

variable {W I X O : FI} {h d R : ℕ}

local notation "L" => LongScalar (systems W h d R I X O)

def scalarSlice (keepI keepC keepX keepN : Bool) : Set (L → ℂ) :=
  {v | ∃ i t x n o, v = scalarVector (W := W) 0 i t x n o ∧
    (keepI = false → i = 0) ∧ (keepC = false → t = 0) ∧
    (keepX = false → x = 0) ∧ (keepN = false → n = 0)}

theorem mem_scalarSlice_iff (keepI keepC keepX keepN : Bool)
    (D : Coeff h d R → ℂ) (i : I.α → ℂ) (t : ℂ) (x n : X.α → ℂ) (o : O.α → ℂ) :
    scalarVector (W := W) D i t x n o ∈ scalarSlice keepI keepC keepX keepN ↔
      D = 0 ∧ (keepI = false → i = 0) ∧ (keepC = false → t = 0) ∧
        (keepX = false → x = 0) ∧ (keepN = false → n = 0) := by
  constructor
  · rintro ⟨i', t', x', n', o', e, hi, hc, hx, hn⟩
    refine ⟨funext fun l => congrFun e (.inl (.inl l)), ?_, ?_, ?_, ?_⟩
    · intro h
      rw [hi h] at e
      exact funext fun l => congrFun e (.inl (.inr l))
    · intro h
      rw [hc h] at e
      exact congrFun e (.inr (.inl ()))
    · intro h
      rw [hx h] at e
      exact funext fun l => congrFun e (.inr (.inr (.inl l)))
    · intro h
      rw [hn h] at e
      exact funext fun l => congrFun e (.inr (.inr (.inr (.inl l))))
  · rintro ⟨rfl, hi, hc, hx, hn⟩
    exact ⟨i, t, x, n, o, rfl, hi, hc, hx, hn⟩

private def scalarKept (keepI keepC keepX keepN : Bool) : L → Bool
  | .inl (.inl _) => false
  | .inl (.inr _) => keepI
  | .inr (.inl _) => keepC
  | .inr (.inr (.inl _)) => keepX
  | .inr (.inr (.inr (.inl _))) => keepN
  | .inr (.inr (.inr (.inr _))) => true

variable {H : Ranks.Hodge h d R} {A : HodgeData (systems W h d R I X O).shape H}
    {arc : Bool} {p : Location A arc} (E : Extension p)

set_option maxHeartbeats 400000 in
/-- The same basis is adapted to all sixteen scalar choices. -/
theorem splitScalarFrame_adapted (keepI keepC keepX keepN : Bool) :
    Adapted (splitScalarFrame E).mat (scalarSlice keepI keepC keepX keepN) := by
  refine ⟨{l : L | scalarKept keepI keepC keepX keepN l = true}, ?_⟩
  intro v
  obtain ⟨D, i, t, x, n, o, rfl⟩ := exists_scalarVector v
  rw [splitScalarFrame_mulVec, mem_scalarSlice_iff, map_eq_zero_iff _ (centredCoeff_injective _)]
  constructor
  · rintro ⟨hD, hi, hc, hx, hn⟩ l hl
    rcases l with ((l | l) | ⟨⟩ | l | l | l)
    · exact congrFun hD l
    · exact congrFun (hi (Bool.eq_false_iff.mpr hl)) l
    · exact hc (Bool.eq_false_iff.mpr hl)
    · exact congrFun (hx (Bool.eq_false_iff.mpr hl)) l
    · exact congrFun (hn (Bool.eq_false_iff.mpr hl)) l
    · exact (hl rfl).elim
  · intro ok
    exact ⟨funext fun l => ok (.inl (.inl l)) (by simp [scalarKept]),
      fun h => funext fun l => ok (.inl (.inr l)) (by simp [scalarKept, h]),
      fun h => ok (.inr (.inl ())) (by simp [scalarKept, h]),
      fun h => funext fun l => ok (.inr (.inr (.inl l))) (by simp [scalarKept, h]),
      fun h => funext fun l => ok (.inr (.inr (.inr (.inl l)))) (by simp [scalarKept, h])⟩

end SectionConjecture.LogBound.JointPlan.Centres.WireSide
