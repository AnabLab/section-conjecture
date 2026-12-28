import SectionConjecture.LogBound.JointPlan.Centres.CentredEntries
import SectionConjecture.LogBound.JointPlan.Centres.ScalarTransport

/-!
# The split dormant basis on the long scalar list

TrRank 329–339. Recentring the independent copy of D and the free
output leaves the equation, constant and two ordinary input blocks
unchanged. This exhibits the given dormant tape on the entire list.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres.WireSide

open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows
open FlagInterpolation MarkedWires Restriction Matrix
open scoped Alphabet

variable {W I X O : FI} {h d R : ℕ} {H : Ranks.Hodge h d R}

local notation "L" => LongScalar (systems W h d R I X O)

def copySlot (u : Coeff h d R) : L := .inl (.inl u)
def outputSlot (u : O.α) : L := .inr (.inr (.inr (.inr u)))

variable (A : HodgeData (systems W h d R I X O).shape H) (z : Fin h → ℂ) (y : A.outputVariables.α → ℂ)

/-- Only the first and last summands change. -/
def scalarRecentre : (L → ℂ) →ₗ[ℂ] (L → ℂ) where
  toFun v := scalarVector (W := W) (centredCoeff z (v ∘ copySlot))
    (fun l => v (.inl (.inr l))) (v (.inr (.inl ())))
    (fun l => v (.inr (.inr (.inl l)))) (fun l => v (.inr (.inr (.inr (.inl l)))))
    (centredOut A y (v ∘ outputSlot))
  map_add' v w := by
    have hd : (v + w) ∘ copySlot = v ∘ copySlot + w ∘ copySlot := rfl
    have ho : (v + w) ∘ outputSlot = v ∘ outputSlot + w ∘ outputSlot := rfl
    simp only [hd, ho, map_add]
    funext l
    rcases l with ((l | l) | ⟨⟩ | l | l | l) <;> rfl
  map_smul' c v := by
    have hd : (c • v) ∘ copySlot = c • (v ∘ copySlot) := rfl
    have ho : (c • v) ∘ outputSlot = c • (v ∘ outputSlot) := rfl
    simp only [hd, ho, map_smul, RingHom.id_apply]
    funext l
    rcases l with ((l | l) | ⟨⟩ | l | l | l) <;> rfl

theorem scalarRecentre_vector (D : Coeff h d R → ℂ) (i : I.α → ℂ) (t : ℂ)
    (x n : X.α → ℂ) (o : O.α → ℂ) :
    scalarRecentre A z y (scalarVector (W := W) D i t x n o) =
      scalarVector (W := W) (centredCoeff z D) i t x n (centredOut A y o) := rfl

theorem scalarRecentre_mul :
    LinearMap.toMatrix' (scalarRecentre A (-z) (-y)) *
      LinearMap.toMatrix' (scalarRecentre A z y) = 1 := by
  rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]
  apply congrArg (fun f : (L → ℂ) →ₗ[ℂ] (L → ℂ) => LinearMap.toMatrix' f)
  apply LinearMap.ext
  intro v
  obtain ⟨D, i, t, x, n, o, rfl⟩ := exists_scalarVector v
  rw [LinearMap.comp_apply, scalarRecentre_vector, scalarRecentre_vector,
    centredCoeff_neg_centredCoeff, centredOut_neg_centredOut, LinearMap.id_apply]

def splitScalarDegree : L → ℤ
  | .inl (.inl a) => (R : ℤ) + a.2.degree
  | .inr (.inr (.inr (.inr l))) => (A.outputColumns l).val.degree
  | _ => R

variable {A} {arc : Bool} {p : Location A arc} (E : Extension p)

/-- Columns take centred coordinates back to the original register. -/
def splitScalarFrame : BlockFrame L where
  degree := splitScalarDegree A
  mat := LinearMap.toMatrix' (scalarRecentre A (-E.endpoint) (-E.output))
  unit := by
    apply isUnit_of_mul_isUnit_left (y := LinearMap.toMatrix' (scalarRecentre A E.endpoint E.output))
    rw [scalarRecentre_mul]
    exact isUnit_one

theorem splitScalarFrame_inv :
    (splitScalarFrame E).mat⁻¹ = LinearMap.toMatrix' (scalarRecentre A E.endpoint E.output) :=
  Matrix.inv_eq_right_inv (scalarRecentre_mul A E.endpoint E.output)

variable (D : Coeff h d R → ℂ) (i : I.α → ℂ) (t : ℂ) (x n : X.α → ℂ) (o : O.α → ℂ)

theorem splitScalarFrame_mulVec :
    (splitScalarFrame E).mat *ᵥ scalarVector (W := W) D i t x n o =
      scalarVector (W := W) (centredCoeff (-E.endpoint) D) i t x n (centredOut A (-E.output) o) := by
  change LinearMap.toMatrix' (scalarRecentre A (-E.endpoint) (-E.output)) *ᵥ _ = _
  rw [LinearMap.toMatrix'_mulVec, scalarRecentre_vector]

theorem splitScalarFrame_inv_mulVec :
    (splitScalarFrame E).mat⁻¹ *ᵥ scalarVector (W := W) D i t x n o =
      scalarVector (W := W) (centredCoeff E.endpoint D) i t x n (centredOut A E.output o) := by
  rw [splitScalarFrame_inv, LinearMap.toMatrix'_mulVec, scalarRecentre_vector]

set_option maxHeartbeats 400000 in
theorem splitScalarFrame_mem (k : ℤ) :
    scalarVector (W := W) D i t x n o ∈ (splitScalarFrame E).tape k ↔
      E.scalarDormant k D i t x n o := by
  rw [(splitScalarFrame E).shows.mem, splitScalarFrame_inv_mulVec]
  constructor
  · intro ok
    refine ⟨fun μ ν hν => ok (.inl (.inl (μ, ν))) hν, fun hk => ?_,
      fun l hl => ok (.inr (.inr (.inr (.inr l)))) hl⟩
    exact ⟨funext fun l => ok (.inl (.inr l)) hk, ok (.inr (.inl ())) hk,
      funext fun l => ok (.inr (.inr (.inl l))) hk,
      funext fun l => ok (.inr (.inr (.inr (.inl l)))) hk⟩
  · intro ok l hl
    rcases l with ((l | l) | ⟨⟩ | l | l | l)
    · exact ok.1 l.1 l.2 hl
    · exact congrFun (ok.2.1 hl).1 l
    · exact (ok.2.1 hl).2.1
    · exact congrFun (ok.2.1 hl).2.2.1 l
    · exact congrFun (ok.2.1 hl).2.2.2 l
    · exact ok.2.2 l hl

variable {E} {b : CentralBand} {c : WireSide W h d R b} {Q : BlockBases (systems W h d R I X O)}

theorem BlockBases.Readings.splitScalar_tape (q : Q.Readings c E) :
    (splitScalarFrame E).tape = Q.dormantScalar.tape := by
  funext k
  apply Submodule.ext
  intro v
  obtain ⟨D, i, t, x, n, o, rfl⟩ := exists_scalarVector v
  rw [splitScalarFrame_mem, q.dormantScalar]

end SectionConjecture.LogBound.JointPlan.Centres.WireSide
