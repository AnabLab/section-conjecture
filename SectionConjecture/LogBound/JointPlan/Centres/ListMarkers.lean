import SectionConjecture.LogBound.JointPlan.Centres.ColumnMarkers
import SectionConjecture.LogBound.JointPlan.Centres.MatrixDisplay
import SectionConjecture.LogBound.JointPlan.Centres.ReducedGraph

/-!
# The ambient markers on the diagonal of the two coefficient lists

Trperiod 1240–1278, trrank 94–115 and Proof-Bands §11. Start on the
moving lattice before its Tate shift. The moving and duplicate rows
of the presentation are both tested. On the diagonal the second test
is stronger on D, even though a lift of D can have moving entries.
The forgotten subspace is cut out with the shifted markers.

`MovingCuts.of_columns` uses complex lifts. For the integral shifts
in `PairAt`, `lift_of_moving` instead transfers a given integral
solution, with the same kernel coordinates on every good lift.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.JointPlan.Centres.Restriction

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows
open OAI.AlgebraicGeometry.ZilberPink Nonstandard Grid ValuedLattice
open scoped Alphabet Matrix
open MarkedWires FlagInterpolation

variable {W I X O : FI} {h d R : ℕ} {a : Restriction W h d R}
  {H : Ranks.Hodge h d R}

/-- The Tate shift applies to every moving coordinate, including
the kernel. Here it is in log units, before rounding a digit shift. -/
def twistMarker {ι : Type} (R : ℕ) (energy : ℝ) (μ : ι → ℝ) (j : ι) : ℝ :=
  μ j + (200 * (R : ℝ) + energy - R)

/-- Pull the cut itself back through the Tate shift. -/
theorem twist_cutoff {ι : Type} (R : ℕ) (energy : ℝ) (μ : ι → ℝ) (r : ℝ) (x : ι → ℂ) :
    x ∈ cutoff (twistMarker R energy μ) r ↔
      x ∈ cutoff μ (r - (200 * (R : ℝ) + energy - R)) := by
  exact ⟨fun hx j hj => hx j (sub_lt_iff_lt_add.mp hj),
    fun hx j hj => hx j (sub_lt_iff_lt_add.mpr hj)⟩

namespace Basis

variable (b : a.Basis)

/-- The original moving vector, in complex coordinates. The same
matrix gives the saturated lattice in every digit band. -/
def movingVector (z : a.forgotten.α → ℂ) (P : Request h d → ℂ) (D : Coeff h d R → ℂ) :
    W.α → ℂ :=
  b.moving.map (Int.cast : ℤ → ℂ) *ᵥ Sum.elim z (Sum.elim P D)

/-- Before duplication the weight of a P column carries the
factor one half and the degree of a D column carries factor one. -/
def movingWeight : Request h d ⊕ Coeff h d R → ℝ :=
  Sum.elim (fun j => (R : ℝ) + (j.degree : ℝ) / 2) (fun z => (R : ℝ) + z.2.degree)

/-- The quotient and kernel filtrations induced from the original moving restriction,
before the common twist and before adjoining the second copy of D. -/
structure MovingCuts (μ : W.α → ℝ) (m : a.forgotten.α → ℝ) : Prop where
  image : ∀ r P D,
    (∃ z, b.movingVector z P D ∈ cutoff μ r) ↔
      (∀ j : Request h d, r < (R : ℝ) + (j.degree : ℝ) / 2 → P j = 0) ∧
      (∀ j (ν : Request h (R - 1)), r < (R : ℝ) + ν.degree → D (j, ν) = 0)
  kernel : ∀ r z, b.movingVector z 0 0 ∈ cutoff μ r ↔ z ∈ cutoff m r

variable (A : HodgeData (systems W h d R I X O).shape H) (energy : ℝ) (μ : W.α → ℝ)

/-- The marking in the ordinary coordinates of the full list. Only
the original wires are shifted. The duplicate already has its final
input marker and the output has offset zero. -/
def listMarker : ListIndex (systems W h d R I X O).shape → ℝ :=
  Sum.elim (Sum.elim (Sum.elim (twistMarker R energy μ)
    (fun z => columnMarker R energy (.inr z)))
    (fun _ => 200 * (R : ℝ) + energy)) (scalarMarker A energy)

variable {K : Region} {F : ShortTranslations.Frame h K.len}
  {c : Central (systems W h d R I X O).shape K h d}
  (p : (b.diagram I X O).Presents c F)

/-- In every presentation of the graph a cutoff tests the moving
vector, the literal D copy, the four inputs and the free output.
In particular no support assumption is made about the lift of D. -/
theorem vector_cutoff (r : ℝ) (z : a.forgotten.α → ℂ) (P : Request h d → ℂ)
    (D : Coeff h d R → ℂ) (i : I.α → ℂ) (t : ℂ) (x n : X.α → ℂ) (o : O.α → ℂ) :
    ((b.diagram I X O).presentation p).vector z P D i t x n o ∈ cutoff (listMarker A energy μ) r ↔
      b.movingVector z P D ∈ cutoff (twistMarker R energy μ) r ∧
      (∀ j (ν : Request h (R - 1)), r < 200 * (R : ℝ) + energy + 200 * ν.degree →
        D (j, ν) = 0) ∧
      (r < 200 * (R : ℝ) + energy → i = 0 ∧ t = 0 ∧ x = 0 ∧ n = 0) ∧
      (∀ j, r < 200 * ((A.outputColumns j).val.degree : ℝ) → o j = 0) := by
  constructor
  · intro hv
    refine ⟨fun j hj => hv (.inl (.inl (.inl j))) hj, fun j ν hj => ?_,
      fun hr => ⟨funext fun j => hv (.inl (.inr j)) hr, hv (.inr (.inl ())) hr,
        funext fun j => hv (.inr (.inr (.inl j))) hr,
        funext fun j => hv (.inr (.inr (.inr (.inl j)))) hr⟩,
      fun j hj => hv (.inr (.inr (.inr (.inr j)))) hj⟩
    rw [← ((b.diagram I X O).presentation p).duplicate_apply z P D i t x n o (j, ν)]
    exact hv _ hj
  · rintro ⟨hz, hd, hi, ho⟩ (((j | ⟨j, ν⟩) | j) | j | j | j | j) hj
    · exact hz j hj
    · exact (((b.diagram I X O).presentation p).duplicate_apply z P D i t x n o (j, ν)).trans (hd j ν hj)
    · exact congrFun (hi hj).1 j
    · exact (hi hj).2.1
    · exact congrFun (hi hj).2.2.1 j
    · exact congrFun (hi hj).2.2.2 j
    · exact ho j hj

variable {μ} {m : a.forgotten.α → ℝ}

/-- To realise the moving quotient cutoff it suffices to lift each
ordinary monomial at its own jump. The complex linear combination
may depend on the lift. This does not select any integral shift. -/
theorem MovingCuts.of_columns
    (kernel : ∀ r z, b.movingVector z 0 0 ∈ cutoff μ r ↔ z ∈ cutoff m r)
    (lower : ∀ r z P D, b.movingVector z P D ∈ cutoff μ r →
      Sum.elim P D ∈ cutoff movingWeight r)
    (lift : ∀ j, ∃ z, b.movingVector z (unitP j) (unitD j) ∈ cutoff μ (movingWeight j)) :
    b.MovingCuts μ m := by
  refine ⟨?_, kernel⟩
  intro r P D
  constructor
  · rintro ⟨z, hz⟩
    have h := lower r z P D hz
    exact ⟨fun j hj => h (.inl j) hj, fun j ν hj => h (.inr (j, ν)) hj⟩
  rintro ⟨hp, hd⟩
  choose z hz using lift
  let y := Sum.elim P D
  have hy : y ∈ cutoff movingWeight r := by
    rintro (j | ⟨j, ν⟩) hj
    · exact hp j hj
    · exact hd j ν hj
  let v (j : Request h d ⊕ Coeff h d R) := Sum.elim (z j) (Sum.elim (unitP j) (unitD j))
  have hv : Sum.elim (∑ j, y j • z j) y = ∑ j, y j • v j := by
    funext k
    rcases k with k | k | k
    · simp only [v, Sum.elim_inl, Finset.sum_apply, Pi.smul_apply]
    · simp [v, y, unitP, Finset.sum_apply]
    · simp [v, y, unitD, Finset.sum_apply]
  refine ⟨∑ j, y j • z j, ?_⟩
  intro i hi
  rw [movingVector, hv, Matrix.mulVec_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [Matrix.mulVec_smul, Pi.smul_apply]
  by_cases hj : r < movingWeight j
  · rw [hy j hj, zero_smul]
  exact smul_eq_zero_of_right _ (hz j i ((not_lt.mp hj).trans_lt hi))

/-- The common shift changes the constant part of both moving
weights from R to m₀. The coefficient slope is still one. -/
theorem MovingCuts.twist (g : b.MovingCuts μ m) (r : ℝ)
    (P : Request h d → ℂ) (D : Coeff h d R → ℂ) :
    (∃ z, b.movingVector z P D ∈ cutoff (twistMarker R energy μ) r) ↔
      (∀ j : Request h d, r < 200 * (R : ℝ) + energy + (j.degree : ℝ) / 2 → P j = 0) ∧
      (∀ j (ν : Request h (R - 1)), r < 200 * (R : ℝ) + energy + ν.degree → D (j, ν) = 0) := by
  simp only [twist_cutoff, g.image]
  constructor <;> rintro ⟨hp, hd⟩ <;>
    exact ⟨fun j hj => hp j (by linarith), fun j ν hj => hd j ν (by linarith)⟩

/-- On the diagonal the new coefficient marker dominates the old
one, so the moving test remains necessary only on P. For sufficiency
we must still lift P and D together in the moving restriction. -/
theorem MovingCuts.image_iff (g : b.MovingCuts μ m) (r : ℝ)
    (P : Request h d → ℂ) (D : Coeff h d R → ℂ)
    (i : I.α → ℂ) (t : ℂ) (x n : X.α → ℂ) (o : O.α → ℂ) :
    ((b.diagram I X O).presentation p).image (cutoff (listMarker A energy μ) r) P D i t x n o ↔
      Extension.markers A energy r P D i t x n o := by
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨hz', hd, hi, ho⟩ := (b.vector_cutoff A energy μ p r z P D i t x n o).mp hz
    exact ⟨((g.twist b energy r P D).mp ⟨z, hz'⟩).1, hd, hi, ho⟩
  · rintro ⟨hp, hd, hi, ho⟩
    have hd' (j : Request h d) (ν : Request h (R - 1))
        (hν : r < 200 * (R : ℝ) + energy + ν.degree) : D (j, ν) = 0 :=
      hd j ν (by linarith [Nat.cast_nonneg (α := ℝ) ν.degree])
    obtain ⟨z, hz⟩ := (g.twist b energy r P D).mpr ⟨hp, hd'⟩
    exact ⟨z, (b.vector_cutoff A energy μ p r z P D i t x n o).mpr ⟨hz, hd, hi, ho⟩⟩

/-- No duplicate, equation or scalar marker changes the filtration
of the moving kernel. It receives exactly the same twist as W. -/
theorem MovingCuts.kernel_iff (g : b.MovingCuts μ m) (r : ℝ) (z : a.forgotten.α → ℂ) :
    ((b.diagram I X O).presentation p).vector z 0 0 0 0 0 0 0 ∈ cutoff (listMarker A energy μ) r ↔
      z ∈ cutoff (twistMarker R energy m) r := by
  rw [b.vector_cutoff A energy μ p, twist_cutoff, g.kernel, twist_cutoff]
  exact ⟨And.left, fun hz => ⟨hz, fun _ _ _ => rfl, fun _ => ⟨rfl, rfl, rfl, rfl⟩,
    fun _ _ => rfl⟩⟩

/-- The duplicate of a unit column always fits at the diagonal
marker. The entire test for a lift therefore takes place on W. -/
theorem lift_iff (μ : W.α → ℝ) (j : Request h d ⊕ Coeff h d R) (z : a.forgotten.α → ℂ) :
    ((b.diagram I X O).presentation p).vector z (unitP j) (unitD j) 0 0 0 0 0 ∈
        cutoff (listMarker A energy μ) (columnMarker R energy j) ↔
      b.movingVector z (unitP j) (unitD j) ∈
        cutoff μ (columnMarker R energy j - (200 * (R : ℝ) + energy - R)) := by
  rw [b.vector_cutoff A energy μ p, twist_cutoff]
  refine ⟨And.left, fun hz => ⟨hz, ?_, fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun _ _ => rfl⟩⟩
  intro k ν hν
  refine ite_eq_right ?_
  rintro rfl
  exact (lt_irrefl _ hν)

/-- The moving inequality used for a unit lift. It is an equality
on P and possibly strict on D after duplication. -/
theorem movingWeight_le (j : Request h d ⊕ Coeff h d R) :
    movingWeight j ≤ columnMarker R energy j - (200 * (R : ℝ) + energy - R) := by
  cases j with
  | inl l =>
    simp only [movingWeight, columnMarker, Sum.elim_inl]
    linarith
  | inr l =>
    simp only [movingWeight, columnMarker, Sum.elim_inr]
    linarith [Nat.cast_nonneg (α := ℝ) l.2.degree]

/-- An integral solution at the original moving marker remains a
solution after duplication. This is the pointwise input for choosing
bounded shifts over the whole set of good lifts. -/
theorem lift_of_moving (μ : W.α → ℝ) (j : Request h d ⊕ Coeff h d R)
    (z : a.forgotten.α → ℤ)
    (hz : b.movingVector (fun k => (z k : ℂ)) (unitP j) (unitD j) ∈
      cutoff μ (movingWeight j)) :
    ((b.diagram I X O).presentation p).vector (fun k => (z k : ℂ)) (unitP j) (unitD j) 0 0 0 0 0 ∈
      cutoff (listMarker A energy μ) (columnMarker R energy j) := by
  rw [b.lift_iff A energy p μ]
  exact fun k hk => hz k ((movingWeight_le energy j).trans_lt hk)

/-- A fixed allowance for the duplicated coefficient markers and
all the scalar markers, independent of the Hodge frame at a lift. -/
def fixedBound (R : ℕ) (energy : ℝ) : ℝ := |200 * (R : ℝ) + energy| + 400 * R

/-- The scalar and equation inputs all have marker m₀. -/
theorem fixedBound_input (R : ℕ) (energy : ℝ) :
    |200 * (R : ℝ) + energy| ≤ fixedBound R energy :=
  le_add_of_nonneg_right (by positivity)

/-- Even the highest D input is counted with slope 200. -/
theorem fixedBound_duplicate (z : Coeff h d R) :
    |columnMarker R energy (.inr z)| ≤ fixedBound R energy := by
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  have hz : (z.2.degree : ℝ) ≤ R := by
    exact_mod_cast z.2.degree_le.trans (Nat.sub_le R 1)
  rw [abs_of_nonneg (by positivity)]
  linarith

/-- The output degree budget is controlled by the same constant,
uniformly under any relabelling of the output monomials. -/
theorem fixedBound_scalar (j : (systems W h d R I X O).shape.shared.α) :
    |scalarMarker A energy j| ≤ fixedBound R energy := by
  rcases j with j | j | j | j
  · exact fixedBound_input R energy
  · exact fixedBound_input R energy
  · exact fixedBound_input R energy
  change |200 * ((A.outputColumns j).val.degree : ℝ)| ≤ _
  rw [abs_of_nonneg (by positivity)]
  have ho : ((A.outputColumns j).val.degree : ℝ) ≤ 2 * (R : ℝ) := by
    exact_mod_cast (A.outputColumns j).property.le.trans (Nat.sub_le _ 1)
  unfold fixedBound
  linarith [abs_nonneg (200 * (R : ℝ) + energy)]

/-- The full marker range needs only the fixed allowance and the
original moving range enlarged by the absolute Tate shift. -/
def markerBound (R : ℕ) (energy B : ℝ) : ℝ :=
  max (fixedBound R energy) (B + |200 * (R : ℝ) + energy - R|)

/-- One bound on the full list, before choosing the two lifts and
their output labellings. -/
theorem listMarker_le {B : ℝ} (hw : ∀ j, |μ j| ≤ B)
    (j : ListIndex (systems W h d R I X O).shape) :
    |listMarker A energy μ j| ≤ markerBound R energy B := by
  rcases j with ((j | j) | j) | j
  · exact le_max_of_le_right ((abs_add_le _ _).trans (add_le_add (hw j) le_rfl))
  · exact le_max_of_le_left (fixedBound_duplicate energy j)
  · exact le_max_of_le_left (fixedBound_input R energy)
  · exact le_max_of_le_left (fixedBound_scalar A energy j)

/-- Choose the marker radius once for a fixed pair of moving
markings. The bound survives all changes of the jets and of the
output columns at the geometric lifts. -/
theorem exists_listMarker_radius (R : ℕ) (energy : ℝ) (u v : W.α → ℝ) :
    ∃ P : ℕ, ∀ {h d : ℕ} {I X O : FI} {H : Ranks.Hodge h d R}
      (A A' : HodgeData (systems W h d R I X O).shape H)
      (j : ListIndex (systems W h d R I X O).shape),
      |listMarker A energy u j| ≤ P ∧ |listMarker A' energy v j| ≤ P := by
  let B := ∑ j, (|u j| + |v j|)
  have hb (j : W.α) : |u j| + |v j| ≤ B :=
    Finset.single_le_sum (f := fun j => |u j| + |v j|)
      (fun i _ => by positivity) (Finset.mem_univ j)
  have hu (j : W.α) : |u j| ≤ B :=
    (le_add_of_nonneg_right (abs_nonneg _)).trans (hb j)
  have hv (j : W.α) : |v j| ≤ B :=
    (le_add_of_nonneg_left (abs_nonneg _)).trans (hb j)
  obtain ⟨P, hP⟩ := exists_nat_gt (markerBound R energy B)
  refine ⟨P, ?_⟩
  intro h d I X O H A A' j
  exact ⟨(listMarker_le A energy hu j).trans hP.le, (listMarker_le A' energy hv j).trans hP.le⟩

/-- The actual marker vector and the two ordinary bases give
`CentralFlags` for the same reduction of the integral diagram.
This is the display used in each of the two fields of `PairAt`.
No choice of integral shifts enters the flag computation. -/
theorem MovingCuts.centralFlags {arc : Bool} {loc : Location A arc} {E : Extension loc}
    {U V : FlagMatrix (systems W h d R I X O).shape}
    {G J : Tape ℂ (Source a.forgotten h d R)} (g : b.MovingCuts μ m)
    (q : BlockTests ((b.diagram I X O).presentation p) E U V G J)
    (hu : U.Exhibits ((b.diagram I X O).presentation p) arc)
    (hv : V.Exhibits ((b.diagram I X O).presentation p) arc) (B : ℝ) :
    let e := (b.diagram I X O).presentation p
    let m' := twistMarker R energy m
    CentralFlags e E (e.display A energy m' (listMarker A energy μ) U V B) energy m' :=
  q.centralFlags energy _ _ B hu hv (g.image_iff b A energy p) (g.kernel_iff b A energy p)

end Basis
end
end SectionConjecture.LogBound.JointPlan.Centres.Restriction
