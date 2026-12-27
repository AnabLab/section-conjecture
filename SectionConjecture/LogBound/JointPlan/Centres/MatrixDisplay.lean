import SectionConjecture.LogBound.JointPlan.Centres.Simultaneous

/-!
# The unperturbed flags and lengths at one lift

Trperiod 1160–1210, 1274–1308 and trrank 74–99, 122–168. Use the
ordinary basis matrices on the full list. Measure both directions
before restricting to any row. The active bound also pays for the
common change of coordinates. The length of the forgotten block is
computed on the same tapes that are used in the two flag tests.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.JointPlan.Centres

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows
open FlagInterpolation MarkedWires
open scoped Matrix

variable {S : Shape} {K : Region} {h d R : ℕ} {L : FI}
  {a : Central S K h d} {H : Ranks.Hodge h d R} {arc : Bool}

/-- A basis of the complete list at one orientation with its
descending filtration indices. -/
structure FlagMatrix (S : Shape) where
  degree : ListIndex S → ℤ
  mat : Matrix (ListIndex S) (ListIndex S) ℂ
  unit : IsUnit mat

namespace FlagMatrix

variable (U : FlagMatrix S)

/-- The tape in ordinary coordinates. -/
def tape : Tape ℂ (ListIndex S) := push U.mat (std U.degree)

/-- The same basis displays every step. -/
theorem shows : Shows U.tape U.degree U.mat := ⟨U.unit, rfl⟩

/-- On the original list filtration membership is a test on the
lower coordinates in the inverse basis. -/
def passes (r : ℤ) (v : ListIndex S → ℂ) : Prop :=
  ∀ j, U.degree j < r → (U.mat⁻¹ *ᵥ v) j = 0

/-- Read the step directly against the inverse basis. -/
theorem mem_iff (r : ℤ) (v : ListIndex S → ℂ) : v ∈ U.tape r ↔ U.passes r v :=
  U.shows.mem

/-- The range condition can be checked before any jet restriction. -/
theorem fits_iff (P : ℕ) : Fits P U.tape ↔ InScale P U.degree := U.shows.fits_iff

private theorem inhabited_entries (S : Shape) :
    (Finset.univ : Finset (ListIndex S × ListIndex S)).Nonempty :=
  ⟨(.inr (.inl ()), .inr (.inl ())), Finset.mem_univ _⟩

/-- The least bound on the entries in both directions. There is
always a constant column, even when the moving list is empty. -/
def cost : ℝ :=
  Finset.univ.sup' (inhabited_entries S)
    (fun j => max ‖U.mat j.1 j.2‖ ‖U.mat⁻¹ j.1 j.2‖)

/-- Passing from entries to one bound has no dimension loss. -/
theorem cost_le_iff (B : ℝ) :
    U.cost ≤ B ↔ ∀ i j, ‖U.mat i j‖ ≤ B ∧ ‖U.mat⁻¹ i j‖ ≤ B := by
  simp [cost, Finset.sup'_le_iff]

/-- The subspaces that the chosen basis must exhibit before the
output is killed. At the arc only the forgotten block is needed. -/
structure Exhibits (e : Presentation a L R) (arc : Bool) : Prop where
  kernel : Adapted U.mat (Set.range fun z => e.vector z 0 0 0 0 0 0 0)
  rows : arc = false → ∀ mode i c x n, Adapted U.mat (e.preliminary mode i c x n)

variable {U} {e : Presentation a L R}

/-- The ambient frame retains the displayed subspaces when its
entry bound is enlarged, for instance to cover conversion. -/
theorem Exhibits.simultaneous (hU : U.Exhibits e arc) {B : ℝ} (hc : U.cost ≤ B) :
    Simultaneous e arc U.tape B :=
  ⟨U.degree, U.mat, U.shows, (U.cost_le_iff B).mp hc, hU.kernel, hU.rows⟩

end FlagMatrix

namespace Presentation

variable (e : Presentation a L R) (A : HodgeData S H) (energy : ℝ)
  (m : L.α → ℝ) (μ : ListIndex S → ℝ) (U V : FlagMatrix S) (B : ℝ)

/-- The six readings at arbitrary right endpoint and active length.
The raw kernel is read before charging any equation. -/
def readings (r η : ℝ) : RankProfiles.Data
  | .eta => η
  | .scalar => HodgeData.scalarLength R r energy
  | .base => RankTests.gross m (e.kernel U.tape) (e.kernel V.tape) r η +
      HodgeData.coefficientKernel h d R r energy η
  | .eqs => (Fintype.card S.equations.α : ℝ) * HodgeData.scalarLength R r energy
  | .inputs => (Fintype.card S.inputs.α : ℝ) * HodgeData.scalarLength R r energy
  | .output => A.outputLength r

/-- Display at one lift. Use the larger of the active entry cost and
the conversion allowance B. On the arc B can be zero. -/
def display : Display S where
  active := U.tape
  dormant := V.tape
  marker := μ
  lengths := e.readings A energy m U V
  activeBound := max B U.cost
  dormantBound := V.cost

/-- Both radii are tested on the degrees of the actual matrices. -/
theorem display_fits (P : ℕ) :
    let f := e.display A energy m μ U V B
    Fits P f.active ∧ Fits P f.dormant ↔ InScale P U.degree ∧ InScale P V.degree :=
  and_congr (U.fits_iff P) (V.fits_iff P)

/-- Read the bounds off the matrices without projecting to a row. -/
theorem display_bounds (C D : ℝ) :
    let f := e.display A energy m μ U V B
    f.activeBound ≤ C ∧ f.dormantBound ≤ D ↔
      (B ≤ C ∧ ∀ i j, ‖U.mat i j‖ ≤ C ∧ ‖U.mat⁻¹ i j‖ ≤ C) ∧
      (∀ i j, ‖V.mat i j‖ ≤ D ∧ ‖V.mat⁻¹ i j‖ ≤ D) := by
  simp only [display, max_le_iff, FlagMatrix.cost_le_iff]

/-- The lengths always refer to the kernel tapes of this display. -/
theorem display_lengths (r η : ℝ) :
    let f := e.display A energy m μ U V B
    (f.lengths r η) .eta = η ∧ A.Lengths r energy (e.rawLength f m r η) (f.lengths r η) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end Presentation

namespace Extension

variable {A : HodgeData S H} {b : Location A arc} (E : Extension b)

/-- The centred flag on the extra D block, used on both factors of
the scalar list. It is full through R. -/
def copyStep (r : ℤ) (D : Coeff h d R → ℂ) : Prop :=
  ∀ j (ν : Request h (R - 1)), (R : ℤ) + ν.degree < r →
    (shift E.endpoint (row D j)).coeff (Finsupp.equivFunOnFinite.symm ν.exp) = 0

/-- The zero coefficient list passes at all indices. -/
theorem copyStep_zero (r : ℤ) : E.copyStep r 0 := by
  intro j ν _
  simp [row, polynomial]

/-- The active equations on the moving quotient, before the
duplicate and the scalar extension. -/
def movingActive (r : ℤ) (P : Request h d → ℂ) (D : Coeff h d R → ℂ) : Prop :=
  (∀ i : Fin R, r = (i.val : ℤ) + 1 → E.matchesRows i P D) ∧
    ((R : ℤ) < r → P = 0 ∧ D = 0)

/-- The dormant moving quotient, with the twisted Hodge flag on P. -/
def movingDormant (r : ℤ) (P : Request h d → ℂ) (D : Coeff h d R → ℂ) : Prop :=
  P ∈ (A.coefficient arc).F (r - R) ∧ E.copyStep r D

/-- Scalar equations on the graph after matching the relative rows.
The duplicate D is still a separate input here. -/
def scalarActive (r : ℤ) (P : Request h d → ℂ) (D : Coeff h d R → ℂ)
    (I : S.equations.α → ℂ) (c : ℂ) (x n : S.inputs.α → ℂ) (o : S.output.α → ℂ) : Prop :=
  E.copyStep r D ∧
    (∀ i : Fin R, r = (i.val : ℤ) + 1 → E.scalar i P I c x n o) ∧
    ((R : ℤ) < r → I = 0 ∧ c = 0 ∧ x = 0 ∧ n = 0 ∧ E.outputStep r o)

/-- With the extensions deleted all inputs and the output are tested
separately. The P coordinate is absent. -/
def scalarDormant (r : ℤ) (D : Coeff h d R → ℂ)
    (I : S.equations.α → ℂ) (c : ℂ) (x n : S.inputs.α → ℂ) (o : S.output.α → ℂ) : Prop :=
  E.copyStep r D ∧ ((R : ℤ) < r → I = 0 ∧ c = 0 ∧ x = 0 ∧ n = 0) ∧ E.outputStep r o

/-- Above R the moving quotient vanishes. At earlier steps no
centred degree on the duplicate has yet fallen out of the flag. -/
theorem movingActive_copyStep {r : ℤ} {P : Request h d → ℂ} {D : Coeff h d R → ℂ}
    (hm : E.movingActive r P D) : E.copyStep r D := by
  rcases le_or_gt r (R : ℤ) with hr | hr
  · intro j ν hν
    omega
  rw [(hm.2 hr).2]
  exact E.copyStep_zero r

/-- On the active graph the surviving equations are exactly the row
matches and the single scalar jet, then just the output. -/
theorem active_iff (r : ℤ) (P : Request h d → ℂ) (D : Coeff h d R → ℂ)
    (I : S.equations.α → ℂ) (c : ℂ) (x n : S.inputs.α → ℂ) (o : S.output.α → ℂ) :
    E.active r P D I c x n o ↔ E.movingActive r P D ∧ E.scalarActive r P D I c x n o := by
  constructor
  · rintro ⟨h, h'⟩
    have hm : E.movingActive r P D :=
      ⟨fun i hi => (h i hi).1, fun hr => ⟨(h' hr).1, (h' hr).2.1⟩⟩
    exact ⟨hm, E.movingActive_copyStep hm, fun i hi => (h i hi).2, fun hr => (h' hr).2.2⟩
  · rintro ⟨⟨hp, hd⟩, _, hs, ho⟩
    exact ⟨fun i hi => ⟨hp i hi, hs i hi⟩, fun hr => ⟨(hd hr).1, (hd hr).2, ho hr⟩⟩

/-- On the dormant graph the two copies carry the very same
centred step, so testing both imposes it once. -/
theorem dormant_iff (r : ℤ) (P : Request h d → ℂ) (D : Coeff h d R → ℂ)
    (I : S.equations.α → ℂ) (c : ℂ) (x n : S.inputs.α → ℂ) (o : S.output.α → ℂ) :
    E.dormant r P D I c x n o ↔ E.movingDormant r P D ∧ E.scalarDormant r D I c x n o :=
  ⟨fun ⟨hp, hd, hi⟩ => ⟨⟨hp, hd⟩, hd, hi⟩, fun ⟨⟨hp, hd⟩, _, hi⟩ => ⟨hp, hd, hi⟩⟩

end Extension

/-- The induced quotient step from a moving tape in the split
coordinates of the saturated restriction. -/
def movingImage (G : Tape ℂ (Source L h d R)) (r : ℤ)
    (P : Request h d → ℂ) (D : Coeff h d R → ℂ) : Prop :=
  ∃ z, Sum.elim z (Sum.elim P D) ∈ G r

variable {A : HodgeData S H} {b : Location A arc}

/-- Calculation in the two ordinary bases before forgetting z. On
the moving quotient the relative matches involve no scalar jet. In
the full matrices the scalar equations are read on the diagonal,
where the two coefficient lists agree, and O is still free. -/
structure BlockTests (e : Presentation a L R) (E : Extension b)
    (U V : FlagMatrix S) (G J : Tape ℂ (Source L h d R)) : Prop where
  active : ∀ r P D, movingImage G r P D ↔ E.movingActive r P D
  dormant : ∀ r P D, movingImage J r P D ↔ E.movingDormant r P D
  activeMatrix : ∀ r z P D I c x n o, U.passes r (e.vector z P D I c x n o) ↔
    Sum.elim z (Sum.elim P D) ∈ G r ∧ E.scalarActive r P D I c x n o
  dormantMatrix : ∀ r z P D I c x n o, V.passes r (e.vector z P D I c x n o) ↔
    Sum.elim z (Sum.elim P D) ∈ J r ∧ E.scalarDormant r D I c x n o

namespace BlockTests

variable {e : Presentation a L R} {E : Extension b}
    {U V : FlagMatrix S} {G J : Tape ℂ (Source L h d R)}
    (q : BlockTests e E U V G J)

include q

/-- Forgetting z leaves both equations in force at each active step. -/
theorem active_image (r : ℤ) (P : Request h d → ℂ) (D : Coeff h d R → ℂ)
    (I : S.equations.α → ℂ) (c : ℂ) (x n : S.inputs.α → ℂ) (o : S.output.α → ℂ) :
    e.image (U.tape r) P D I c x n o ↔ E.active r P D I c x n o := by
  rw [E.active_iff, ← q.active]
  change (∃ z, e.vector z P D I c x n o ∈ U.tape r) ↔ _
  simp only [U.mem_iff, q.activeMatrix, exists_and_right, movingImage]

/-- The same quotient calculation for the split dormant side. -/
theorem dormant_image (r : ℤ) (P : Request h d → ℂ) (D : Coeff h d R → ℂ)
    (I : S.equations.α → ℂ) (c : ℂ) (x n : S.inputs.α → ℂ) (o : S.output.α → ℂ) :
    e.image (V.tape r) P D I c x n o ↔ E.dormant r P D I c x n o := by
  rw [E.dormant_iff, ← q.dormant]
  change (∃ z, e.vector z P D I c x n o ∈ V.tape r) ↔ _
  simp only [V.mem_iff, q.dormantMatrix, exists_and_right, movingImage]

/-- The literal scalar copy works with z equal to zero. This is
stronger than the existence of a lift in the quotient flag. -/
theorem scalar_active (r : ℤ) (c : ℂ) (x n : S.inputs.α → ℂ) (o : S.output.α → ℂ)
    (h : E.active r 0 0 0 c x n o) : e.vector 0 0 0 0 c x n o ∈ U.tape r := by
  rw [U.mem_iff, q.activeMatrix]
  exact ⟨by simp, ((E.active_iff _ _ _ _ _ _ _ _).mp h).2⟩

/-- The zero lift also suffices for the dormant scalar copy. -/
theorem scalar_dormant (r : ℤ) (c : ℂ) (x n : S.inputs.α → ℂ) (o : S.output.α → ℂ)
    (h : E.dormant r 0 0 0 c x n o) : e.vector 0 0 0 0 c x n o ∈ V.tape r := by
  rw [V.mem_iff, q.dormantMatrix]
  exact ⟨by simp, ((E.dormant_iff _ _ _ _ _ _ _ _).mp h).2⟩

omit q in
private theorem zero_vector (e : Presentation a L R) : e.vector 0 0 0 0 0 0 0 0 = 0 := by
  funext j
  rcases j with (j | j) | j | j | j | j
  · change (e.matrix.map (Int.cast : ℤ → ℂ) *ᵥ Sum.elim 0 (Sum.elim 0 0)) j = 0
    simp
  all_goals rfl

/-- Neither the scalar equations nor the copy of D alter the active
filtration on the forgotten variables. -/
theorem active_kernel (r : ℤ) (z : L.α → ℂ) :
    z ∈ e.kernel U.tape r ↔ Sum.elim z (Sum.elim 0 0) ∈ G r := by
  change e.vector z 0 0 0 0 0 0 0 ∈ U.tape r ↔ _
  rw [U.mem_iff, q.activeMatrix]
  have h₀ : e.vector 0 0 0 0 0 0 0 0 ∈ U.tape r := by
    rw [zero_vector]
    exact (U.tape r).zero_mem
  rw [U.mem_iff, q.activeMatrix] at h₀
  exact ⟨And.left, fun hz => ⟨hz, h₀.2⟩⟩

/-- On the dormant side the kernel tape is likewise inherited from
the moving tape before the diagonal. -/
theorem dormant_kernel (r : ℤ) (z : L.α → ℂ) :
    z ∈ e.kernel V.tape r ↔ Sum.elim z (Sum.elim 0 0) ∈ J r := by
  change e.vector z 0 0 0 0 0 0 0 ∈ V.tape r ↔ _
  rw [V.mem_iff, q.dormantMatrix]
  have h₀ : e.vector 0 0 0 0 0 0 0 0 ∈ V.tape r := by
    rw [zero_vector]
    exact (V.tape r).zero_mem
  rw [V.mem_iff, q.dormantMatrix] at h₀
  exact ⟨And.left, fun hz => ⟨hz, h₀.2⟩⟩

/-- The simultaneous display with the chosen ordinary matrices and
the marker filtration of the actual presentation. No row has yet
been charged, and no condition is imposed at zero output. -/
theorem centralFlags (energy : ℝ) (m : L.α → ℝ) (μ : ListIndex S → ℝ) (B : ℝ)
    (hu : U.Exhibits e arc) (hv : V.Exhibits e arc)
    (markers : ∀ r P D I c x n o, e.image (cutoff μ r) P D I c x n o ↔
      Extension.markers A energy r P D I c x n o)
    (kernel : ∀ r z, e.vector z 0 0 0 0 0 0 0 ∈ cutoff μ r ↔ z ∈ cutoff m r) :
    CentralFlags e E (e.display A energy m μ U V B) energy m where
  active := q.active_image
  dormant := q.dormant_image
  markers := markers
  kernel := kernel
  scalarActive := q.scalar_active
  scalarDormant := q.scalar_dormant
  activeFrame := hu.simultaneous (le_max_right B U.cost)
  dormantFrame := hv.simultaneous le_rfl
  lengths := e.display_lengths A energy m μ U V B

end BlockTests

end
end SectionConjecture.LogBound.JointPlan.Centres
