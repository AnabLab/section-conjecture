import SectionConjecture.LogBound.JointPlan.Centres.ListMarkers
import SectionConjecture.LogBound.JointPlan.Centres.IntegralShifts
import SectionConjecture.LogBound.JointPlan.Centres.ProjectedKernel

/-!
# Integral shifts on the original moving lattice

For Lemma 17.1, trmark 7–31 and trperiod 1240–1260, project the
kernel matrix onto the rows above the marker of the given column.
Saturation is needed on this projection. A splitting of the original
restriction before projecting does not by itself give this property.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.JointPlan.Centres.Restriction.Basis

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows
open OAI.AlgebraicGeometry.ZilberPink Nonstandard Grid ValuedLattice
open scoped Alphabet Matrix
open MarkedWires FlagInterpolation

variable {W I X O : FI} {h d R : ℕ} {a : Restriction W h d R}
  {H : Ranks.Hodge h d R} (b : a.Basis)
  {μ : W.α → ℝ} {ν : a.forgotten.α → ℝ}

/-- Kernel coordinates read on the rows required to vanish at height `r`. -/
def highRows (μ : W.α → ℝ) (r : ℝ) :
    Matrix {i // r < μ i} a.forgotten.α ℤ :=
  b.moving.submatrix Subtype.val Sum.inl

/-- At each column weight the projected kernel has torsion-free cokernel. -/
def SaturatedCuts (μ : W.α → ℝ) : Prop :=
  ∀ c : Request h d ⊕ Coeff h d R,
    Module.IsTorsionFree ℤ (({i // movingWeight c < μ i} → ℤ) ⧸
      (b.highRows μ (movingWeight c)).mulVecLin.range)

private theorem movingVector_unit (c : Request h d ⊕ Coeff h d R)
    (z : a.forgotten.α → ℂ) (i : W.α) :
    b.movingVector z (unitP c) (unitD c) i =
      (∑ j, (b.moving i (.inl j) : ℂ) * z j) + b.moving i (.inr c) := by
  have he (j : Request h d ⊕ Coeff h d R) :
      Sum.elim (unitP c) (unitD c) j = if c = j then 1 else 0 := by
    cases j <;> rfl
  rw [movingVector, Matrix.mulVec_apply_eq_sum, Fintype.sum_sum_type]
  simp [he]

private theorem movingVector_cutoff (c : Request h d ⊕ Coeff h d R)
    (z : a.forgotten.α → ℂ) :
    b.movingVector z (unitP c) (unitD c) ∈ cutoff μ (movingWeight c) ↔
      (b.highRows μ (movingWeight c)).map (Int.cast : ℤ → ℂ) *ᵥ z =
        fun i => ((-b.moving i.val (.inr c) : ℤ) : ℂ) := by
  simp only [cutoff, Set.mem_ofPred_eq, funext_iff, movingVector_unit,
    Matrix.mulVec_apply_eq_sum, highRows, Matrix.map_apply, Matrix.submatrix_apply,
    Int.cast_neg, add_eq_zero_iff_eq_neg]
  exact ⟨fun h i => h i.val i.property, fun h i hi => h ⟨i, hi⟩⟩

private theorem complex_column (cuts : b.MovingCuts μ ν)
    (c : Request h d ⊕ Coeff h d R) :
    ∃ z, b.movingVector z (unitP c) (unitD c) ∈ cutoff μ (movingWeight c) := by
  apply (cuts.image ..).mpr
  constructor
  · intro j hj
    refine ite_eq_right ?_
    rintro rfl
    exact (lt_irrefl _ hj)
  · intro j k hk
    refine ite_eq_right ?_
    rintro rfl
    exact (lt_irrefl _ hk)

/-- The high rows have an integral solution, with the original
monomial or coefficient in the visible slot. The same integer vector
works at any lift where this column has fewer rows to clear. -/
theorem exists_column_of_split (cuts : b.MovingCuts μ ν)
    (c : Request h d ⊕ Coeff h d R)
    (hs : ∃ B : Matrix a.forgotten.α {i // movingWeight c < μ i} ℤ,
      b.highRows μ (movingWeight c) * B * b.highRows μ (movingWeight c) =
        b.highRows μ (movingWeight c)) :
    ∃ z : a.forgotten.α → ℤ, b.movingVector (fun j => (z j : ℂ)) (unitP c) (unitD c) ∈
      cutoff μ (movingWeight c) := by
  classical
  let A := b.highRows μ (movingWeight c)
  let y (i : {i // movingWeight c < μ i}) := -b.moving i.val (.inr c)
  obtain ⟨x, hx⟩ := b.complex_column cuts c
  obtain ⟨z, hz⟩ := exists_mulVec_int_of_complex A y hs
    ⟨x, (b.movingVector_cutoff (μ := μ) c x).mp hx⟩
  refine ⟨z, (b.movingVector_cutoff c _).mpr ?_⟩
  change A.map (Int.castRingHom ℂ) *ᵥ ((Int.castRingHom ℂ) ∘ z) = (Int.castRingHom ℂ) ∘ y
  rw [← funext (RingHom.map_mulVec (Int.castRingHom ℂ) A z), hz]
  rfl

/-- The kernel markers specify exactly which coordinates of a lift
are forced. Every other coordinate can be changed independently. -/
theorem MovingCuts.column_iff {b : a.Basis} (cuts : b.MovingCuts μ ν)
    {r : ℝ} {x : a.forgotten.α → ℂ} {P : Request h d → ℂ} {D : Coeff h d R → ℂ}
    (hx : b.movingVector x P D ∈ cutoff μ r) (y : a.forgotten.α → ℂ) :
    b.movingVector y P D ∈ cutoff μ r ↔ ∀ k, r < ν k → y k = x k := by
  have he : b.movingVector (y - x) 0 0 = b.movingVector y P D - b.movingVector x P D := by
    unfold movingVector
    rw [← Matrix.mulVec_sub]
    congr 1
    funext j
    rcases j with j | j | j <;> simp
  have hh : b.movingVector y P D ∈ cutoff μ r ↔
      b.movingVector (y - x) 0 0 ∈ cutoff μ r := by
    rw [he]
    constructor
    · intro hy i hi
      rw [Pi.sub_apply, hx i hi, sub_zero]
      exact hy i hi
    · intro hy i hi
      simpa only [Pi.sub_apply, hx i hi, sub_zero] using hy i hi
  rw [hh, cuts.kernel]
  simp only [cutoff, Set.mem_ofPred_eq, Pi.sub_apply, sub_eq_zero]

variable {K : Region} {F : ShortTranslations.Frame h K.len}
  {e : Central (systems W h d R I X O).shape K h d}

private theorem of_diagram_eq
    {L : IntegralDiagram (systems W h d R I X O).shape a.forgotten h d R}
    (hL : L = b.diagram I X O) (p : L.Presents e F)
    (A : HodgeData (systems W h d R I X O).shape H) (energy : ℝ)
    (c : Request h d ⊕ Coeff h d R) (z : a.forgotten.α → ℤ)
    (hz : b.movingVector (fun k => (z k : ℂ)) (unitP c) (unitD c) ∈
      cutoff μ (movingWeight c)) :
    (L.presentation p).vector (fun k => (z k : ℂ)) (unitP c) (unitD c) 0 0 0 0 0 ∈
      cutoff (listMarker A energy μ) (columnMarker R energy c) := by
  subst L
  exact b.lift_of_moving A energy p μ c z hz

/-- For saturated projections, pairwise complex feasibility is necessary
and sufficient for a common integral lift. The set of lifts can be
infinite, and both marker families may vary with the lift. -/
theorem exists_column_iff_pairwise {Γ : Type}
    {μ : Γ → W.α → ℝ} {ν : Γ → a.forgotten.α → ℝ}
    (cuts : ∀ j, b.MovingCuts (μ j) (ν j)) (hs : ∀ j, b.SaturatedCuts (μ j))
    (c : Request h d ⊕ Coeff h d R) :
    (∃ z : a.forgotten.α → ℤ, ∀ j,
      b.movingVector (fun k => (z k : ℂ)) (unitP c) (unitD c) ∈ cutoff (μ j) (movingWeight c)) ↔
    ∀ i j, ∃ z, b.movingVector z (unitP c) (unitD c) ∈ cutoff (μ i) (movingWeight c) ∧
      b.movingVector z (unitP c) (unitD c) ∈ cutoff (μ j) (movingWeight c) := by
  classical
  constructor
  · rintro ⟨z, hz⟩ i j
    exact ⟨_, hz i, hz j⟩
  · intro hp
    refine exists_int_of_pairwise_cuts
      (fun i z => b.movingVector z (unitP c) (unitD c) ∈ cutoff (μ i) (movingWeight c))
      (fun i => {k | movingWeight c < ν i k}) ?_ ?_ hp
    · exact fun i x y hx => (cuts i).column_iff hx y
    · exact fun i => b.exists_column_of_split (cuts i) c
        ((saturated_range_iff_exists_matrix _).mp (hs i c))

/-- Moving cutoffs for the good representatives. At each lift one may
use an upper bound on the rows that must be cleared. The compatibility
test for two lifts only concerns the complex moving vectors. -/
def CommonCuts {Γ : Type} (good : Set Γ)
    (D : Γ → Display (systems W h d R I X O).shape) (energy : ℝ) : Prop :=
  ∃ (μ : good → W.α → ℝ) (ν : good → a.forgotten.α → ℝ),
    (∀ j, b.MovingCuts (μ j) (ν j)) ∧ (∀ j, b.SaturatedCuts (μ j)) ∧
    (∀ c i j, ∃ z, b.movingVector z (unitP c) (unitD c) ∈ cutoff (μ i) (movingWeight c) ∧
      b.movingVector z (unitP c) (unitD c) ∈ cutoff (μ j) (movingWeight c)) ∧
    ∀ j : good, ∃ (H : Ranks.Hodge h d R) (A : HodgeData (systems W h d R I X O).shape H)
      (μ' : W.α → ℝ), (D j).marker = listMarker A energy μ' ∧
      ∀ (c : Request h d ⊕ Coeff h d R) i, movingWeight c < μ' i → movingWeight c < μ j i

/-- A common moving marker, or one dominating all the required row
sets, dispenses with the pairwise tests. The Hodge data can vary. -/
theorem commonCuts_of_le {Γ : Type} {good : Set Γ}
    {D : Γ → Display (systems W h d R I X O).shape} {energy : ℝ}
    (cuts : b.MovingCuts μ ν) (hs : b.SaturatedCuts μ)
    (hd : ∀ j ∈ good, ∃ (H : Ranks.Hodge h d R) (A : HodgeData (systems W h d R I X O).shape H)
      (μ' : W.α → ℝ), (D j).marker = listMarker A energy μ' ∧
      ∀ (c : Request h d ⊕ Coeff h d R) i, movingWeight c < μ' i → movingWeight c < μ i) :
    b.CommonCuts good D energy := by
  refine ⟨fun _ => μ, fun _ => ν, fun _ => cuts, fun _ => hs, ?_, fun j => hd j j.property⟩
  intro c _ _
  obtain ⟨z, hz⟩ := b.complex_column cuts c
  exact ⟨z, hz, hz⟩

/-- A single integral shift for each column of one fixed diagram, on
the entire good population. The `D` coordinates use their original
moving weight before passing to the larger diagonal marker. -/
theorem exists_shifts {Γ : Type} {good : Set Γ}
    {D : Γ → Display (systems W h d R I X O).shape} {energy : ℝ}
    {L : IntegralDiagram (systems W h d R I X O).shape a.forgotten h d R}
    (hL : L = b.diagram I X O) (p : L.Presents e F) (h : b.CommonCuts good D energy) :
    ∀ c, ∃ z : a.forgotten.α → ℤ, ∀ j ∈ good,
      (L.presentation p).vector (fun k => (z k : ℂ)) (unitP c) (unitD c) 0 0 0 0 0 ∈
        cutoff (D j).marker (columnMarker R energy c) := by
  obtain ⟨μ, ν, cuts, hs, hp, hd⟩ := h
  intro c
  obtain ⟨z, hz⟩ := (b.exists_column_iff_pairwise cuts hs c).mpr (hp c)
  refine ⟨z, ?_⟩
  intro j hj
  obtain ⟨H, A, μ', he, hh⟩ := hd ⟨j, hj⟩
  change (D j).marker = _ at he
  rw [he]
  exact b.of_diagram_eq hL p A energy c z fun i hi => hz ⟨j, hj⟩ i (hh c i hi)

end
end SectionConjecture.LogBound.JointPlan.Centres.Restriction.Basis

namespace SectionConjecture.LogBound.JointPlan.Frame

open OAI.NumberTheory.Transcendence PeriodBounds Groups
open Filter MarkedWires Centres Centres.Restriction

variable {W I X O : FI} {h d R : ℕ} {a a' : Restriction W h d R} {l : Filter ℕ}

/-- Lemma 17.1 on both diagrams. Clear the high rows in each
projection, then bound the common and arc shifts simultaneously
by the finite choice of row sets. -/
theorem exists_presentations_of_saturated_cuts
    (f : Frame (systems W h d R I X O).shape h d) (w : ℕ → ℕ)
    (b : a.Basis) (b' : a'.Basis)
    (u : f.common.Integral w a.forgotten R) (v : f.arc.Integral w a'.forgotten R)
    (hu : u.diagram = b.diagram I X O) (hv : v.diagram = b'.diagram I X O)
    (ha : ∀ i, (v.frame i).c = 0)
    (mainMarker : a.forgotten.α → ℝ) (arcMarker : a'.forgotten.α → ℝ) (energy : ℝ)
    (hc : ∀ᶠ i in l, b.CommonCuts (f.good i) (f.mainFlags i) energy)
    (hd : ∀ᶠ i in l, b'.CommonCuts (f.good i) (f.arcFlags i) energy) :
    ∃ (m : ℕ → Request h d ⊕ Centres.Coeff h d R → a.forgotten.α → ℤ)
      (n : ℕ → Request h d ⊕ Centres.Coeff h d R → a'.forgotten.α → ℤ),
      let e := f.presentations w u v ha mainMarker arcMarker energy m n
      e.bounded l ∧ ∀ᶠ i in l, ∀ j ∈ f.good i, ∀ x,
        (e.main i).vector (fun t => (e.mainShift i x t : ℂ)) (unitP x) (unitD x) 0 0 0 0 0 ∈
          cutoff (f.mainFlags i j).marker (columnMarker R e.energy x) ∧
        (e.arc i).vector (fun t => (e.arcShift i x t : ℂ)) (unitP x) (unitD x) 0 0 0 0 0 ∈
          cutoff (f.arcFlags i j).marker (columnMarker R e.energy x) := by
  refine f.exists_presentations_with_lifts w u v ha mainMarker arcMarker energy ?_ ?_
  · filter_upwards [hc] with i hi
    exact b.exists_shifts hu (u.presents i) hi
  · filter_upwards [hd] with i hi
    exact b'.exists_shifts hv (v.presents i) hi

end SectionConjecture.LogBound.JointPlan.Frame
