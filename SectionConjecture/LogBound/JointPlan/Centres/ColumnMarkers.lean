import SectionConjecture.LogBound.JointPlan.Centres.Charts
import SectionConjecture.LogBound.JointPlan.Centres.Cutoffs

/-!
# The column markers of the ten rows

Lemma 17.1 (`lem:table`, trrank 268–291), the markers of the charts. The columns of the integral
charts of the ten rows (`Charts.lean`) get the markers of the paper:

* the kernel marker on the forgotten variables;
* `m₀ + j/2` on `P` in weight `j` and the larger marker `m₀ + 200 j` on the diagonal `D` in
  degree `j`, with `m₀ = 200 R + E` (trperiod 1240–1256 and 1274–1275, `columnMarker`);
* on a coordinate column the marker of its coordinate, the induced marker of a coordinate
  subspace ([S] 11313–11319, cited at trrank 358). This is `m₀` on the scalar inputs `I`, `C`,
  `X`, `N` of offset `R` and degree zero, and `200 j` on an output column of degree `j`
  (trrank 45–46, 94, 106–113), the same on both centres (trrank 408–409);
* on the input columns of `G` paired by `N = -X`, the common marker of `X` and `N`
  (trrank 296–298).

With these markers every chart matrix has exact marker cutoffs at every level. In a world with
bounded markers this gives `Lowers` and `Reflects` for the standard parts, which is what
`Input.of_star` and `Check.lower_of_star` take for the upper and lower rows.

* `CentralFlags.source_cutoff`: the shifted source columns, from `cutoff_exact`, with the
  kernel cutoff and the image cutoff of `CentralFlags` and the lifts of `PairAt`.
* `CentralFlags.present_cutoff`: the five rows `PI`, `I`, `P_c`, `P_c C` and `top`, whose
  charts select columns (`startChart`, `lastChart`, `pcChart`, `pcCChart`, `topChart`).
* `CentralFlags.ph_cutoff`: the arc row `G` (`phChart`).
* `select_cutoff`: the four scalar rows `CX`, `C`, `CXO`, `CN` (`cxChart`, `cChart`,
  `cxoChart`, `cnChart`), against the scalar part of the ambient marker.
* `CentralFlags.marker_equation`, `CentralFlags.marker_shared`, `CentralFlags.presentMarker_eq`:
  the ambient markers of the coordinates are the paper's values, so the column markers are.
* `lowers_reflects_asMat`: the passage to `Lowers` and `Reflects` at an internal index.

See `blueprint/Proof-RankTable.md` at b22956da, "A test for common marker columns" (lines
119–133) and "Marker cutoffs at equality" (lines 270–279).
-/

namespace SectionConjecture.LogBound.JointPlan.Centres

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows
open OAI.AlgebraicGeometry.ZilberPink Nonstandard Grid ValuedLattice
open scoped Alphabet Matrix
open MarkedWires Flags Ranks Register
open Availability Active

section Markers

variable {S : Shape} {h d R : ℕ} {L : FI}

/-- The column markers of the source parameters: the kernel marker `m` on the forgotten
variables, and `columnMarker R energy` on `P` and `D`. -/
def sourceMarker (m : L.α → ℝ) (energy : ℝ) : Source L h d R → ℝ :=
  Sum.elim m (columnMarker R energy)

/-- The column markers of a presented chart whose source, equation and scalar columns are
selected by `τ`, `ιI` and `ιh`: `sourceMarker` on the source columns, and on an equation or
scalar column the ambient marker `μ` of its coordinate. For the ambient markers of a lift these
are the paper's values (`CentralFlags.presentMarker_eq`). -/
def presentMarker (m : L.α → ℝ) (energy : ℝ) (μ : ListIndex S → ℝ) {Ds DI Dh : Type}
    (τ : Ds → Source L h d R) (ιI : DI → S.equations.α) (ιh : Dh → S.shared.α) :
    (Ds ⊕ DI) ⊕ Dh → ℝ :=
  Sum.elim (Sum.elim (sourceMarker m energy ∘ τ) fun t => μ (.inl (.inr (ιI t))))
    fun t => μ (.inr (ιh t))

/-- The markers of the scalar list in the paper: `m₀ = 200 R + E` on the inputs `C`, `X` and
`N`, of offset `R` and degree zero, and `200 j` on an output column of degree `j`
(trrank 45–46, 94, 106–113, trperiod 1240). -/
def scalarMarker {H : Ranks.Hodge h d R} (A : HodgeData S H) (energy : ℝ) :
    S.shared.α → ℝ :=
  Sum.elim (fun _ => 200 * (R : ℝ) + energy) (Sum.elim (fun _ => 200 * (R : ℝ) + energy)
    (Sum.elim (fun _ => 200 * (R : ℝ) + energy)
      fun o => 200 * ((A.outputColumns o).val.degree : ℝ)))

end Markers

section Cutoffs

/-- The zero vector lies in every cutoff. -/
theorem zero_mem_cutoff {ι : Type} (μ : ι → ℝ) (r : ℝ) : (0 : ι → ℂ) ∈ cutoff μ r :=
  fun _ _ => rfl

/-- A unit vector lies in the cutoff at `r` exactly when the marker of its coordinate is at
most `r`. -/
theorem single_mem_cutoff {ι : Type} [DecidableEq ι] (μ : ι → ℝ) (r : ℝ) (i : ι) :
    Pi.single i (1 : ℂ) ∈ cutoff μ r ↔ μ i ≤ r := by
  refine ⟨fun h => not_lt.mp fun hlt => ?_, fun h j hj => ?_⟩
  · simpa using h i hlt
  · refine Pi.single_eq_of_ne ?_ 1
    rintro rfl
    exact hj.not_ge h

/-- A vector on three blocks lies in a cutoff exactly when each block lies in the cutoff of the
restricted markers. -/
theorem mem_cutoff_blocks {A B C : Type} (μ : (A ⊕ B) ⊕ C → ℝ) (r : ℝ)
    (x : (A ⊕ B) ⊕ C → ℂ) :
    x ∈ cutoff μ r ↔ (fun i => x (.inl (.inl i))) ∈ cutoff (fun i => μ (.inl (.inl i))) r ∧
      (fun i => x (.inl (.inr i))) ∈ cutoff (fun i => μ (.inl (.inr i))) r ∧
      (fun i => x (.inr i)) ∈ cutoff (fun i => μ (.inr i)) r :=
  ⟨fun hx => ⟨fun _ hi => hx _ hi, fun _ hi => hx _ hi, fun _ hi => hx _ hi⟩,
    fun hx j hj => by
      rcases j with (i | i) | i
      exacts [hx.1 i hj, hx.2.1 i hj, hx.2.2 i hj]⟩

end Cutoffs

/-- Lemma 17.1 (`lem:table`), the induced markers of a coordinate subspace ([S] 11313–11319,
cited at trrank 358). A selection of coordinates has exact marker cutoffs from the markers `μ`
of the coordinates to the markers `μ ∘ σ` of the selected columns. These are the column markers
of the scalar rows `CX`, `C`, `CXO` and `CN`, and of the equation and scalar columns of the
presented rows. -/
theorem select_cutoff {T D : Type} [DecidableEq T] [Fintype D] {σ : D → T}
    (hσ : Function.Injective σ) (μ : T → ℝ) (r : ℝ) (x : D → ℂ) :
    (select σ).map (Int.cast : ℤ → ℂ) *ᵥ x ∈ cutoff μ r ↔ x ∈ cutoff (μ ∘ σ) r := by
  rw [mulVec_intCast]
  refine ⟨fun hx j hj => ?_, fun hx t ht => ?_⟩
  · rw [← mv_select hσ x j]
    exact hx (σ j) hj
  · by_cases hr : ∃ j, σ j = t
    · obtain ⟨j, rfl⟩ := hr
      rw [mv_select hσ x j]
      exact hx j ht
    · push Not at hr
      exact mv_select_off x t hr

/-- `select_cutoff` for the action `mv`. -/
private theorem mv_select_cutoff {T D : Type} [DecidableEq T] [Fintype D] {σ : D → T}
    (hσ : Function.Injective σ) (μ : T → ℝ) (r : ℝ) (x : D → ℂ) :
    mv (select σ) x ∈ cutoff μ r ↔ x ∈ cutoff (μ ∘ σ) r := by
  rw [← mulVec_intCast]
  exact select_cutoff hσ μ r x

section Shift

variable {h d R : ℕ} {L : FI}

/-- The shift `z ↦ z + σ(P, D)` on a vector split into kernel and `P`, `D` coordinates. -/
private theorem mv_shift_elim {M : Type} [AddCommGroup M]
    (σ : Request h d ⊕ Coeff h d R → L.α → ℤ) (z : L.α → M)
    (y : Request h d ⊕ Coeff h d R → M) :
    mv (shift σ) (Sum.elim z y) = Sum.elim (fun l => z l + ∑ c, σ c l • y c) y := by
  funext t
  rcases t with l | c
  · rw [shift, add_mv, one_mv, Pi.add_apply, mv_apply, Fintype.sum_sum_type]
    simp [shiftPart]
  · exact mv_shift_inr σ _ c

/-- The shift fixes the vectors with zero `P` and `D` coordinates. -/
private theorem mv_shift_elim_zero {M : Type} [AddCommGroup M]
    (σ : Request h d ⊕ Coeff h d R → L.α → ℤ) (z : L.α → M) :
    mv (shift σ) (Sum.elim z 0) = Sum.elim z 0 := by
  rw [mv_shift_elim]
  simp

/-- The shift of the unit column `c` is the lift of `c` given by `σ`. -/
private theorem mv_shift_single (σ : Request h d ⊕ Coeff h d R → L.α → ℤ)
    (c : Request h d ⊕ Coeff h d R) :
    mv (shift σ) (Pi.single (.inr c) (1 : ℂ) : Source L h d R → ℂ) =
      Sum.elim (fun l => (σ c l : ℂ)) (Sum.elim (unitP c) (unitD c)) := by
  have hs : (Pi.single (.inr c) (1 : ℂ) : Source L h d R → ℂ) =
      Sum.elim (0 : L.α → ℂ) (Pi.single c 1) := by
    funext t
    rcases t with l | b
    · simp
    · simp [Pi.single_apply]
  rw [hs, mv_shift_elim]
  congr 1
  · funext l
    simp [Pi.single_apply]
  · funext b
    rcases b with μ | z <;> simp [Pi.single_apply, unitP, unitD, eq_comm]

end Shift

namespace CentralFlags

variable {S : Shape} {K : Region} {h d R : ℕ} {L : FI} {a : Central S K h d}
  {H : Ranks.Hodge h d R} {A : HodgeData S H} {arc : Bool}
  {e : Presentation a L R} {b : Location A arc} {E : Extension b} {f : Display S}
  {energy : ℝ} {m : L.α → ℝ}

/-- With zero source parameters, the image cutoff is the cutoff of the coordinates outside the
source block. -/
private theorem image_zero_iff (e : Presentation a L R) (μ : ListIndex S → ℝ) (r : ℝ)
    (I : S.equations.α → ℂ) (C : ℂ) (X N : S.inputs.α → ℂ) (O : S.output.α → ℂ) :
    e.image (cutoff μ r) 0 0 I C X N O ↔
      I ∈ cutoff (fun t => μ (.inl (.inr t))) r ∧ (r < μ (.inr (.inl ())) → C = 0) ∧
      X ∈ cutoff (fun k => μ (.inr (.inr (.inl k)))) r ∧
      N ∈ cutoff (fun k => μ (.inr (.inr (.inr (.inl k))))) r ∧
      O ∈ cutoff (fun o => μ (.inr (.inr (.inr (.inr o))))) r := by
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨fun t ht => hz _ ht, fun hC => hz _ hC, fun k hk => hz _ hk, fun k hk => hz _ hk,
      fun o ho => hz _ ho⟩
  · rintro ⟨hI, hC, hX, hN, hO⟩
    refine ⟨0, ?_⟩
    rintro ((s | t) | (u | k | k | o)) hj
    · show (e.matrix.map (Int.cast : ℤ → ℂ) *ᵥ Sum.elim 0 (Sum.elim 0 0)) s = 0
      simp
    · exact hI t hj
    · exact hC hj
    · exact hX k hj
    · exact hN k hj
    · exact hO o hj

/-- A central vector with zero coordinates outside the source block lies in a cutoff exactly
when its source block does. -/
private theorem vector_mem_cutoff (e : Presentation a L R) (μ : ListIndex S → ℝ) (r : ℝ)
    (z : L.α → ℂ) (P : Request h d → ℂ) (D : Coeff h d R → ℂ) :
    e.vector z P D 0 0 0 0 0 ∈ cutoff μ r ↔
      mv e.matrix (Sum.elim z (Sum.elim P D)) ∈ cutoff (fun t => μ (.inl (.inl t))) r := by
  rw [vector_eq]
  refine ⟨fun h t ht => h (.inl (.inl t)) ht, fun h j hj => ?_⟩
  rcases j with (t | t) | (u | k | k | o)
  · exact h t hj
  all_goals rfl

/-- Lemma 17.1 (`lem:table`), the ambient marker of an equation coordinate is
`m₀ = 200 R + E`, the marker of a scalar input of offset `R` and degree zero (trperiod 1240,
trrank 45–46, 110–113). Compare the image cutoff of `markers` on the unit vector of the
coordinate with `Extension.markers`, at the level `m₀` and at the level of the ambient marker. -/
theorem marker_equation (g : CentralFlags e E f energy m) (t : S.equations.α) :
    f.marker (.inl (.inr t)) = 200 * (R : ℝ) + energy := by
  refine eq_of_forall_ge_iff fun r => ?_
  have h := (image_zero_iff e f.marker r (Pi.single t 1) 0 0 0 0).symm.trans
    (g.markers r 0 0 (Pi.single t 1) 0 0 0 0)
  simpa [single_mem_cutoff, zero_mem_cutoff, Extension.markers] using h

/-- Lemma 17.1 (`lem:table`), the ambient markers of the scalar coordinates are the paper's
values `scalarMarker` (trrank 45–46, 94, 106–113), by the same comparison as
`marker_equation`. -/
theorem marker_shared (g : CentralFlags e E f energy m) (t : S.shared.α) :
    f.marker (.inr t) = scalarMarker A energy t := by
  rcases t with u | k | k | o
  · refine eq_of_forall_ge_iff fun r => ?_
    have h := (image_zero_iff e f.marker r 0 1 0 0 0).symm.trans (g.markers r 0 0 0 1 0 0 0)
    simpa [zero_mem_cutoff, Extension.markers, scalarMarker] using h
  · refine eq_of_forall_ge_iff fun r => ?_
    have h := (image_zero_iff e f.marker r 0 0 (Pi.single k 1) 0 0).symm.trans
      (g.markers r 0 0 0 0 (Pi.single k 1) 0 0)
    simpa [single_mem_cutoff, zero_mem_cutoff, Extension.markers, scalarMarker] using h
  · refine eq_of_forall_ge_iff fun r => ?_
    have h := (image_zero_iff e f.marker r 0 0 0 (Pi.single k 1) 0).symm.trans
      (g.markers r 0 0 0 0 0 (Pi.single k 1) 0)
    simpa [single_mem_cutoff, zero_mem_cutoff, Extension.markers, scalarMarker] using h
  · refine eq_of_forall_ge_iff fun r => ?_
    have h := (image_zero_iff e f.marker r 0 0 0 0 (Pi.single o 1)).symm.trans
      (g.markers r 0 0 0 0 0 0 (Pi.single o 1))
    have hO : Extension.markers A energy r 0 0 0 0 0 0 (Pi.single o 1) ↔
        Pi.single o 1 ∈ cutoff (fun j => 200 * ((A.outputColumns j).val.degree : ℝ)) r :=
      ⟨fun ⟨_, _, _, h4⟩ => h4, fun h4 => ⟨fun _ _ => rfl, fun _ _ _ => rfl,
        fun _ => ⟨rfl, rfl, rfl, rfl⟩, h4⟩⟩
    rw [hO] at h
    simpa [single_mem_cutoff, zero_mem_cutoff, scalarMarker] using h

/-- Lemma 17.1 (`lem:table`), the column markers of a presented chart are the paper's values:
the kernel marker, `columnMarker` on `P` and `D` (trperiod 1240–1256, 1274–1275), `m₀` on the
equation columns and `scalarMarker` on the scalar columns (trrank 45–46, 94, 106–113). -/
theorem presentMarker_eq (g : CentralFlags e E f energy m) {Ds DI Dh : Type}
    (τ : Ds → Source L h d R) (ιI : DI → S.equations.α) (ιh : Dh → S.shared.α) :
    presentMarker m energy f.marker τ ιI ιh =
      Sum.elim (Sum.elim (sourceMarker m energy ∘ τ) fun _ => 200 * (R : ℝ) + energy)
        (scalarMarker A energy ∘ ιh) := by
  funext t
  rcases t with (t | t) | t
  · rfl
  · exact g.marker_equation (ιI t)
  · exact g.marker_shared (ιh t)

/-- Lemma 17.1 (`lem:table`), marker part, on the source columns (blueprint
`Proof-RankTable.md` at b22956da, lines 131–133). After the shift `σ` of the `P` and `D`
columns by kernel coordinates, the source columns have exact marker cutoffs from the ambient
markers of the source coordinates to `sourceMarker`. This is `cutoff_exact` with the kernel
cutoff `kernel`, the lifts `lift` (`PairAt.commonLift`, `PairAt.arcLift`) and the image cutoff
`markers` with `Extension.markers` (trperiod 1240–1256, 1274–1275). -/
theorem source_cutoff (g : CentralFlags e E f energy m)
    {σ : Request h d ⊕ Coeff h d R → L.α → ℤ}
    (lift : ∀ c, e.vector (fun l => (σ c l : ℂ)) (unitP c) (unitD c) 0 0 0 0 0 ∈
      cutoff f.marker (columnMarker R energy c))
    (r : ℝ) (y : Source L h d R → ℂ) :
    (e.matrix * shift σ).map (Int.cast : ℤ → ℂ) *ᵥ y ∈
        cutoff (fun t => f.marker (.inl (.inl t))) r ↔
      y ∈ cutoff (sourceMarker m energy) r := by
  refine cutoff_exact (e.matrix * shift σ) (fun t => f.marker (.inl (.inl t)))
    (sourceMarker m energy) (fun r z => ?_) (fun c => ?_) (fun r z y hzy => ?_) r y
  · rw [mulVec_intCast, mul_mv, mv_shift_elim_zero]
    have hz := (vector_mem_cutoff e f.marker r z 0 0).symm.trans (g.kernel r z)
    rw [Sum.elim_zero_zero] at hz
    exact hz
  · rw [mulVec_intCast, mul_mv, mv_shift_single]
    exact (vector_mem_cutoff e f.marker _ _ _ _).mp (lift c)
  · obtain ⟨P, D, rfl⟩ : ∃ P D, y = Sum.elim P D := ⟨_, _, (Sum.elim_comp_inl_inr y).symm⟩
    rw [mulVec_intCast, mul_mv, mv_shift_elim] at hzy
    obtain ⟨hP, hD, -, -⟩ :=
      (g.markers r P D 0 0 0 0 0).mp ⟨_, (vector_mem_cutoff e f.marker r _ P D).mpr hzy⟩
    rintro (μ | ⟨μ, ν⟩) hc
    · exact hP μ hc
    · exact hD μ ν hc

/-- The source block of a presented chart: `source_cutoff` after the selection `τ`. -/
private theorem source_select (g : CentralFlags e E f energy m)
    {σ : Request h d ⊕ Coeff h d R → L.α → ℤ}
    (lift : ∀ c, e.vector (fun l => (σ c l : ℂ)) (unitP c) (unitD c) 0 0 0 0 0 ∈
      cutoff f.marker (columnMarker R energy c))
    {Ds : Type} [Fintype Ds] {τ : Ds → Source L h d R} (hτ : Function.Injective τ) (r : ℝ)
    (x : Ds → ℂ) :
    mv e.matrix (mv (shift σ * select τ) x) ∈ cutoff (fun t => f.marker (.inl (.inl t))) r ↔
      x ∈ cutoff (sourceMarker m energy ∘ τ) r := by
  rw [mul_mv, ← mul_mv, ← mulVec_intCast, source_cutoff g lift]
  exact mv_select_cutoff hτ _ r x

/-- Lemma 17.1 (`lem:table`), marker part, for the presented rows with selected columns:
`PI`, `I`, `P_c`, `P_c C` and `top` (`startChart`, `lastChart`, `pcChart`, `pcCChart`,
`topChart`). The matrix of the chart has exact marker cutoffs from the ambient markers to
`presentMarker`. The blocks of `presentMatrix` are disjoint: on the source block use
`source_cutoff`, on the coordinate blocks the induced markers ([S] 11313–11319, cited at
trrank 358). -/
theorem present_cutoff (g : CentralFlags e E f energy m)
    {σ : Request h d ⊕ Coeff h d R → L.α → ℤ}
    (lift : ∀ c, e.vector (fun l => (σ c l : ℂ)) (unitP c) (unitD c) 0 0 0 0 0 ∈
      cutoff f.marker (columnMarker R energy c))
    {Ds DI Dh : Type} [Fintype Ds] [Fintype DI] [Fintype Dh]
    {τ : Ds → Source L h d R} (hτ : Function.Injective τ)
    {ιI : DI → S.equations.α} (hI : Function.Injective ιI)
    {ιh : Dh → S.shared.α} (hh : Function.Injective ιh) (r : ℝ) (x : (Ds ⊕ DI) ⊕ Dh → ℂ) :
    (presentMatrix e (shift σ * select τ) (select ιI) (select ιh)).map (Int.cast : ℤ → ℂ) *ᵥ x ∈
        cutoff f.marker r ↔
      x ∈ cutoff (presentMarker m energy f.marker τ ιI ιh) r := by
  rw [mulVec_intCast, mv_presentMatrix]
  refine (mem_cutoff_blocks _ r _).trans
    ((and_congr ?_ (and_congr ?_ ?_)).trans (mem_cutoff_blocks _ r x).symm)
  · exact source_select g lift hτ r _
  · exact mv_select_cutoff hI _ r _
  · exact mv_select_cutoff hh _ r _

/-- Lemma 17.1 (`lem:table`), marker part, for the arc row `G` (`phChart`). The pair of input
columns identified by `N = -X` gets the marker of `X`, which is also the marker of `N`
(trrank 296–298, `marker_shared`). -/
theorem ph_cutoff (g : CentralFlags e E f energy m)
    {σ : Request h d ⊕ Coeff h d R → L.α → ℤ}
    (lift : ∀ c, e.vector (fun l => (σ c l : ℂ)) (unitP c) (unitD c) 0 0 0 0 0 ∈
      cutoff f.marker (columnMarker R energy c))
    (r : ℝ) (x : ((L.α ⊕ NonOrigin h d ⊕ Coeff h d R) ⊕ S.equations.α) ⊕ S.inputs.α → ℂ) :
    (presentMatrix e (shift σ * select phLabels) (select id) oppositeMatrix).map
        (Int.cast : ℤ → ℂ) *ᵥ x ∈ cutoff f.marker r ↔
      x ∈ cutoff (presentMarker m energy f.marker phLabels id
        (fun k => Sum.inr (Sum.inl k) : S.inputs.α → S.shared.α)) r := by
  rw [mulVec_intCast, mv_presentMatrix, mv_opposite_elim]
  refine (mem_cutoff_blocks _ r _).trans
    ((and_congr ?_ (and_congr ?_ ?_)).trans (mem_cutoff_blocks _ r x).symm)
  · exact source_select g lift phLabels_injective r _
  · exact mv_select_cutoff Function.injective_id _ r _
  · have hN (k : S.inputs.α) :
        f.marker (.inr (.inr (.inr (.inl k)))) = f.marker (.inr (.inr (.inl k))) :=
      (g.marker_shared (.inr (.inr (.inl k)))).trans (g.marker_shared (.inr (.inl k))).symm
    refine ⟨fun hx k hk => hx (.inr (.inl k)) hk, fun hx t ht => ?_⟩
    rcases t with u | k | k | o
    · rfl
    · exact hx k ht
    · exact neg_eq_zero.mpr (hx k (ht.trans_eq (hN k)))
    · rfl

end CentralFlags

/-- Exact marker cutoffs of an integral matrix on complex vectors give them on real vectors. -/
private theorem real_exact {I J : Type} [Fintype J] {A : Matrix I J ℤ} {μ : I → ℝ}
    {w : J → ℝ} (h : ∀ (r : ℝ) x, A.map (Int.cast : ℤ → ℂ) *ᵥ x ∈ cutoff μ r ↔ x ∈ cutoff w r)
    (r : ℝ) (x : J → ℝ) :
    (∀ a, r < μ a → (A.map (algebraMap ℤ ℝ) *ᵥ x) a = 0) ↔ ∀ b, r < w b → x b = 0 := by
  have hx : A.map (Int.cast : ℤ → ℂ) *ᵥ (fun b => (x b : ℂ)) =
      fun a => ((A.map (algebraMap ℤ ℝ) *ᵥ x) a : ℂ) := by
    funext a
    simp [Matrix.mulVec, dotProduct]
  have := h r fun b => (x b : ℂ)
  rw [hx] at this
  simpa [cutoff] using this

/-- Exact marker cutoffs bound the column markers by a bound on the row markers: the marker of
a column is the largest row marker in its support. -/
private theorem abs_le_of_exact {I J : Type} [Fintype J] {A : Matrix I J ℤ} {μ : I → ℝ}
    {w : J → ℝ} (h : ∀ (r : ℝ) x, A.map (Int.cast : ℤ → ℂ) *ᵥ x ∈ cutoff μ r ↔ x ∈ cutoff w r)
    {B : ℝ} (hμ : ∀ a, |μ a| ≤ B) (b : J) : |w b| ≤ B := by
  classical
  have hb (r : ℝ) : A.map (Int.cast : ℤ → ℂ) *ᵥ Pi.single b 1 ∈ cutoff μ r ↔ w b ≤ r :=
    (h r _).trans (single_mem_cutoff w r b)
  refine abs_le.mpr ⟨not_lt.mp fun hlt => ?_, not_lt.mp fun hlt => ?_⟩
  · have h0 := (hb (w b)).mpr le_rfl
    have h1 : A.map (Int.cast : ℤ → ℂ) *ᵥ Pi.single b 1 ∈ cutoff μ (w b - 1) := fun a _ =>
      h0 a (hlt.trans_le (abs_le.mp (hμ a)).1)
    linarith [(hb (w b - 1)).mp h1]
  · have h1 : A.map (Int.cast : ℤ → ℂ) *ᵥ Pi.single b 1 ∈ cutoff μ B := fun a ha =>
      absurd ha (not_lt.mpr (abs_le.mp (hμ a)).2)
    linarith [(hb B).mp h1]

/-- At an internal index, the cutoff condition at every standard index is the internal cutoff
condition. -/
private theorem cutoff_asVec_iff : ∀ᵂ M, ∀ (I : Type) [FrameIx I] (μ v : iVec ℝ I) (ρ : ★ ℝ),
    (∀ a, ρ < asVec ℝ I μ a → asVec ℝ I v a = 0) ↔ ☆(∀ a, ρ < μ a → v a = 0) := by
  eventually M =>
  intro I _ μ v ρ
  constructor
  · intro h
    have h' : ∀ a : (ixOf I).E, ρ < ☆(μ a) → ☆(v a) = 0 := by
      intro a
      obtain ⟨b, rfl⟩ := (toIx I).surjective a
      exact h b
    transfer [h']
    exact h'
  · intro h a
    rw [asVec_apply, asVec_apply]
    transfer [h]
    exact h _

/-- Lemma 17.1 (`lem:table`), marker part, at an internal index (blueprint `Proof-RankTable.md`
at b22956da, lines 270–279). An internal integral matrix with exact marker cutoffs at every
level, from row markers `μ` bounded by a standard `B` (the fixed ranges of trmark 17–18 and
trperiod 1233–1260, `FromCentres.markers`) to column markers `w`, lowers and reflects the
standard parts of the markers. The column markers need no separate bound: by exactness each is
the largest row marker in the support of its column. Then apply `lowers_reflects_of_cutoff` to
the external matrix; real vectors enter through the complex ones. -/
theorem lowers_reflects_asMat (B : ℝ) : ∀ᵂ M, ∀ (I J : Type) [FrameIx I] [FrameIx J]
    [Fintype I] [Fintype J] (A : iMat ℤ I J) (μ : iVec ℝ I) (w : iVec ℝ J),
    ☆(∀ a, |μ a| ≤ B) →
    ☆(∀ (r : ℝ) x, A.map (Int.cast : ℤ → ℂ) *ᵥ x ∈ cutoff μ r ↔ x ∈ cutoff w r) →
    Lowers (fun b => st (asVec ℝ J w b)) (fun a => st (asVec ℝ I μ a))
        ((asMat ℤ I J A).map zReal) ∧
      Reflects (fun b => st (asVec ℝ J w b)) (fun a => st (asVec ℝ I μ a))
        ((asMat ℤ I J A).map zReal) := by
  eventually M =>
  intro I J _ _ _ _ A μ w hμ hA
  have hw : ☆(∀ b, |w b| ≤ B) := by
    transfer [hμ, hA]
    exact abs_le_of_exact hA hμ
  have hR : ☆(∀ (r : ℝ) x, (∀ a, r < μ a → (A.map (algebraMap ℤ ℝ) *ᵥ x) a = 0) ↔
      ∀ b, r < w b → x b = 0) := by
    transfer [hA]
    exact real_exact hA
  rw [‡(asMat_algebraMap ℤ ℝ) I J A]
  refine lowers_reflects_of_cutoff (fun b => ?_) (fun a => ?_) fun r x => ?_
  · refine (‡(limited_fixed B)).of_abs_le ?_
    rw [asVec_apply]
    transfer [hw]
    exact hw _
  · refine (‡(limited_fixed B)).of_abs_le ?_
    rw [asVec_apply]
    transfer [hμ]
    exact hμ _
  · obtain ⟨y, rfl⟩ := ‡(asVec_surjective ℝ) J x
    rw [‡(asMat_mulVec ℝ) I J _ y]
    generalize realEmbed r = ρ
    refine (‡cutoff_asVec_iff I μ _ ρ).trans (Iff.trans ?_ (‡cutoff_asVec_iff J w y ρ).symm)
    transfer [hR]
    exact hR ρ y

end
end SectionConjecture.LogBound.JointPlan.Centres
