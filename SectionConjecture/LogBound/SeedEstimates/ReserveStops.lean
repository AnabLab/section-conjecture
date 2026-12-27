import SectionConjecture.LogBound.SeedEstimates.ExcursionBasis
import SectionConjecture.LogBound.SeedEstimates.ReferenceMargins

/-!
# Reference vertices on the original family of punctured lines

Trmark 164–182 and trcal 238–258. Take the whole excursion order at
displacement one before replacing the very first and last stops by the
moving cusp. No hypothesis that all intermediate vertices are different
is needed, even at returns to the origin.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire.ExcursionOrder

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds ShearCalibration MarkedCharts
open Filter Topology

variable {T : Type} [TopologicalSpace T] {P : MarkedLines T}
  {I Z : Type} [Fintype I] [DecidableEq I] {B : MarkedBlock P I}
  {c : ShearRoutes B.gen Z} {n : ℕ}
  (o : ExcursionOrder (fun i => (c.line i).n) n) {S : Bottom}
  (a : T → S.A →+* ℂ) (f : T → Z → ℂ)

/-- Retain all vertices of the reference walk, including both ends. -/
def stops (t : T) : Fin (n + 1) → ℂ := o.coord (a t S.c + 1) (P.aux t) (f t)

/-- The three tests needed to choose one clearance and one upper bound
over the finite list. They concern the fixed reference chart only. -/
theorem reference_tests {y : P.Y} (s : HyperbolicMarking P (P.base y))
    (cont : ContinuousAt (fun t => a t S.c) (P.base y))
    (moves : ∀ z, Continuous (fun t => f t z))
    (start : P.z y = a (P.base y) S.c + 1)
    (holes : ∀ z : ℂ, z ∈ P.U (P.base y) ↔ ∀ h ∈ S.C.holes, z ≠ a (P.base y) h)
    (sings : c.Sings (f (P.base y)) y) :
    (∀ j, ContinuousAt (fun t => o.stops a f t j) (P.base y)) ∧
    (∀ j, ∀ h ∈ S.C.holes, o.stops a f (P.base y) j ≠ a (P.base y) h) ∧
    ∀ j : Fin n, o.stops a f (P.base y) j.castSucc ≠ o.stops a f (P.base y) j.succ := by
  obtain ⟨v, _, _, _, points, short, _⟩ := o.at_mark s rfl sings
  rw [start] at points
  change ∀ j, (s.p (v j)).val = o.stops a f (P.base y) j at points
  refine ⟨?_, fun j => (holes _).mp (points j ▸ (s.p (v j)).property), ?_⟩
  · intro j
    unfold stops coord
    cases h : o.atStep j with
    | none => exact cont.add continuousAt_const
    | some p =>
      obtain ⟨i, k⟩ := p
      simp only [read]
      cases (c.line i).stop k.succ with
      | start => exact cont.add continuousAt_const
      | aux => exact P.aux_cont.continuousAt
      | mid z => exact (moves z).continuousAt
  · intro j
    rw [← points, ← points]
    rcases short j with h | h
    · exact h.1
    · exact h.1.symm

/-- Nearby marked fibres use this one integral matrix and these same
vertices. The uniform bounds are chosen at the reference charts. -/
structure AtStops (S : Bottom) (a : S.A →+* ℂ) (f : Z → ℂ) (y : P.Y)
    (Ddet : ℕ) (D r : ℝ) : Prop where
  sings : c.Sings f y
  det : c.mat.det.natAbs ≤ Ddet
  margin : Margin S a r
  origin : P.z y = a S.c + 1
  size : ‖a S.c‖ + 1 ≤ D
  clear (j) :
    let z := o.coord (P.z y) (P.aux (P.base y)) f j
    ‖z‖ ≤ D ∧ r ≤ dist z (a S.c) ∧ ∀ h ∈ S.C.holes, r ≤ dist z (a h)
  apart (j : Fin n) :
    let z := o.coord (P.z y) (P.aux (P.base y)) f
    r ≤ dist (z j.castSucc) (z j.succ)

section Family

variable {J : Type} [Finite J]
  {T : J → Type} [∀ i, TopologicalSpace (T i)] {P : ∀ i, MarkedLines (T i)}
  {I : J → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
  {Z : J → Type} {B : ∀ i, MarkedBlock (P i) (I i)}
  {c : ∀ i, ShearRoutes (B i).gen (Z i)} {n : J → ℕ}
  (o : ∀ i, ExcursionOrder (fun j => ((c i).line j).n) (n i))
  {S : J → Bottom} (a : ∀ i, T i → (S i).A →+* ℂ) (f : ∀ i, T i → Z i → ℂ)
  (x : ∀ i, (P i).Y)

local notation "x₀" => (fun i => MarkedLines.base (P i) (x i))
local notation "v" => (fun i => stops (o i) (a i) (f i))

/-- The elementary clearance lemma restricted to this family's coordinates. -/
def Clearance : Prop :=
  (∀ i j, ContinuousAt (fun t => v i t j) (x₀ i)) →
  (∀ i j, ∀ h ∈ (S i).C.holes, v i (x₀ i) j ≠ a i (x₀ i) h) →
  (∀ i (j : Fin (n i)), v i (x₀ i) j.castSucc ≠ v i (x₀ i) j.succ) →
  ∃ (D r : ℝ), 0 ≤ D ∧ 0 < r ∧ ∀ i, ∀ᶠ t in 𝓝 (x₀ i),
    ‖a i t (S i).c‖ + 1 ≤ D ∧
    (∀ j, ‖v i t j‖ ≤ D ∧ r ≤ dist (v i t j) (a i t (S i).c) ∧
      ∀ h ∈ (S i).C.holes, r ≤ dist (v i t j) (a i t h)) ∧
    ∀ j : Fin (n i), r ≤ dist (v i t j.castSucc) (v i t j.succ)

/-- One determinant, size and clearance for the entire list before
choosing the later levels. The nearby reference mark is taken on the
specified fibre at displacement one. -/
theorem reserve_stops
    (s : ∀ i, HyperbolicMarking (P i) (x₀ i))
    (cont : ∀ i h, ContinuousAt (fun t => a i t h) (x₀ i))
    (moves : ∀ i z, Continuous (fun t => f i t z))
    (cusp : ∀ i, (S i).c ∈ (S i).C.holes)
    (start : ∀ i, (P i).z (x i) = a i (x₀ i) (S i).c + 1)
    (holes : ∀ i z, z ∈ (P i).U (x₀ i) ↔ ∀ h ∈ (S i).C.holes, z ≠ a i (x₀ i) h)
    (sings : ∀ i, (c i).Sings (f i (x₀ i)) (x i))
    (clear : Clearance o a f x) :
    ∃ (Ddet : ℕ) (D r : ℝ), 0 ≤ D ∧ 0 < r ∧
      ∀ i, ∀ᶠ t in 𝓝 (x₀ i), ∃ y, (P i).base y = t ∧
        (o i).AtStops (S i) (a i t) (f i t) y Ddet D r := by
  have test (i) := (o i).reference_tests (a i) (f i) (y := x i)
    (s i) (cont i _) (moves i) (start i) (holes i) (sings i)
  obtain ⟨D, r, hD, hr, all⟩ :=
    clear (fun i => (test i).1) (fun i => (test i).2.1) (fun i => (test i).2.2)
  have avoids (i) : ∀ h ∈ (S i).C.holes, a i (x₀ i) h ≠ a i (x₀ i) (S i).c + 1 := by
    rw [← start]
    exact fun h hh => ((holes i _).mp ((P i).mem (x i)) h hh).symm
  obtain ⟨Ddet, r₀, pos, marks⟩ :=
    reference_bounds c x (fun i y => a i ((P i).base y)) (fun i y => f i ((P i).base y))
      (fun i h => (cont i h).comp (P i).continuous_base.continuousAt) cusp avoids
      (fun i z => (moves i z).comp (P i).continuous_base) sings
  refine ⟨Ddet, D, min r₀ r, hD, lt_min pos hr, fun i => ?_⟩
  have one := near_at_one (x := x i) (c := c i) (a i) (f i) (cont i _) (start i) (marks i).2.2
  filter_upwards [all i, one] with t ⟨size, bounds, gaps⟩ ⟨margin, y, base, fixed, play⟩
  refine ⟨y, base, play, (marks i).2.1, margin.mono (min_le_left _ _), fixed, size, ?_, ?_⟩
  · intro j
    rw [fixed, base]
    have h := bounds j
    exact ⟨h.1, (min_le_right _ _).trans h.2.1,
      fun z hz => (min_le_right _ _).trans (h.2.2 z hz)⟩
  · intro j
    rw [fixed, base]
    exact (min_le_right _ _).trans (gaps j)

end Family

end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire.ExcursionOrder
