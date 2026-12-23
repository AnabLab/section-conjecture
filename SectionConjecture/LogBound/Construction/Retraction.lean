import OAI.AlgebraicGeometry.ZilberPink.Availability.DeterminantCost
import OAI.AlgebraicGeometry.ZilberPink.Availability.FilteredSplitting

/-!
# Simultaneous retractions from quotient minors

Lemma 17.1 (`lem:table`), the check of the common upper entries,
and [S], lines 11313–11344. Each level uses its own rows and
columns. In particular these tests require no simultaneous inverse
for the family of ordinary jet matrices.
-/

namespace SectionConjecture.LogBound.Construction

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink.Availability
open OAI.NumberTheory.Transcendence PeriodBounds FlagInterpolation Matrix

variable {V : Type} [Field V] [LinearOrder V] [IsStrictOrderedRing V]
  {K : Type} [Field K] [Readout V K]
  {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {p : V → Prop} {F : Tape K I} {G : Tape K J} {f : Matrix J I K}

/-- The rows annihilate the ambient step and detect the restriction
modulo the source step. The columns only need to invert that quotient.
A zero-dimensional quotient is allowed. -/
structure Minor (p : V → Prop) (F : Tape K I) (G : Tape K J) (f : Matrix J I K)
    (t : ℤ) where
  n : ℕ
  A : Matrix I (Fin n) K
  B : Matrix (Fin n) J K
  columns : MaxEntry p A
  rows : MaxEntry p B
  kills : ∀ y ∈ G t, B *ᵥ y = 0
  detects : ∀ x, B *ᵥ (f *ᵥ x) = 0 → x ∈ F t
  nonzero : (B * f * A).det ≠ 0
  inverse : Holds p (B * f * A).det⁻¹

/-- One list of quotient tests for one of the two flags. The
polynomial cost class is closed under finite sums and products. -/
structure Graded (p : V → Prop) (F : Tape K I) (G : Tape K J) (f : Matrix J I K) : Prop where
  closed : Alcove p
  small : MaxEntry p f
  maps : Maps F G f
  anti : Antitone G
  tests : ∀ t, Nonempty (Minor p F G f t)

/-- Lemma 17.1 (`lem:table`), [S] lines 11313–11344. Construct
a single filtered left inverse from the individual quotient inverses.
One route is to let qᵢ be A(B f A)⁻¹B at degree i. The maps
(1 − qᵢ f) qᵢ₊₁ land in Fᵢ and vanish on Gᵢ₊₁. After precomposing
with f their sum telescopes from −N to N. For the cost use
`MaxEntry.inv` in the pinned OAI dependency. -/
theorem Graded.split {N : ℕ} (h : Graded p F G f) (fit : Fits N F) :
    SplitMono p F G f := by
  have := h.closed
  have hinv (t : ℤ) : ∃ P : Matrix I J K, MaxEntry p P ∧ (∀ y ∈ G t, P *ᵥ y = 0) ∧
      ∀ x : I → K, x - P *ᵥ (f *ᵥ x) ∈ F t := by
    obtain ⟨m⟩ := h.tests t
    have hu : IsUnit (m.B * f * m.A).det := isUnit_iff_ne_zero.mpr m.nonzero
    refine ⟨m.A * (m.B * f * m.A)⁻¹ * m.B, (m.columns.mul (((m.rows.mul h.small).mul
      m.columns).inv m.inverse)).mul m.rows, fun y hy => ?_, fun x => m.detects _ ?_⟩
    · rw [← mulVec_mulVec, m.kills y hy, mulVec_zero]
    · have e : m.B * f * (m.A * (m.B * f * m.A)⁻¹ * m.B) = m.B := by
        rw [Matrix.mul_assoc m.A, ← Matrix.mul_assoc (m.B * f), ← Matrix.mul_assoc,
          mul_nonsing_inv _ hu, Matrix.one_mul]
      have e' := congrArg (fun M => M *ᵥ (f *ᵥ x)) e
      simp only [← mulVec_mulVec] at e' ⊢
      rw [mulVec_sub, mulVec_sub, sub_eq_zero]
      exact e'.symm
  choose P hP hkill hproj using hinv
  have hzero (t : ℤ) (x : I → K) (hx : x ∈ F t) : P t *ᵥ (f *ᵥ x) = 0 := hkill t _ (h.maps hx)
  have hstep (t : ℤ) : (1 - P t * f) * P (t + 1) * f = P (t + 1) * f - P t * f := by
    refine Matrix.toLin'.injective (LinearMap.ext fun x => ?_)
    have h0 := hzero t _ (fit.anti (Int.le_add_one le_rfl) (hproj (t + 1) x))
    rw [mulVec_sub, mulVec_sub, sub_eq_zero] at h0
    simp only [toLin'_apply, sub_mulVec, ← mulVec_mulVec, one_mulVec]
    rw [← h0]
  let r : Matrix I J K :=
    ∑ n ∈ Finset.range (2 * N + 1), (1 - P ((n : ℤ) - N) * f) * P ((n : ℤ) - N + 1)
  refine ⟨r, ⟨?_, h.maps, ?_⟩, ?_⟩
  · have htop : P ((N : ℤ) + 1) * f = 1 := by
      refine Matrix.toLin'.injective (LinearMap.ext fun x => ?_)
      have hx := hproj ((N : ℤ) + 1) x
      rw [fit.hi, Submodule.mem_bot, sub_eq_zero] at hx
      simp only [toLin'_apply, ← mulVec_mulVec, one_mulVec]
      exact hx.symm
    have hbot : P (-(N : ℤ)) * f = 0 := by
      refine Matrix.toLin'.injective (LinearMap.ext fun x => ?_)
      simp only [toLin'_apply, ← mulVec_mulVec, zero_mulVec]
      exact hzero _ x (fit.lo ▸ Submodule.mem_top)
    have e := Finset.sum_range_sub (fun n : ℕ => P ((n : ℤ) - N) * f) (2 * N + 1)
    rw [Matrix.sum_mul]
    refine (Finset.sum_congr rfl fun n _ => ?_).trans (e.trans ?_)
    · rw [hstep]
      push_cast
      rw [show (n : ℤ) + 1 - N = n - N + 1 by ring]
    · push_cast
      rw [show (2 * (N : ℤ) + 1 - N) = N + 1 by ring, zero_sub, htop, hbot, sub_zero]
  · intro s y hy
    simp only [r, sum_mulVec]
    refine Submodule.sum_mem _ fun n _ => ?_
    rw [← mulVec_mulVec, sub_mulVec, one_mulVec, ← mulVec_mulVec]
    rcases le_or_gt ((n : ℤ) - N + 1) s with hs | hs
    · rw [hkill _ y (h.anti hs hy)]
      simp
    · exact fit.anti (Int.lt_add_one_iff.mp hs) (hproj _ _)
  · intro i j
    simp only [r, Matrix.sum_apply]
    refine Finset.sum_induction _ (Holds p) (fun _ _ => Holds.add) Holds.zero fun n _ => ?_
    exact ((MaxEntry.one.sub ((hP _).mul h.small)).mul (hP _)) i j


end
end SectionConjecture.LogBound.Construction
