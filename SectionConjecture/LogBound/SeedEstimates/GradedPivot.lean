import OAI.AlgebraicGeometry.ZilberPink.Availability.DeterminantCost
import OAI.AlgebraicGeometry.ZilberPink.Availability.FilteredSplitting

/-!
# Filtered splittings from one graded minor

On the sampling circle the determinant of the selected minor is nonzero. Its inverse
may have a pole at zero even though both frames extend holomorphically.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates

open OAI.AlgebraicGeometry.ZilberPink.Availability
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds
open FlagInterpolation

variable {V : Type} [Field V] [LinearOrder V] [IsStrictOrderedRing V]
  {K : Type} [Field K] [Readout V K]
  {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {p : V → Prop} [Alcove p] {F : Tape K I} {G : Tape K J}
  {d : I → ℤ} {e : J → ℤ} {A : GL I K} {B : GL J K}
  {f : Matrix J I K}

/-- The inverse of an invertible square matrix of degree shift at least zero also has degree
shift at least zero. -/
theorem shiftGE_nonsing_inv {m : Type} [Fintype m] [DecidableEq m] {c : m → ℤ}
    {M : Matrix m m K} (h : ShiftGE c c 0 M) (hM : M.det ≠ 0) : ShiftGE c c 0 M⁻¹ :=
  ShiftGE.inv (A := nonsingInvUnit M hM.isUnit) h

/-- For a map between standard filtrations, a column minor that matches the degrees, is
invertible and whose inverse determinant has cost `p` gives a filtered section of cost `p`. -/
theorem splitEpi_std_of_minor {U : Matrix J I K} (hU : ShiftGE e d 0 U) (cU : MaxEntry p U)
    (s : J → I) (hs : ∀ j, d (s j) = e j) (hn : (U.submatrix id s).det ≠ 0)
    (hc : Holds p (U.submatrix id s).det⁻¹) :
    SplitEpi p (std d) (std e) U := by
  have hH : ShiftGE d e 0 ((1 : Matrix I I K).submatrix id s) :=
    fun i j h => ShiftGE.one (d := d) (i := i) (j := s j) (by rwa [hs])
  have hM : ShiftGE e e 0 (U.submatrix id s) :=
    fun j j' h => hU (i := j) (j := s j') (by rwa [hs])
  have hUH : U * (1 : Matrix I I K).submatrix id s = U.submatrix id s := by
    ext j j'
    simp [Matrix.mul_apply, Matrix.one_apply]
  refine ⟨(1 : Matrix I I K).submatrix id s * (U.submatrix id s)⁻¹,
    ⟨?_, maps_std.mpr (hH.mul_zero (shiftGE_nonsing_inv hM hn)), maps_std.mpr hU⟩,
    ((MaxEntry.one (p := p)).submatrix id s).mul ((cU.submatrix id s).inv hc)⟩
  rw [← Matrix.mul_assoc, hUH, Matrix.mul_nonsing_inv _ hn.isUnit]

/-- For a map between standard filtrations, a row minor that matches the degrees, is
invertible and whose inverse determinant has cost `p` gives a filtered retraction of
cost `p`. -/
theorem splitMono_std_of_minor {U : Matrix J I K} (hU : ShiftGE e d 0 U) (cU : MaxEntry p U)
    (s : I → J) (hs : ∀ i, e (s i) = d i) (hn : (U.submatrix s id).det ≠ 0)
    (hc : Holds p (U.submatrix s id).det⁻¹) :
    SplitMono p (std d) (std e) U := by
  have hH : ShiftGE d e 0 ((1 : Matrix J J K).submatrix s id) :=
    fun i j h => ShiftGE.one (d := e) (i := s i) (j := j) (by rwa [hs])
  have hM : ShiftGE d d 0 (U.submatrix s id) :=
    fun i i' h => hU (i := s i) (j := i') (by rwa [hs])
  have hHU : (1 : Matrix J J K).submatrix s id * U = U.submatrix s id := by
    ext i i'
    simp [Matrix.mul_apply, Matrix.one_apply]
  refine ⟨(U.submatrix s id)⁻¹ * (1 : Matrix J J K).submatrix s id,
    ⟨?_, maps_std.mpr hU, maps_std.mpr ((shiftGE_nonsing_inv hM hn).zero_mul hH)⟩,
    ((cU.submatrix s id).inv hc).mul ((MaxEntry.one (p := p)).submatrix s id)⟩
  rw [Matrix.mul_assoc, hHU, Matrix.nonsing_inv_mul _ hn.isUnit]

/-- A filtered section from one full column minor respecting the degrees. -/
theorem splitEpi_of_graded_minor (ha : Shows F d A.val) (hb : Shows G e B.val)
    (ca : Both p A) (cb : Both p B) (hf : Maps F G f) (cf : MaxEntry p f)
    (s : J → I) (hs : ∀ j, d (s j) = e j)
    (hn : ((B⁻¹.val * f * A.val).submatrix id s).det ≠ 0)
    (hc : Holds p ((B⁻¹.val * f * A.val).submatrix id s).det⁻¹) :
    SplitEpi p F G f := by
  have hU : ShiftGE e d 0 (B⁻¹.val * f * A.val) := by
    rw [Matrix.coe_units_inv]
    exact (ha.maps_iff hb).mp hf
  rw [← ha.eq, ← hb.eq]
  refine (splitEpi_std_of_minor hU ((cb.back.mul cf).mul ca.val) s hs hn hc).act ca cb ?_
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]

/-- A filtered retraction from one full row minor respecting the degrees. -/
theorem splitMono_of_graded_minor (ha : Shows F d A.val) (hb : Shows G e B.val)
    (ca : Both p A) (cb : Both p B) (hf : Maps F G f) (cf : MaxEntry p f)
    (s : I → J) (hs : ∀ i, e (s i) = d i)
    (hn : ((B⁻¹.val * f * A.val).submatrix s id).det ≠ 0)
    (hc : Holds p ((B⁻¹.val * f * A.val).submatrix s id).det⁻¹) :
    SplitMono p F G f := by
  have hU : ShiftGE e d 0 (B⁻¹.val * f * A.val) := by
    rw [Matrix.coe_units_inv]
    exact (ha.maps_iff hb).mp hf
  rw [← ha.eq, ← hb.eq]
  refine (splitMono_std_of_minor hU ((cb.back.mul cf).mul ca.val) s hs hn hc).act ca cb ?_
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]

end SectionConjecture.LogBound.SeedEstimates
