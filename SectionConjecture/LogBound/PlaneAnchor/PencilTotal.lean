import SectionConjecture.LogBound.PlaneAnchor.ProjectiveSlice
import SectionConjecture.LogBound.PlaneAnchor.CompactPlane
import SectionConjecture.LogBound.PlaneAnchor.TotalChart
import SectionConjecture.LogBound.PlaneAnchor.PlaneCoordinates

/-!
# Two affine charts on a family of projective plane curves

Use the coordinates [Y,Z,X], normalizing Z on the node chart and X
on the chart at infinity. Their change of coordinates does not depend
on the variation of the polynomial.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneEquation

open AlgebraicGeometry MvPolynomial Filter Topology Set Smoothing.Exterior
open PSpace (Rep InChart normVec)
open OAI.NumberTheory.Transcendence.Analytic

variable {B : Type} {d : ℕ}

variable {U : Set B} {c : B → Terms d → ℂ}

/-- Compactness holds over the selected parameter neighbourhood. -/
theorem compact_total [TopologicalSpace B] {K : Set B} (hk : IsCompact K) (hu : K ⊆ U)
    (hc : ∀ m, ContinuousOn (fun b => c b m) K) :
    IsCompact ((fun x : total U c => x.val.1) ⁻¹' K) := by
  apply compact_plane _ _ hk c hc
  intro b hb x v hv
  exact (mem_total hv).trans (and_iff_right (hu hb))

/-- False selects the affine chart, true the chart at infinity. -/
def patchIndex (i : Bool) : Fin 3 := bif i then 2 else 1

/-- Coordinates in the order used for the analytic pencil. -/
def triple (i : Bool) (t : ℂ × ℂ) : Fin 3 → ℂ :=
  bif i then ![t.2, t.1, 1] else ![t.2, 1, t.1]

theorem triple_values (i : Bool) (t : ℂ × ℂ) :
    triple i t (patchIndex i) = 1 ∧ triple i t (patchIndex (!i)) = t.1 ∧
      triple i t 0 = t.2 := by cases i <;> exact ⟨rfl, rfl, rfl⟩

theorem triple_rep (i : Bool) (t : ℂ × ℂ) :
    Rep (CP.proj (triple i t)) (triple i t) := by
  apply CP.rep_proj
  exact fun h => one_ne_zero ((triple_values i t).1.symm.trans (congrFun h (patchIndex i)))

variable [NormedAddCommGroup B] [NormedSpace ℂ B]

private theorem ratio_change (i : Bool) (x : CP (Fin 3))
    (hi : InChart x (patchIndex i)) (hj : InChart x (patchIndex (!i))) :
    let f := normVec (patchIndex i) x
    let g := normVec (patchIndex (!i)) x
    g (patchIndex i) = (f (patchIndex (!i)))⁻¹ ∧
      g 0 = f 0 / f (patchIndex (!i)) := by
  intro f g
  have ne : f (patchIndex (!i)) ≠ 0 := ((hi.isUnit_normVec_iff _).mpr hj).ne_zero
  refine ⟨?_, (eq_div_iff ne).mpr ((mul_comm _ _).trans (hi.normVec_mul hj _))⟩
  rw [← one_div]
  exact (eq_div_iff ne).mpr ((mul_comm _ _).trans ((hi.normVec_mul hj _).trans hi.normVec_self))

/-- The chart equations may be written in any form agreeing with the homogeneous
equation. In particular the first can be the defining function of the node charts. -/
theorem cover_total (ho : IsOpen U) (F : Bool → B × ℂ × ℂ → ℂ)
    (eq : ∀ i t, F i t = eval (triple i t.2) (form (c t.1)))
    (ne : ∀ i, ∃ b ∈ U, ∃ z, F i (b, z) = 0) :
    ∃ P : PlaneCover (fun x : total U c => x.val.1) Bool, P.equation = F ∧
      ∀ i, (P.chart i).source = {x | InChart x.val.2 (patchIndex i)} ∧
        (P.chart i).target = {t | t.val.1 ∈ U} ∧
        ∀ x ∈ (P.chart i).source, (P.chart i x).val =
          (x.val.1, normVec (patchIndex i) x.val.2 (patchIndex (!i)),
            normVec (patchIndex i) x.val.2 0) := by
  choose a src tgt read using fun i => total_chart U ho (total U c) (F i)
    (patchIndex i) (patchIndex (!i)) (by cases i <;> decide) (by cases i <;> decide)
    (by cases i <;> decide) (triple i) (triple_values i)
    (fun b z => by rw [mem_total (triple_rep i z), eq]) (ne i)
  refine ⟨⟨F, a, fun i x hx => congrArg Prod.fst (read i x hx), ?_⟩, rfl,
    fun i => ⟨src i, tgt i, read i⟩⟩
  intro i j x hx hy
  by_cases h : j = i
  · subst j
    exact ⟨id, analyticAt_id, Eventually.of_forall fun _ => rfl⟩
  have hij : j = !i := by cases i <;> cases j <;> simp_all only [Bool.not_true, Bool.not_false]
  subst j
  refine ⟨fun t => (t.1, t.2.1⁻¹, t.2.2 / t.2.1), ?_, ?_⟩
  · have hn : (a i x).val.2.1 ≠ 0 := by
      rw [read i x hx]
      rw [src] at hx hy
      exact ((InChart.isUnit_normVec_iff hx _).mpr hy).ne_zero
    have h₁ : AnalyticAt ℂ (fun t : B × ℂ × ℂ => t.2.1) (a i x).val :=
      analyticAt_fst.comp analyticAt_snd
    exact analyticAt_fst.prod ((h₁.inv hn).prod
      ((analyticAt_snd.comp analyticAt_snd).div h₁ hn))
  · filter_upwards [(a i).open_source.mem_nhds hx,
      (a (!i)).open_source.mem_nhds hy] with y h₁ h₂
    rw [read i y h₁, read (!i) y h₂, Bool.not_not]
    rw [src] at h₁ h₂
    exact Prod.ext rfl (Prod.ext (ratio_change i _ h₁ h₂).1 (ratio_change i _ h₁ h₂).2)

end SectionConjecture.LogBound.PlaneAnchor.PlaneEquation
