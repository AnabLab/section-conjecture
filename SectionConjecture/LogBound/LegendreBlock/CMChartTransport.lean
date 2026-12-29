import SectionConjecture.LogBound.LegendreBlock.CMFibreChart
import SectionConjecture.LogBound.LegendreBlock.Section
import SectionConjecture.LogBound.TorusCharts.AuxiliaryGeneration
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.GroupTheory.Index

/-!
# Transport from a logarithmic sample back to the working point

Trmark 163–220. Prepend the exponential of the straight segment in
the logarithm plane to each working path. The formula downstairs is
independent of the block and of the marking. On the chosen sheet the
lift has the original tip. Starting the same projected path on a deck
translate acts on every tip by the same integral matrix.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section

namespace SectionConjecture.LogBound.LegendreBlock.FibreChart

open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds SurfaceMetric
open TorusCharts.Centre Matrix
open scoped UpperHalfPlane

variable {T : Type} [TopologicalSpace T] {P : MarkedLines T}
    {t : T} {ρ : ℝ} {w : ℂ} {y : P.Y}
    {s : HyperbolicMarking P t} {u v : ℍ} {r : unitInterval → ℂ}

/-- Coordinates of an actual path on the chosen sheet. -/
def projectPath (s : HyperbolicMarking P t) {u v : ℍ} (a : Path u v) :
    unitInterval → ℂ := fun j => (s.p (a j)).val

theorem project_end (s : HyperbolicMarking P t) (a : Path u v) :
    liftEnd P (s.loft.mark u) (projectPath s a) = s.loft.mark v := by
  have h : projectPath s a = fun j => P.z (a.map s.loft.continuous j) :=
    funext fun j => (s.loft.coord (a j)).symm
  rw [h]
  exact liftEnd_eq P (a.map s.loft.continuous)
    (fun j => (s.loft.base (a j)).trans (s.loft.base u).symm)

/-- The endpoint in the marking space is witnessed on this fixed
uniformizing plane, so we can translate the entire lifted path. -/
def Reaches (s : HyperbolicMarking P t) (u : ℍ) (r : unitInterval → ℂ) (y : P.Y) : Prop :=
  ∃ v : ℍ, ∃ a : Path u v, projectPath s a = r ∧ s.loft.mark v = y

theorem reaches_of_liftable (h : Liftable P (s.loft.mark u) r) :
    Reaches s u r (liftEnd P (s.loft.mark u) r) := by
  have mem (j) : r j ∈ P.U t := by
    have hj := h.2.2 j
    rw [s.loft.base] at hj
    exact hj
  let f : C(unitInterval, P.U t) := ⟨fun j => ⟨r j, mem j⟩, h.1.subtype_mk _⟩
  have cover : IsCoveringMap s.p := s.fleet.cover
  obtain ⟨q, hq, h₀⟩ := cover.exists_path_lifts f u
    (Subtype.ext (h.2.1.trans (s.loft.coord u)))
  let a : Path u (q 1) := ⟨q, h₀, rfl⟩
  have ha : projectPath s a = r := funext fun j => congrArg Subtype.val (congrFun hq j)
  exact ⟨q 1, a, ha, by rw [← ha, project_end]⟩

namespace Reaches

theorem endpoint (h : Reaches s u r y) : liftEnd P (s.loft.mark u) r = y := by
  obtain ⟨v, a, rfl, rfl⟩ := h
  exact project_end s a

theorem finish (h : Reaches s u r y) : r 1 = P.z y := by
  obtain ⟨v, a, rfl, rfl⟩ := h
  change (s.p (a 1)).val = _
  rw [a.target, s.loft.coord]

theorem endpoint_base (h : Reaches s u r y) : P.base y = t := by
  obtain ⟨v, _, _, rfl⟩ := h
  exact s.loft.base v

theorem liftable (h : Reaches s u r y) : Liftable P (s.loft.mark u) r := by
  obtain ⟨v, a, rfl, rfl⟩ := h
  have hp : Continuous s.p := s.fleet.cover.continuous
  refine ⟨continuous_subtype_val.comp (hp.comp a.continuous), ?_, ?_⟩
  · change (s.p (a 0)).val = _
    rw [a.source, s.loft.coord]
  · intro j
    rw [s.loft.base]
    exact (s.p (a j)).property

theorem translated (h : Reaches s u r y) (g : SurfaceMetric.deck s.p) :
    ∃ v : ℍ, s.loft.mark v = y ∧
      liftEnd P (s.loft.mark (g.val u)) r = s.loft.mark (g.val v) := by
  obtain ⟨v, a, rfl, rfl⟩ := h
  refine ⟨v, rfl, ?_⟩
  have eq : projectPath s (a.map g.val.continuous) = projectPath s a :=
    funext fun j => congrArg Subtype.val (deck_act g (a j))
  rw [← eq, project_end]

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Both generators and dual generators use the monodromy computed
at the original working point of the sheet. -/
theorem note (h : Reaches s u r y) (hy : y ∈ P.landing)
    (g : SurfaceMetric.deck s.p) (b : MarkedBlock P I) (hot : Bool) (j : (b.bell hot).Name) :
    (b.bell hot).note j (liftEnd P (s.loft.mark (g.val u)) r) =
      (Lines.orient hot (s.mon b g)).val *ᵥ (b.bell hot).note j y := by
  obtain ⟨v, rfl, hv⟩ := h.translated g
  rw [hv, s.mon_eq b g v]
  cases hot
  · exact b.gen_move j _ _ (s.co_deck g v) hy
  · exact b.dual_move j _ _ (s.co_deck g v) hy

end Reaches

/-- Use this very same path for every translate of the starting
point. Only the initial lift changes in the transport formula. -/
def prepend (w z : ℂ) (r : unitInterval → ℂ) (j : unitInterval) : ℂ :=
  if h : (j : ℝ) ≤ 1 / 2 then
    Complex.exp (Path.segment z (Complex.log w)
      ⟨2 * j, (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨j.2.1, h⟩⟩)
  else r ⟨2 * j - 1, unitInterval.two_mul_sub_one_mem_iff.2 ⟨(not_le.1 h).le, j.2.2⟩⟩

variable (D : FibreChart P t ρ w y)

theorem log_segment (hw : ‖w‖ < ρ) (hw₀ : w ≠ 0) {z : ℂ} (hz : ‖Complex.exp z‖ < ρ) :
    ∃ a : Path (D.lift z) D.sheet.start, ∀ j,
      projectPath D.sheet a j = Complex.exp (Path.segment z (Complex.log w) j) := by
  let l := Path.segment z (Complex.log w)
  have hρ := (norm_nonneg w).trans_lt hw
  have inside (j) : ‖Complex.exp (l j)‖ < ρ := by
    rw [Complex.norm_exp, ← Real.lt_log_iff_exp_lt hρ]
    have first : z.re < Real.log ρ := by
      rwa [Real.lt_log_iff_exp_lt hρ, ← Complex.norm_exp]
    have last : (Complex.log w).re < Real.log ρ := by
      rwa [Real.lt_log_iff_exp_lt hρ, ← Complex.norm_exp, Complex.exp_log hw₀]
    have mem : l j ∈ segment ℝ z (Complex.log w) := by
      rw [← Path.range_segment]
      exact Set.mem_range_self j
    exact (convex_halfSpace_re_lt (Real.log ρ)).segment_subset first last mem
  let a : Path (D.lift z) D.sheet.start :=
    ⟨⟨D.lift ∘ l, D.cont.comp_continuous l.continuous inside⟩,
      by change D.lift (l 0) = _; rw [l.source],
      by change D.lift (l 1) = _; rw [l.target, D.initial]⟩
  exact ⟨a, fun j => D.point _ (inside j)⟩

theorem working (h : Liftable P y r) :
    Reaches D.sheet D.sheet.start r (liftEnd P y r) := by
  have h' : Liftable P D.sheet.atMark r := by rw [D.atStart]; exact h
  have e := reaches_of_liftable (s := D.sheet) (u := D.sheet.start) h'
  rw [show D.sheet.loft.mark D.sheet.start = y from D.atStart] at e
  exact e

/-- Lift a working path once and prepend the common logarithmic
segment. The result ends at exactly the working lift's endpoint. -/
theorem reaches (hw : ‖w‖ < ρ) (hw₀ : w ≠ 0)
    {z : ℂ} (hz : ‖Complex.exp z‖ < ρ) (h : Liftable P y r) :
    Reaches D.sheet (D.lift z) (prepend w z r) (liftEnd P y r) := by
  obtain ⟨u, b, hb, tip⟩ := D.working h
  obtain ⟨a, ha⟩ := D.log_segment hw hw₀ hz
  refine ⟨u, a.trans b, ?_, tip⟩
  funext j
  change (D.sheet.p ((a.trans b) j)).val = _
  rw [Path.trans_apply, prepend]
  split_ifs
  · exact ha _
  · exact congrFun hb _

/-- A single deck element works simultaneously for every working
path, every logarithm, and every choice of coefficients. -/
theorem transport (hw : ‖w‖ < ρ) (hw₀ : w ≠ 0) {p : ℂ} (hp : Complex.exp p = 1) :
    ∃ g : SurfaceMetric.deck D.sheet.p, ∀ (n : ℕ) (z : ℂ), ‖Complex.exp z‖ < ρ →
      D.lift (z + n * p) = (g ^ n).val (D.lift z) ∧
      ∀ r, Liftable P y r → r 1 = P.aux t →
        liftEnd P (D.mark z) (prepend w z r) = liftEnd P y r ∧
        ∀ {I : Type} [Fintype I] [DecidableEq I] (b : MarkedBlock P I)
          (hot : Bool) (j : (b.bell hot).Name),
          (b.bell hot).note j (liftEnd P (D.mark (z + n * p)) (prepend w z r)) =
            (Lines.orient hot ((D.sheet.mon b g) ^ n)).val *ᵥ
              (b.bell hot).note j (liftEnd P y r) := by
  have h₀ : ‖Complex.exp (Complex.log w)‖ < ρ := by rwa [Complex.exp_log hw₀]
  obtain ⟨g, hg⟩ := D.turns h₀ hp
  refine ⟨g, fun n z hz => ⟨(hg n z hz).1, ?_⟩⟩
  intro r hr haux
  have hit := D.reaches hw hw₀ hz hr
  refine ⟨hit.endpoint, ?_⟩
  intro I _ _ b hot j
  have land : liftEnd P y r ∈ P.landing := by
    change P.z _ = P.aux (P.base _)
    rw [hit.endpoint_base, ← haux, (D.working hr).finish]
  have he : D.mark (z + n * p) = D.sheet.loft.mark ((g ^ n).val (D.lift z)) :=
    congrArg D.sheet.loft.mark (hg n z hz).1
  rw [he, ← map_pow (D.sheet.mon b) g n]
  exact hit.note land (g ^ n) b hot j

/-- Integral monodromy preserves the exact index of the generated
lattice, including for the dual block. -/
theorem index_eq {I J : Type} [Fintype I] [DecidableEq I] (g : GL I ℤ)
    {v w : J → I → ℤ} (eq : ∀ j, w j = g.val *ᵥ v j) :
    (AddSubgroup.closure (Set.range w)).index =
      (AddSubgroup.closure (Set.range v)).index := by
  let f := g.val.mulVecLin.toAddMonoidHom
  have bij : Function.Bijective f := by
    refine Function.bijective_iff_has_inverse.mpr ⟨fun z => g.inv *ᵥ z, ?_, ?_⟩
    · intro z
      change g.inv *ᵥ (g.val *ᵥ z) = z
      rw [mulVec_mulVec, g.inv_val, one_mulVec]
    · intro z
      change g.val *ᵥ (g.inv *ᵥ z) = z
      rw [mulVec_mulVec, g.val_inv, one_mulVec]
  have idx := AddSubgroup.index_map_of_bijective bij (AddSubgroup.closure (Set.range v))
  have he : f ∘ v = w := funext fun j => (eq j).symm
  rw [AddMonoidHom.map_closure, ← Set.range_comp, he] at idx
  exact idx

end SectionConjecture.LogBound.LegendreBlock.FibreChart
end
