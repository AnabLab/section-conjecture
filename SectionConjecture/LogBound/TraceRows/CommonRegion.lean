import SectionConjecture.LogBound.Trace.SectionNorm
import SectionConjecture.LogBound.TraceRows.Endpoints
import SectionConjecture.LogBound.TraceRows.Grid

/-!
# A single trace region for all conjugate covers

Proof-GroundFields §4, trmark 437–483 and trmean 312–323. On the
common torus take the product of the metrics on the excluded divisors
after rescaling each one by a constant at most one. The cutoff for the
sum of their normalized depths works for every original divisor.

Choose a good neighbourhood on the underlying group before choosing
coordinates for the period grid. At any subsequent choice of periods,
the same working points have compact lifts in the common region.
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology

namespace SectionConjecture.LogBound

variable {g : ℕ} {B : Trace.Basis g} {ι : Type*} [Fintype ι]

namespace Trace.SectionNorm

/-- Make the norm at most one globally, decreasing it only by
a fixed positive factor. The zero set is unchanged. -/
theorem normalize {N : Space g → ℝ} (h : SectionNorm B N) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ (∀ z, N z * a ≤ 1) ∧ SectionNorm B (fun z => N z * a) := by
  obtain ⟨D, hd, hD⟩ := cell B
  obtain ⟨M, hm⟩ := hd.bddAbove_image h.continuous.continuousOn
  let a := (max 1 M)⁻¹
  have hM : 0 < max 1 M := zero_lt_one.trans_le (le_max_left ..)
  have ha : 0 < a := inv_pos.mpr hM
  refine ⟨a, ha, inv_le_one_of_one_le₀ (le_max_left ..), ?_, ?_⟩
  · intro z
    obtain ⟨y, hy, n, rfl⟩ := hD z
    rw [h.periodic n]
    exact (mul_inv_le_iff₀ hM).mpr (by
      rw [one_mul]
      exact (hm (mem_image_of_mem N hy)).trans (le_max_right ..))
  · refine ⟨fun n y => by rw [h.periodic n], fun x => ?_⟩
    obtain ⟨f, w, hf, hw, he⟩ := h.chart x
    refine ⟨f, fun z => w z + Real.log a, hf, hw.add contDiffAt_const, ?_⟩
    filter_upwards [he] with z hz
    rw [hz, Real.exp_add, Real.exp_log ha, mul_assoc]

/-- The tensor product metric on the product section. -/
theorem prod {N : ι → Space g → ℝ} (h : ∀ i, SectionNorm B (N i)) :
    SectionNorm B (fun z => ∏ i, N i z) := by
  refine ⟨fun n z => Finset.prod_congr rfl (fun i _ => (h i).periodic n z), fun x => ?_⟩
  choose f w hf hw he using fun i => (h i).chart x
  refine ⟨fun z => ∏ i, f i z, fun z => ∑ i, w i z,
    Finset.univ.analyticAt_fun_prod (fun i _ => hf i), ContDiffAt.sum (fun i _ => hw i), ?_⟩
  filter_upwards [eventually_all.mpr he] with z hz
  simp only [hz, Finset.prod_mul_distrib, norm_prod, Real.exp_sum]

/-- The depth for the entire intersection dominates each original
depth, including when the original metric has not been normalized. -/
theorem common {N : ι → Space g → ℝ} (h : ∀ i, SectionNorm B (N i)) :
    ∃ b, Depth B {x | ∀ i, 0 < N i x} b ∧
      ∀ x, (∀ i, 0 < N i x) → ∀ i, -Real.log (N i x) ≤ b x := by
  classical
  choose a ha ha' hu hh using fun i => (h i).normalize
  let P (x : Space g) := ∏ i, N i x * a i
  have hp : ∀ x, P x ≤ 1 := fun x => Finset.prod_le_one₀
    (fun i _ => mul_nonneg ((h i).nonneg x) (ha i).le) (fun i _ => hu i x)
  have hle (x : Space g) (i : ι) : P x ≤ N i x := by
    have hr : ∏ j ∈ Finset.univ.erase i, N j x * a j ≤ 1 :=
      Finset.prod_le_one₀ (fun j _ => mul_nonneg ((h j).nonneg x) (ha j).le)
        (fun j _ => hu j x)
    unfold P
    rw [← Finset.mul_prod_erase _ (fun j => N j x * a j) (Finset.mem_univ i)]
    exact (mul_le_of_le_one_right (mul_nonneg ((h i).nonneg x) (ha i).le) hr).trans
      (mul_le_of_le_one_right ((h i).nonneg x) (ha' i))
  have hpos (x) (hx : ∀ i, 0 < N i x) : 0 < P x :=
    Finset.prod_pos fun i _ => mul_pos (hx i) (ha i)
  have he : {x | ∀ i, 0 < N i x} = {x | 0 < P x} := Set.ext fun x =>
    ⟨hpos x, fun hx i => lt_of_lt_of_le hx (hle x i)⟩
  refine ⟨fun x => -Real.log (P x), ?_, fun x hx i =>
    neg_le_neg (Real.log_le_log (hpos x hx) (hle x i))⟩
  rw [he]
  exact (prod hh).depth hp

end Trace.SectionNorm

namespace TraceRows

open Trace

variable {A : Type*} [Zero A] (M : ι → A → ℝ)

/-- The same test on the underlying group, independent of all
choices of period coordinates. -/
def good : Set A := {x | ∀ i, M i 0 / 2 ≤ M i x}

/-- The good set may be imposed before the working box. -/
theorem good_mem_nhds [TopologicalSpace A] (hc : ∀ i, ContinuousAt (M i) 0)
    (hm : ∀ i, 0 < M i 0) : good M ∈ 𝓝 0 := by
  apply eventually_all.mpr
  intro i
  exact (hc i).eventually (le_mem_nhds (half_lt_self (hm i)))

/-- A common analytic chart on the abelian variety. The functions
on the Lie space must represent the norms for the given reading of
the period coordinates. -/
structure SectionChart (g : ℕ) where
  positive : 0 < g
  B : Trace.Basis g
  point : UnitAddTorus (Fin (2 * g)) → A
  origin : point 0 = 0
  avoids : ∀ i, 0 < M i 0
  sectionNorm : ∀ i, SectionNorm B (fun x => M i (point (project B x)))
  κ : Space g → Space g
  analytic : AnalyticAt ℂ κ 0
  center : κ 0 = 0
  inverse : Function.Bijective (fderiv ℂ κ 0)

namespace SectionChart

variable {M} (c : SectionChart M g)

/-- The pullbacks of the original norms. -/
def normAt (i : ι) (x : Space g) : ℝ := M i (c.point (project c.B x))

omit [Fintype ι] in
private theorem atZero (i : ι) : c.normAt i 0 = M i 0 := by
  have he : project c.B 0 = 0 := by ext; simp [project]
  rw [normAt, he, c.origin]

omit [Fintype ι] in
private theorem closed : IsClosed {x | c.point (project c.B x) ∈ good M} := by
  change IsClosed {x | ∀ i, M i 0 / 2 ≤ c.normAt i x}
  rw [ofPred_forall]
  exact isClosed_iInter fun i => isClosed_le continuous_const (c.sectionNorm i).continuous

private theorem near : {x | c.point (project c.B x) ∈ good M} ∈ 𝓝 (0 : Space g) := by
  change ∀ᶠ x in 𝓝 (0 : Space g), ∀ i, M i 0 / 2 ≤ c.normAt i x
  apply eventually_all.mpr
  intro i
  have h : M i 0 / 2 < c.normAt i 0 := by rw [c.atZero]; exact half_lt_self (c.avoids i)
  exact (c.sectionNorm i).continuous.continuousAt.eventually (le_mem_nhds h)

omit [Fintype ι] in
private theorem live {x : Space g} (hx : c.point (project c.B x) ∈ good M) (i : ι) :
    0 < c.normAt i x :=
  (half_pos (c.avoids i)).trans_le (hx i)

/-- Use a closed period cell for the working lifts. Arc endpoints
only need a compact neighbourhood of zero. -/
def region : Region g where
  positive := c.positive
  B := c.B
  D := (c.B '' Icc 0 1) ∩ {x | c.point (project c.B x) ∈ good M}
  U := {x | ∀ i, 0 < c.normAt i x}
  C := Metric.closedBall 0 1 ∩ {x | c.point (project c.B x) ∈ good M}
  b := (SectionNorm.common c.sectionNorm).choose
  κ := c.κ
  depth := (SectionNorm.common c.sectionNorm).choose_spec.1
  compact := (isCompact_Icc.image c.B.continuous).inter_right c.closed
  inside := fun _ hx => c.live hx.2
  endpoints := (isCompact_closedBall _ _).inter_right c.closed
  live := fun _ hx => c.live hx.2
  nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one, mem_of_mem_nhds c.near⟩
  analytic := c.analytic
  center := c.center
  inverse := c.inverse

/-- The lift has exactly the prescribed reading, even at a boundary
of the fundamental cell. -/
theorem lift (p : UnitAddTorus (Fin (2 * g))) (hp : c.point p ∈ good M) :
    ∃ x ∈ c.region.D, project c.region.B x = p := by
  let y : Fin (2 * g) → ℝ := fun j => (AddCircle.equivIoc (1 : ℝ) 0 (p j)).val
  have hy (j) : y j ∈ Ioc (0 : ℝ) 1 := by
    simpa [y] using (AddCircle.equivIoc (1 : ℝ) 0 (p j)).property
  have he : project c.B (c.B y) = p := by
    funext j
    rw [project, c.B.symm_apply_apply]
    exact AddCircle.coe_equivIoc
  refine ⟨c.B y, ⟨⟨y, ⟨fun j => (hy j).1.le, fun j => (hy j).2⟩, rfl⟩, ?_⟩, he⟩
  change c.point (project c.B (c.B y)) ∈ good M
  rwa [he]

/-- Compact containment of the arc is uniform in all the copies. -/
theorem arc : c.region.C ∈ 𝓝 (0 : Space g) :=
  inter_mem (Metric.closedBall_mem_nhds _ zero_lt_one) c.near

/-- The larger open for the trace is inside the larger open for
each particular conjugate, at the very same level. -/
theorem domain {L : ℝ} {z : Space g} (hz : z ∈ c.region.domain L) (i : ι) :
    0 < c.normAt i z ∧ -Real.log (c.normAt i z) < L :=
  ⟨hz.1 i, ((SectionNorm.common c.sectionNorm).choose_spec.2 z hz.1 i).trans_lt hz.2⟩

end SectionChart
end TraceRows
end SectionConjecture.LogBound
end
