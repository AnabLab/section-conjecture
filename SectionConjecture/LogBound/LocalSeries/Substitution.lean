import SectionConjecture.LogBound.LocalSeries.Compose
import SectionConjecture.LogBound.LocalSeries.DiskGerm

/-!
# Convergent substitution as an identity near zero

Trperiod 779–855. A formal composite is a convergent germ. Its
values on any family of sufficiently small points may be computed
by first evaluating the inner series.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LocalSeries

open InverseChart MvPowerSeries Filter Topology

variable {k K J T : Type} [Field k] [NormedField K] [IsUltrametricDist K]
  {ψ : k →+* K} {r a B : ℝ} {f : MvPowerSeries J k} {u : J → MvPowerSeries T k}

theorem OnDisk.subst_bound (hr : 0 < r) (hs : HasSubst u) (hf : OnDisk ψ a B f)
    (hu : ∀ j, OnDisk ψ r a (u j)) : OnDisk ψ r B (subst u f) := by
  classical
  intro e
  have he : coeff e (subst u f) = ∑ᶠ d, coeff e (term f u d) := by
    rw [coeff_subst hs]
    simp only [term, coeff_C_mul, OAI.NumberTheory.Transcendence.PolyAction.monoEval, smul_eq_mul]
  have hfin := finite_coeff f hs e
  rw [he, finsum_eq_sum_of_support_subset _ (s := hfin.toFinset)
    (fun _ h => hfin.mem_toFinset.mpr h), map_sum,
    ← le_div_iff₀ (pow_pos hr _)]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (div_nonneg hf.nonneg (pow_nonneg hr.le _))
  exact fun d _ => (le_div_iff₀ (pow_pos hr _)).mpr (term_bound hr hf hu d e)

variable [Finite J]

theorem substitute (hf : f ∈ convergent ψ J) (hu : ∀ j, u j ∈ convergent ψ T)
    (h₀ : ∀ j, constantCoeff (u j) = 0) : subst u f ∈ convergent ψ T := by
  obtain ⟨a, ha, B, hb⟩ := hf
  obtain ⟨r, hr, h⟩ := common_disk hu h₀ ha
  exact ⟨r, hr, B, hb.subst_bound hr (hasSubst_of_constantCoeff_zero h₀) h⟩

variable [Fintype T] [CompleteSpace K] {I : Type} {l : Filter I} {x : I → T → K}

omit [Finite J] in
theorem eventually_converges {g : MvPowerSeries T k} (hg : g ∈ convergent ψ T)
    (hx : Tendsto x l (𝓝 0)) : ∀ᶠ t in l, ∃ z, Evaluates ψ (x t) g z := by
  obtain ⟨r, hr, B, hB⟩ := hg
  exact (hx.norm.eventually (gt_mem_nhds (by simpa using hr))).mono fun _ => hB.converges

theorem eventually_compose (hf : f ∈ convergent ψ J) (hu : ∀ j, u j ∈ convergent ψ T)
    (h₀ : ∀ j, constantCoeff (u j) = 0) (hx : Tendsto x l (𝓝 0)) :
    ∀ᶠ t in l, ∀ (y : J → K) (z : K), (∀ j, Evaluates ψ (x t) (u j) (y j)) →
      Evaluates ψ y f z → Evaluates ψ (x t) (subst u f) z := by
  obtain ⟨a, ha, B, hb⟩ := hf
  obtain ⟨r, hr, h⟩ := common_disk hu h₀ ha
  filter_upwards [hx.norm.eventually (gt_mem_nhds (by simpa using hr))] with t ht _ _ hy hz
  exact compose (hasSubst_of_constantCoeff_zero h₀) hb h ht hy hz

end SectionConjecture.LogBound.LocalSeries
