import SectionConjecture.LogBound.TraceCharts.LiftConvex
import SectionConjecture.LogBound.TraceCharts.EtaleLift

/-!
# Continuing all the rows along the ordinary displacement

Trmark 309–318 and trmean 217–250. The initial ordering is shared
with the Taylor calculation on a small neighbourhood. The injection
persists over the entire convex domain by uniqueness through any point.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence Filter Topology Metric

variable {R D I : Type} [CommRing R] [CommRing D] [Algebra R D]
  [Module.Finite R D] [Algebra.Etale R D] {U V : Set ℂ} {w : ℕ}

/-- Extend the local family without changing its germ at the centre
or any of the chosen window indices. -/
theorem continue_sheet_family (ho : IsOpen U) (hc : Convex ℝ U) {z₀ : ℂ} (hz : z₀ ∈ U)
    (p : ℂ → R →+* ℂ) (hp : ∀ x, ContinuousOn (fun z => p z x) U)
    (q : I → ℂ → D →+* ℂ) (s : I → Fin w) (hv : V ∈ 𝓝 z₀)
    (hq : ∀ i x, ContinuousOn (fun z => q i z x) V)
    (ha : ∀ z ∈ V, ∃ a : I ↪ Sol (p z) D × Fin w,
      ∀ i, (a i).1.toRingHom = q i z ∧ (a i).2 = s i) :
    ∃ Q : I → ℂ → D →+* ℂ, (∀ᶠ z in 𝓝 z₀, ∀ i, Q i z = q i z) ∧
      (∀ i x, ContinuousOn (fun z => Q i z x) U) ∧
      ∀ z ∈ U, ∃ e : I ↪ Sol (p z) D × Fin w,
        ∀ i, (e i).1.toRingHom = Q i z ∧ (e i).2 = s i := by
  have hb (z) (h : z ∈ V) (i) (x) : q i z (algebraMap R D x) = p z x := by
    obtain ⟨a, he⟩ := ha z h
    rw [← (he i).1]
    exact (a i).1.commutes x
  choose Q hQ₀ hQ hbase using
    fun i => exists_lift_convex ho hc hz p hp (q i z₀) (hb z₀ (mem_of_mem_nhds hv) i)
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.mp (inter_mem (ho.mem_nhds hz) hv)
  have hagree (i) : Set.EqOn (Q i) (q i) (ball z₀ r) :=
    EtaleLift.eqOn_of_isPreconnected (P := R) (convex_ball _ _).isPreconnected
      (fun x => (hQ i x).mono fun _ h => (hr' h).1)
      (fun x => (hq i x).mono fun _ h => (hr' h).2)
      (fun z h x => (hbase i z (hr' h).1 x).trans (hb z (hr' h).2 i x).symm)
      (mem_ball_self hr) (hQ₀ i)
  refine ⟨Q, Filter.mem_of_superset (ball_mem_nhds z₀ hr) fun _ h i => hagree i h, hQ, ?_⟩
  intro z h
  let f (i : I) : Sol (p z) D × Fin w := (⟨Q i z, hbase i z h⟩, s i)
  refine ⟨⟨f, ?_⟩, fun i => ⟨rfl, rfl⟩⟩
  intro i j e
  have hsame : Q i z = Q j z :=
    congrArg (fun t : Sol (p z) D × Fin w => t.1.toRingHom) e
  have hg := EtaleLift.eqOn_of_isPreconnected (P := R) hc.isPreconnected
    (hQ i) (hQ j) (fun y hy x => (hbase i y hy x).trans (hbase j y hy x).symm) h hsame hz
  obtain ⟨a, he⟩ := ha z₀ (mem_of_mem_nhds hv)
  have hw : s i = s j := congrArg Prod.snd e
  apply a.injective
  refine Prod.ext (Sol.ext fun d => ?_) ((he i).2.trans (hw.trans (he j).2.symm))
  exact RingHom.congr_fun ((he i).1.trans ((hQ₀ i).symm.trans
    (hg.trans ((hQ₀ j).trans (he j).1.symm)))) d

end SectionConjecture.LogBound.TraceCharts
