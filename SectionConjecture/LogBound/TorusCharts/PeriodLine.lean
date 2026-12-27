import OAI.NumberTheory.Transcendence.Geo.Point.Residue
import OAI.NumberTheory.Transcendence.Geo.Proj.UnitOpen
import OAI.NumberTheory.Transcendence.MixedTate.AV.Exp
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Meeting an open along a complex line

Trperiod 398–408. A holomorphic line in the complex points of a
scheme meeting a Zariski open meets it at every sufficiently small
nonzero parameter. This permits replacing any scalar multiple of a
period by division by an integer coprime to a fixed modulus.
-/

set_option autoImplicit false

open AlgebraicGeometry Filter Topology

namespace SectionConjecture.LogBound.TorusCharts.PeriodLine

variable {X : Scheme.{0}} {γ : ℂ → X.pt ℂ}

/-- The inverse image is locally co-discrete at every point of its
closure. Use one regular function from an affine neighbourhood of
the limiting point, chosen after fixing the disk of analyticity. -/
private theorem punctured (hc : Continuous fun z => (γ z).support)
    (ha : ∀ z f, X.RegAt (γ z).support f → AnalyticAt ℂ (fun w => (γ w).eval f) z)
    (U : X.Opens) {z : ℂ} (hz : z ∈ closure {w | (γ w).support ∈ U}) :
    ∀ᶠ w in 𝓝[≠] z, (γ w).support ∈ U := by
  obtain ⟨W, hW, h, -⟩ := exists_isAffineOpen_mem_and_subset
    (show (γ z).support ∈ (⊤ : X.Opens) from trivial)
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp
    ((hc.continuousAt (x := z)).preimage_mem_nhds (W.2.mem_nhds h))
  obtain ⟨a, haU, har⟩ := (mem_closure_iff_frequently.mp hz |>.and_eventually
    (Metric.ball_mem_nhds z hr)).exists
  obtain ⟨g, hsub, hg⟩ := hW.exists_basicOpen_le (V := U) ⟨(γ a).support, haU⟩ (hb har)
  let f := X.rawOf W g
  have hreg (w : ℂ) (hw : w ∈ Metric.ball z r) : X.RegAt (γ w).support f :=
    X.regOn_rawOf W g _ (hb hw)
  have mem (w : ℂ) (hw : w ∈ Metric.ball z r) :
      (γ w).eval f ≠ 0 ↔ (γ w).support ∈ X.basicOpen g := by
    rw [(γ w).eval_ne_zero_iff, ← (hreg w hw).mem_unitOpen, Scheme.unitOpen_rawOf]
  have han : AnalyticOnNhd ℂ (fun w => (γ w).eval f) (Metric.ball z r) :=
    fun w hw => ha w f (hreg w hw)
  have hz' := Metric.mem_ball_self (x := z) hr
  rcases (han z hz').eventually_eq_zero_or_eventually_ne_zero with he|hne
  · have eq := han.eqOn_of_preconnected_of_eventuallyEq
      (analyticOnNhd_const (v := (0 : ℂ))) (convex_ball z r).isPreconnected hz' he
    exact ((mem a har).mpr hg (eq har)).elim
  · filter_upwards [hne, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds z hr)]
      with w hw hwr using hsub ((mem w hwr).mp hw)

/-- Once the line meets the open, it meets it off a discrete set. -/
theorem near (hc : Continuous fun z => (γ z).support)
    (ha : ∀ z f, X.RegAt (γ z).support f → AnalyticAt ℂ (fun w => (γ w).eval f) z)
    (U : X.Opens) {a : ℂ} (h : (γ a).support ∈ U) (z : ℂ) :
    ∀ᶠ w in 𝓝[≠] z, (γ w).support ∈ U := by
  let s := {w | (γ w).support ∈ U}
  have ho : IsOpen (closure s) := by
    rw [isOpen_iff_mem_nhds]
    intro w hw
    filter_upwards [eventually_nhdsWithin_iff.mp (punctured hc ha U hw)] with b hb
    by_cases e : b = w
    · exact e.symm ▸ hw
    · exact subset_closure (hb e)
  have hall := IsClopen.eq_univ ⟨isClosed_closure, ho⟩
    (Set.Nonempty.closure (show s.Nonempty from ⟨a, h⟩))
  exact punctured hc ha U (show z ∈ closure s by rw [hall]; trivial)

/-- Test the open at a reciprocal integer coprime to the modulus. -/
theorem reciprocal {N : ℕ} (hN : 0 < N) {P : ℂ → Prop} (h : ∀ᶠ z in 𝓝[≠] (0 : ℂ), P z) :
    ∃ m : ℕ, 0 < m ∧ m.Coprime N ∧ P (m : ℂ)⁻¹ := by
  have ht : Tendsto (fun i : ℕ => i * N + 1) atTop atTop :=
    tendsto_atTop_mono (fun i => (Nat.le_mul_of_pos_right i hN).trans (Nat.le_succ _)) tendsto_id
  obtain ⟨i, hi⟩ := ((tendsto_inv₀_cobounded'.comp
    (tendsto_natCast_atTop_cobounded.comp ht)).eventually h).exists
  exact ⟨i * N + 1, Nat.succ_pos _, (Nat.coprime_mul_right_add_left 1 N i).mpr
    (Nat.coprime_one_left _), hi⟩

end SectionConjecture.LogBound.TorusCharts.PeriodLine
