import OAI.NumberTheory.Transcendence.MixedTate.AV.CoordsExp
import SectionConjecture.LogBound.TorusCharts.PeriodLine

/-!
# Prime-to-N points in opens of groups with spanning periods

Trperiod 398–408. In a group with surjective exponential whose periods
span the complex Lie space, replace the summands in a period expansion
one at a time, keeping the resulting point inside the prescribed open.
-/

set_option autoImplicit false

open AlgebraicGeometry OAI.NumberTheory.Transcendence Filter Topology

namespace SectionConjecture.LogBound.TorusCharts.PeriodLine

variable {S : Scheme.{0}} {G : AGp S} {s : S.pt ℂ} [AGp.ExpTheory]
  {N : ℕ} (hN : 0 < N) (U : G.alg.X.Opens)

include hN

/-- Replace one complex multiple of a period, with arbitrary offset. -/
theorem replace_one (v : G.Lie s) (hv : v ∈ G.lattice s)
    (a : ℂ) (x : G.pt s) (h : (x + G.exp s (a • v)).val.support ∈ U) :
    ∃ (t : G.pt s) (m : ℕ), 0 < m ∧ m.Coprime N ∧ m • t = 0 ∧ (x + t).val.support ∈ U := by
  let γ := fun z : ℂ => (x + G.exp s (z • v)).val
  have hc : Continuous fun z => (γ z).support :=
    Scheme.pt.continuous_support.comp (AGp.continuous_val.comp
      (continuous_const.add ((AGp.continuous_exp G s).comp (continuous_id.smul continuous_const))))
  have ha (z : ℂ) (f) (hf : G.alg.X.RegAt (γ z).support f) :
      AnalyticAt ℂ (fun w => (γ w).eval f) z :=
    (AGp.analyticAt_add_exp x (z • v) f hf).comp (f := fun w : ℂ => w • v)
      (show AnalyticAt ℂ (fun w : ℂ => w • v) z from analyticAt_id.smul analyticAt_const)
  obtain ⟨m, hm, hp, hu⟩ := reciprocal hN (near (γ := γ) hc ha U (a := a) h 0)
  refine ⟨G.exp s ((m : ℂ)⁻¹ • v), m, hm, hp, ?_, hu⟩
  rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, smul_inv_smul₀ (Nat.cast_ne_zero.mpr hm.ne')]
  exact AGp.mem_lattice.mp hv

/-- A complex linear combination of periods may be replaced by a
torsion point with the allowed denominators. -/
theorem replace_span (v : G.Lie s)
    (hv : v ∈ Submodule.span ℂ (G.lattice s : Set (G.Lie s))) (a : ℂ)
    (x : G.pt s) (h : (x + G.exp s (a • v)).val.support ∈ U) :
    ∃ (t : G.pt s) (m : ℕ), 0 < m ∧ m.Coprime N ∧ m • t = 0 ∧ (x + t).val.support ∈ U := by
  induction hv using Submodule.span_induction generalizing a x with
  | mem w hw => exact replace_one hN U w hw a x h
  | zero => exact ⟨0, 1, Nat.one_pos, Nat.coprime_one_left _, one_smul _ _, by simpa using h⟩
  | smul b w _ ih =>
    rw [← mul_smul] at h
    exact ih (a * b) x h
  | add v w _ _ ihv ihw =>
    rw [smul_add, map_add, ← add_assoc] at h
    obtain ⟨t, m, hm, hp, ht, hu⟩ := ihw a _ h
    rw [add_right_comm] at hu
    obtain ⟨u, n, hn, hq, hv, hr⟩ := ihv a _ hu
    refine ⟨t + u, m * n, Nat.mul_pos hm hn, hp.mul_left hq, ?_, by rwa [← add_assoc]⟩
    rw [smul_add, mul_comm m n, mul_smul, ht, smul_zero, zero_add, mul_comm, mul_smul, hv, smul_zero]

/-- Complex prime-to-`N` torsion meets every open having a complex
point, for a connected group with perfect period comparison. -/
theorem complex (hg : G.Good) (hb : G.Balanced s) (x : G.pt s) (hx : x.val.support ∈ U) :
    ∃ (t : G.pt s) (m : ℕ), 0 < m ∧ m.Coprime N ∧ m • t = 0 ∧ t.val.support ∈ U := by
  obtain ⟨v, rfl⟩ := hg.exp_surjective s x
  simpa only [zero_add] using replace_span hN U v (by rw [hb.span]; trivial) 1 0 (by simpa)

end SectionConjecture.LogBound.TorusCharts.PeriodLine
