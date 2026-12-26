import SectionConjecture.LogBound.PlaneAnchor.DiscPrimitive
import SectionConjecture.LogBound.PlaneAnchor.Smoothing

/-!
# Local contributions to the periods near a nodal fibre

For each oriented piece retain the density, its holomorphic finite part
and its coefficient of τ. In a crossing the latter is itself the integral
of a positive waist. For arcs outside the boxes only the two endpoints
need to vary holomorphically.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor

open Set Filter Metric Topology MeasureTheory Node

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {x : X} {w : X → ℂ}

/-- The integral along a piece in the local logarithmic chart. -/
structure Expansion (x : X) (w : X → ℂ) (F : X → ℂ → ℝ → ℂ) (U B : X → ℂ) : Prop where
  regular : AnalyticAt ℂ U x
  slope : AnalyticAt ℂ B x
  formula : ∀ᶠ y in 𝓝 x, ∀ τ : ℂ, Complex.exp (spin * τ) = w y →
    ContinuousOn (F y τ) (Icc 0 1) ∧ (∫ t in (0:ℝ)..1, F y τ t) = U y + τ * B y

namespace Expansion

/-- Subtract an oriented piece by negating its density. -/
theorem neg {F U B} (h : Expansion x w F U B) : Expansion x w (-F) (-U) (-B) := by
  refine ⟨h.regular.neg, h.slope.neg, ?_⟩
  filter_upwards [h.formula] with y hy
  intro τ hτ
  obtain ⟨c, e⟩ := hy τ hτ
  refine ⟨c.neg, ?_⟩
  simp only [Pi.neg_apply, intervalIntegral.integral_neg, e, mul_neg, neg_add]

/-- Traversing the piece backwards reverses both its finite part and its slope. -/
theorem reverse {F U B} (h : Expansion x w F U B) :
    Expansion x w (fun y τ t => -F y τ (1 - t)) (-U) (-B) := by
  refine ⟨h.regular.neg, h.slope.neg, ?_⟩
  filter_upwards [h.formula] with y hy
  intro τ hτ
  obtain ⟨hc, he⟩ := hy τ hτ
  have hm : MapsTo (fun t => 1 - t) (Icc (0 : ℝ) 1) (Icc 0 1) :=
    fun _ ht => ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
  refine ⟨(hc.comp (continuousOn_const.sub continuousOn_id) hm).neg, ?_⟩
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_comp_sub_left,
    sub_self, sub_zero, he, neg_add, Pi.neg_apply, Pi.neg_apply, mul_neg]

/-- To verify the density identity on a return leg, use the original chart
at the reflected parameter with the opposite speed. -/
theorem reverse_agree {ρ : ℝ → ℝ} {t v : ℝ} {F : ℝ → ℂ} {R : ℂ}
    (hρ : HasDerivAt ρ v t)
    (h : HasDerivAt (fun u => 1 - ρ u) (-v) t → (-v) • F (1 - ρ t) = R) :
    v • (-F (1 - ρ t)) = R := by
  rw [smul_neg, ← neg_smul]
  exact h (hρ.const_sub 1)

/-- A regular disc arc contributes only the difference of its endpoint primitives. -/
theorem arc [FiniteDimensional ℂ X] {D : Set X} (ho : IsOpen D) (hx : x ∈ D)
    {c : ℂ} {r : ℝ} {f : X × ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (D ×ˢ ball c r))
    {γ v : X → ℝ → ℂ}
    (ha : AnalyticAt ℂ (fun y => γ y 0) x) (hb : AnalyticAt ℂ (fun y => γ y 1) x)
    (h : ∀ᶠ y in 𝓝 x, (∀ t ∈ Icc (0:ℝ) 1, HasDerivAt (γ y) (v y t) t) ∧
      ContinuousOn (v y) (Icc 0 1) ∧ MapsTo (γ y) (Icc 0 1) (ball c r)) :
    Expansion x w (fun y _ t => f (y, γ y t) * v y t)
      (fun y => Arc.primitive c f (y, γ y 1) - Arc.primitive c f (y, γ y 0)) 0 := by
  have hQ := Arc.analytic_primitive ho hf
  have hm := h.self_of_nhds.2.2
  have h₁ := (hQ _ ⟨hx, hm (right_mem_Icc.mpr zero_le_one)⟩).comp (analyticAt_id.prod hb)
  have h₀ := (hQ _ ⟨hx, hm (left_mem_Icc.mpr zero_le_one)⟩).comp (analyticAt_id.prod ha)
  refine ⟨h₁.sub h₀, analyticAt_const, ?_⟩
  filter_upwards [ho.mem_nhds hx, h] with y hy hh
  intro τ _
  have e := Arc.integral_eq (a := 0) (b := 1) (γ := γ y) (v := v y) hf hy
    (by simpa using hh.1) (by simpa using hh.2.1) (by simpa using hh.2.2)
  refine ⟨?_, by simpa using e⟩
  refine (hf.continuousOn.comp (f := fun t => (y, γ y t))
    (continuousOn_const.prodMk (HasDerivAt.continuousOn hh.1)) ?_).mul hh.2.1
  exact fun _ ht => ⟨hy, hh.2.2 ht⟩

end Expansion

namespace Node.Split

variable {ι : Type} [Fintype ι] {f : (ι → ℂ) × ℂ × ℂ → ℂ} (D : Split f)
    {P : X → ι → ℂ} {a b : ℂ}

/-- The integrand on a crossing is continuous up to both ends. -/
lemma continuous_density {p : ι → ℂ} (hp : ‖p‖ < D.r) (ha : ‖a‖ < D.r)
    (hb : ‖b‖ < D.r) {L : ℂ} (hL : L.re ≤ 0) :
    ContinuousOn (fun t => L * f (p, traverse a b L t)) (Icc (0:ℝ) 1) :=
  continuousOn_const.mul (D.form.continuousOn.comp (by unfold traverse; fun_prop)
    (D.along hp ha hb hL))

/-- Use one logarithm for every column. The crossing and waist use the same
parameters and the same initial point on every sheet. -/
theorem expansions (hP : AnalyticAt ℂ P x) (hp : ‖P x‖ < D.r)
    (ha : ‖a‖ < D.r) (hb : ‖b‖ < D.r)
    {h : X → ℂ} (hw : AnalyticAt ℂ w x) (hw0 : w x = 0) (hh : AnalyticAt ℂ h x)
    {l : X → ℂ} (hl : AnalyticAt ℂ l x)
    (hl' : ∀ᶠ y in 𝓝 x, Complex.exp (l y) = h y / (a * b)) :
      let e := fun y => w y * (h y / (a * b))
      let B := fun y => D.slope (P y) (a * b * e y)
      Expansion x w (fun y τ t => (spin * τ + l y) * f (P y, traverse a b (spin * τ + l y) t))
        (fun y => D.finitePart (P y) a b (e y) (l y)) B ∧
      Expansion x w (fun y _ t => spin * f (P y, traverse a (b * e y) spin t)) B 0 := by
  obtain ⟨hu, hv, hr⟩ := D.smoothing hP hp ha hb hw hw0 hh hl hl'
  let e := fun y => w y * (h y / (a * b))
  have he : AnalyticAt ℂ e x := hw.mul hh.div_const
  have hs : ∀ᶠ y in 𝓝 x, ‖e y‖ < 1 :=
    he.continuousAt.norm.eventually (gt_mem_nhds (by simp [e, hw0]))
  refine ⟨⟨hu, hv, ?_⟩, ⟨hv, analyticAt_const, ?_⟩⟩
  · filter_upwards [hr, hs, hP.continuousAt.norm.eventually (gt_mem_nhds hp)]
      with y hy hs' hp'
    intro τ hτ
    obtain ⟨eq, hread, _⟩ := hy τ hτ
    refine ⟨D.continuous_density hp' ha hb ?_, hread⟩
    apply Real.exp_le_one_iff.mp
    rw [← Complex.norm_exp, eq]
    exact hs'.le
  · filter_upwards [hr, hs, hP.continuousAt.norm.eventually (gt_mem_nhds hp)]
      with y hy hs' hp'
    intro τ hτ
    have hn : ‖b * e y‖ < D.r := by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) hs'.le).trans_lt hb
    refine ⟨D.continuous_density hp' ha hn (by simp [spin]), ?_⟩
    rw [Pi.zero_apply, mul_zero, add_zero]
    exact (hy τ hτ).2.2

end Node.Split
end SectionConjecture.LogBound.PlaneAnchor
