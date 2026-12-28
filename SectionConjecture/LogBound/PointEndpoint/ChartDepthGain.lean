import SectionConjecture.LogBound.PointEndpoint.PoweredDepth
import SectionConjecture.LogBound.TraceCharts.PoweredRadius
import SectionConjecture.LogBound.PointArc.Samples

/-!
# Depth gains on the two physical endpoint charts

On the arc the ordinary time polynomial is retained. Only terms
depending on an error or a perturbation are charged the deep gain.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PointEndpoint

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open MovingGates MarkedCharts TraceCharts
open scoped Classical

variable {K T J : Type} [Field K] [Fintype J] {N : ℕ} {φ : K →+* qbar}
    {d : Axes J} {E : IntermediateField ℚ qbar} {C : ℝ}

/-- The fixed cusp and sigma need no increase in price. On each
free slot the new depth is exactly the prescribed angular depth. -/
theorem held_depths (d : Axes J) (e : J → ℕ+) (g W : J → ℝ)
    (phase : J → Circle) (σ κ : ℂ)
    (strict : ∀ j, ‖holdSample d σ κ (tint e W phase) j‖ < rad e g j) :
    ∃ h : J → ℝ, (∀ j, ‖holdSample d σ κ (tint e W phase) j‖ ≤ rad e h j) ∧
      (∀ j ∈ d.free, h j = W j) ∧ ∀ j, g j ≤ h j := by
  let h : J → ℝ := fun j => if j ∈ d.free then W j else g j
  refine ⟨h, fun j => ?_, fun j hj => if_pos hj, fun j => ?_⟩
  · by_cases hj : j ∈ d.free
    · rw [holdSample_free _ _ _ _ _ hj, norm_tint]
      simp only [rad, h, if_pos hj, le_refl]
    simpa only [rad, h, if_neg hj] using (strict j).le
  by_cases hj : j ∈ d.free
  · have he : (0 : ℝ) < (e j : ℕ) := by positivity
    have ht := strict j
    rw [holdSample_free _ _ _ _ _ hj, norm_tint, rad, rad, Real.exp_lt_exp,
      neg_lt_neg_iff, div_lt_div_iff_of_pos_right he] at ht
    simpa only [h, if_pos hj] using ht.le
  simp only [h, if_neg hj, le_refl]

namespace Chart

/-- A full ordinary step in the entered Δ coordinate pays C. The
hypothesis is only imposed on the actual image of the slot map. -/
theorem common_gain {I : Type} [Fintype I] {e : J → ℕ+}
    {δ : I → J} {hd : ∀ i, δ i ∈ d.free}
    (D : Chart T φ (Axes.common E e δ hd).subst N) {g h : J → ℝ}
    (hC : 0 ≤ C) (hδ : ∀ i, C + g (δ i) ≤ h (δ i))
    (x : T) (i : J → ℤ) (hi : i ∈ (D.motion x).support) :
    C + depth e g i ≤ depth e h i := by
  have hs : DepthGain e (h - g) ∅ C (D.motion x) := by
    refine D.motion_depthGain (fun j => ?_) x
    have hc : C ≤ (h - g) (δ j) := le_sub_iff_add_le.mpr (hδ j)
    exact DepthGain.powered (δ j) (hC.trans hc) (.inr hc)
  obtain ⟨j, hj⟩ := Function.ne_iff.mp (D.based_motion x i hi).ne'
  exact hs.discount i hi ⟨j, Set.notMem_empty _, hj⟩

open MovingGates.Radial MovingGates.Radial.Ground

variable {F V D₀ : Type} [Field F] {ψ : F →+* qbar}
    {v : Emb qbar} {p : Nat.Primes} {b : ℕ} {U : Rule ψ v p b}
    [Fintype D₀] {a : ℕ} {H L : ℝ} {w : V → ℕ} {c : ℕ}
    {P : Ground.Chart ψ V D₀ a H L} {y : D₀ → Small ψ v U.t b}
    {A X Y : Type} [Fintype A] [Fintype X] [Fintype Y] {hE : ∀ x, ψ x ∈ E}
    {eA : A → ℕ+} {e : J → ℕ+} {t : A} {r : X → A} {n : ℕ} {slot : X → V}
    {δ : Y → J} {hd : ∀ i, δ i ∈ d.free}

/-- The endpoint motion on the actual arc support. Pure time terms
do not in general gain C. -/
theorem arc_gain
    (D : PointEndpoint.Chart T φ (Axes.arc U w c P y E eA e t r n slot δ hE hd).subst N)
    {g h : A ⊕ J → ℝ} (hC : 0 ≤ C) (ht : g (.inl t) ≤ h (.inl t))
    (hr : ∀ i, C + g (.inl (r i)) ≤ h (.inl (r i)))
    (hδ : ∀ i, C + g (.inr (δ i)) ≤ h (.inr (δ i)))
    (x : T) (i : A ⊕ J → ℤ) (hi : i ∈ (D.motion x).support)
    (hm : ∃ j, j ≠ Sum.inl t ∧ i j ≠ 0) :
    C + depth (Sum.elim eA e) g i ≤ depth (Sum.elim eA e) h i := by
  have hs : DepthGain (Sum.elim eA e) (h - g) {Sum.inl t} C (D.motion x) := by
    refine D.motion_depthGain ?_ x
    rintro (j | j)
    · exact DepthGain.corrected (t := Sum.inl t) (b := Sum.inl (r j)) n
        (U.increment w c P y (slot j)) (Set.mem_singleton _) (sub_nonneg.mpr ht)
        (le_sub_iff_add_le.mpr (hr j)) hC
    have hc : C ≤ (h - g) (.inr (δ j)) := le_sub_iff_add_le.mpr (hδ j)
    exact DepthGain.powered (Sum.inr (δ j)) (hC.trans hc) (.inr hc)
  exact hs.discount i hi hm

end Chart

/-- The same estimate for the scalar coordinates taken directly
from the time tape before adjoining the extra axes. -/
theorem relative_arc_gain {I : Type} [Fintype I] (c : ℕ → K) (ι : I ↪ J)
    (e : J → ℕ+) (t b : I) (n : ℕ) {g h : J → ℝ}
    (hC : 0 ≤ C) (ht : g (ι t) ≤ h (ι t)) (hb : C + g (ι b) ≤ h (ι b))
    (i : J → ℤ) (hi : i ∈ (PointArc.relative c ι e t b n).support)
    (hm : ∃ j, j ≠ ι t ∧ i j ≠ 0) :
    C + depth e g i ≤ depth e h i := by
  have hs : DepthGain (e ∘ ι) ((h - g) ∘ ι) {t} C
      (sew I K (PointArc.raw c ι e t b n)) := by
    rw [PointArc.raw, map_add, map_sum]
    have he : C ≤ ((h - g) ∘ ι) b := le_sub_iff_add_le.mpr hb
    refine DepthGain.add (DepthGain.sum fun m _ => ?_)
      (DepthGain.powered b (hC.trans he) (.inr he))
    rw [map_mul, map_pow, MarkedCharts.sew_C]
    exact (DepthGain.constant _).mul
      ((DepthGain.powered t (sub_nonneg.mpr ht) (.inl (Set.mem_singleton _))).pow m)
  have hg : DepthGain e (h - g) {ι t} C (PointArc.relative c ι e t b n) := by
    refine (DepthGain.constant _).mul ?_
    intro a ha
    rw [PointArc.change, support_rename] at ha
    obtain ⟨u, hu, rfl⟩ := ha
    rw [depth_pad]
    refine ⟨(hs u hu).1, (hs u hu).2.imp_left (fun hp j hj => ?_)⟩
    by_cases hι : j ∈ Set.range ι
    · obtain ⟨k, rfl⟩ := hι
      rw [pad_apply]
      exact hp k (fun he => hj (congrArg ι (show k = t from he)))
    exact pad_off ι u hι
  exact hg.discount i hi hm

end SectionConjecture.LogBound.PointEndpoint
