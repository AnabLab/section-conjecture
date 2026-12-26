import OAI.AlgebraicGeometry.ZilberPink.Coefficients.Meridian
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.Degeneration
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.CompatibleMaps

/-!
# Markings on the tail of a boundary ray

The logarithm stored on a marked ray need not have bounded real
part. Retain it and correct it by a logarithm of the multiplier
with the prescribed value on the face. On a final interval, every
change to a marking of this sector is one fixed rational matrix.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.CurveAnchor

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Tangent FlagGeneration.CurveDetection Coefficients
open Filter Matrix Set
open scoped unitInterval Topology

variable {J : Hall} {n : Type} [Fintype n] [DecidableEq n]

/-- Two continuous markings of the same path on a final interval
are related by a single rational change of marking there. -/
theorem final_shift (V : ArithmeticSystem 2 J n) (f g : I → J.Mark)
    (hf : ∀ᶠ i in 𝓝[>] (0 : I), ContinuousAt f i)
    (hg : ∀ᶠ i in 𝓝[>] (0 : I), ContinuousAt g i)
    (h : ∀ᶠ i in 𝓝[>] (0 : I), J.loc (f i) = J.loc (g i)) :
    ∃ B : GL n ℚ, ∀ᶠ i in 𝓝[>] (0 : I), ∃ e, V.shift (f i) (g i) e = B := by
  obtain ⟨u, hu, s⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' (zero_lt_one : (0 : I) < 1)).mp
    (hf.and (hg.and h))
  let D := Ioo (0 : I) u
  have cf : ContinuousOn f D := fun i hi => (s hi).1.continuousWithinAt
  have cg : ContinuousOn g D := fun i hi => (s hi).2.1.continuousWithinAt
  have e (i : D) : J.loc (f i) = J.loc (g i) := (s i.prop).2.2
  obtain ⟨v, hv⟩ := exists_between (show 0 < u from hu)
  let t : D := ⟨v,hv⟩
  have hc : IsConnected D := ⟨⟨v, hv⟩, isPreconnected_Ioo⟩
  have : LocallyPathConnectedSpace I := (convex_Icc (𝕜 := ℝ) 0 1).locallyPathConnectedSpace
  have : PathConnectedSpace D := isPathConnected_iff_pathConnectedSpace.mp
    (isOpen_Ioo.isConnected_iff_isPathConnected.mp hc)
  refine ⟨V.shift _ _ (e t), ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (show 0 < u from hu)] with i hi
  exact ⟨e ⟨i,hi⟩, V.shift_eq ⟨_, cf.domRestrict⟩ ⟨_, cg.domRestrict⟩ e ⟨i, hi⟩ t⟩

/-- Vanishing of the exponential is enough to reach every upper
half-plane, without any hypothesis on the winding of the path. -/
theorem high_of_q {α : Type} {l : Filter α} {z : α → ℂ}
    (h : Tendsto (fun i => Puiseux.q (z i)) l (𝓝 0)) : Tendsto z l high := by
  apply tendsto_comap_iff.mpr
  apply tendsto_atTop.2
  intro b
  have ht := h.norm
  rw [norm_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds (Real.exp_pos (-2 * Real.pi * b)))] with i hi
  rw [Puiseux.norm_q, Real.exp_lt_exp] at hi
  exact le_of_not_gt fun h => hi.not_ge
    (mul_le_mul_of_nonpos_left h.le (by have := Real.pi_pos; linarith))

local notation "τ" => (2 * Real.pi * Complex.I : ℂ)

private lemma tau_ne : τ ≠ 0 := by
  have := Real.pi_pos
  exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr this.ne'))
    Complex.I_ne_zero

/-- The branch of log close to the specified value, in units of one turn. -/
def offset (c u : ℂ) : ℂ := (c + Complex.log (u / Complex.exp c)) / τ

/-- Exponentiating the correction recovers the multiplier. -/
lemma q_offset (c : ℂ) {u : ℂ} (hu : u ≠ 0) : Puiseux.q (offset c u) = u := by
  rw [Puiseux.q, offset, mul_div_cancel₀ _ tau_ne, Complex.exp_add,
    Complex.exp_log (div_ne_zero hu (Complex.exp_ne_zero _)), mul_div_cancel₀ _ (Complex.exp_ne_zero _)]

/-- The prescribed value is retained exactly. -/
lemma offset_at (c : ℂ) : offset c (Complex.exp c) = c / τ := by
  rw [offset, div_self (Complex.exp_ne_zero _), Complex.log_one, add_zero]

/-- This branch is continuous on the translated slit plane. -/
lemma offset_cont (c : ℂ) {u : ℂ} (hu : u / Complex.exp c ∈ Complex.slitPlane) :
    ContinuousAt (offset c) u :=
  (continuousAt_const.add ((continuousAt_id.div_const (Complex.exp c)).clog hu)).div_const _

variable {H U : Hall} {e : Edge H.A U.A} {x : H.Pt}
    (a : MarkedRay U e x.toRingHom)
    (w : I → ℂ) (c : ℂ)

/-- Correct the exact logarithm by the specified unit. -/
def rayLog (i : I) := a.ray.z i + offset c (w i)

/-- The marked lift is in the punctured open at every positive time. -/
lemma ray_ne {i : I} (hi : 0 < i) : a.ray.point i e.t ≠ 0 := by
  rw [a.loc i hi]
  let := e.loc.toAlgebra
  have := e.away
  exact ((IsLocalization.Away.algebraMap_isUnit (S := U.A) e.t).map (U.eval _)).ne_zero

/-- The ray begins on the boundary of the open. -/
lemma ray_zero : Tendsto (fun i => a.ray.point i e.t) (𝓝[>] 0) (𝓝 0) := by
  have h := (continuous_points.mp a.runs.cont e.t).continuousAt (x := 0)
  have z : a.ray.point 0 e.t = 0 := by
    rw [a.runs.start, RingHom.comp_apply, e.zero, map_zero]
  simpa only [z] using h.continuousWithinAt.tendsto (s := Ioi 0)

/-- The corrected logarithm has the right exponential on the final
interval, tends to the upper end and changes by a convergent offset. -/
theorem rayLog_properties (hw : Continuous w) (h0 : w 0 = Complex.exp c) :
    (∀ᶠ i in 𝓝[>] (0 : I), ContinuousAt (rayLog a w c) i ∧
      Puiseux.q (rayLog a w c i) = a.ray.point i e.t * w i) ∧
    Tendsto (rayLog a w c) (𝓝[>] 0) high ∧
    Tendsto (fun i => rayLog a w c i - a.ray.z i) (𝓝[>] 0) (𝓝 (c / τ)) := by
  have lim : Tendsto w (𝓝[>] 0) (𝓝 (Complex.exp c)) := h0 ▸ hw.continuousWithinAt.tendsto
  have h1 : Complex.exp c / Complex.exp c ∈ Complex.slitPlane := by
    rw [div_self (Complex.exp_ne_zero _)]
    exact Complex.one_mem_slitPlane
  have hl := (lim.div_const (Complex.exp c)).eventually (Complex.isOpen_slitPlane.mem_nhds h1)
  have prop : ∀ᶠ i in 𝓝[>] (0 : I), ContinuousAt (rayLog a w c) i ∧
      Puiseux.q (rayLog a w c i) = a.ray.point i e.t * w i := by
    filter_upwards [hl, self_mem_nhdsWithin, lim.eventually (isOpen_ne.mem_nhds
      (Complex.exp_ne_zero c))] with i hi pos nz
    refine ⟨(a.runs.arg.continuousAt ?_).add ((offset_cont c hi).comp hw.continuousAt), ?_⟩
    · exact (continuous_points.mp a.runs.cont e.t).continuousAt.eventually
        (isOpen_ne.mem_nhds (ray_ne a pos))
    rw [rayLog, Puiseux.q_add, q_offset c nz, a.runs.exp i (ray_ne a pos)]
  refine ⟨prop, high_of_q ?_, ?_⟩
  · simpa using ((ray_zero a).mul lim).congr' (prop.mono fun i hi => hi.2.symm)
  simpa [rayLog, Function.comp_def, offset_at] using (offset_cont c h1).tendsto.comp lim


/-- A marking of the cusp sector and the actual marking along an
arbitrary ray give the same periods up to a fixed rational matrix. -/
theorem change_on_ray (hw : Continuous w) (h0 : w 0 = Complex.exp c)
    (f : Pass U J) (V : Panel 2 J n) (sector : ℂ → J.Mark)
    (hs : ∀ᶠ z in high, ContinuousAt sector z)
    (loc : ∀ᶠ i in 𝓝[>] (0 : I), J.loc (f.lift (a.lift i)) =
      J.loc (sector (rayLog a w c i))) :
    ∃ B : GL n ℚ, ∀ᶠ i in 𝓝[>] (0 : I),
      (∃ e, V.shift (f.lift (a.lift i)) (sector (rayLog a w c i)) e = B) ∧
      (V.P (sector (rayLog a w c i))).val =
        B.val.map (algebraMap ℚ ℂ) * (V.P (f.lift (a.lift i))).val := by
  obtain ⟨h, hz, _⟩ := rayLog_properties a w c hw h0
  have hf : ∀ᶠ i in 𝓝[>] (0 : I), ContinuousAt (f.lift ∘ a.lift) i := by
    filter_upwards [self_mem_nhdsWithin] with i hi
    exact f.lift.continuous.continuousAt.comp (a.cont.continuousAt (isOpen_Ioi.mem_nhds hi))
  have hg : ∀ᶠ i in 𝓝[>] (0 : I), ContinuousAt (sector ∘ rayLog a w c) i := by
    filter_upwards [h, hz.eventually hs] with i hi se using se.comp hi.1
  obtain ⟨B, hb⟩ := final_shift V.toArithmeticSystem _ _ hf hg loc
  refine ⟨B, ?_⟩
  filter_upwards [hb] with i hB
  obtain ⟨e, rfl⟩ := hB
  exact ⟨⟨e, rfl⟩, congrArg Units.val (V.P_eq _ _ e)⟩

/-- The common winding cancels before taking the limit. -/
theorem difference (u : I → ℂ) (d : ℂ)
    (hw : Continuous w) (hu : Continuous u) (hw0 : w 0 = Complex.exp c)
    (hu0 : u 0 = Complex.exp d) :
    Tendsto (fun i => rayLog a u d i - rayLog a w c i) (𝓝[>] 0) (𝓝 ((d - c) / τ)) := by
  rw [sub_div]
  simpa only [sub_sub_sub_cancel_right] using
    (rayLog_properties a u d hu hu0).2.2.sub (rayLog_properties a w c hw hw0).2.2

end SectionConjecture.LogBound.CurveAnchor
