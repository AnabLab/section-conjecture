import SectionConjecture.LogBound.MovingGates.Vertical.Gate
import OAI.AlgebraicGeometry.ZilberPink.Transport.LocalStep.Poles

/-!
# Pole bounds for the moving endpoint of a marked path

The pole estimate uses the fixed complex fibre of the chart, keeping the whole
rectangular frame, as in trcal 289–312 and [M] 7313–7343, 8121–8227.
-/

namespace SectionConjecture.LogBound.MovingGates.Vertical

noncomputable section

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink.Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds MarkedCharts
open Jet Exterior Transit Filter LocalStep.EndpointData
open scoped Topology Matrix.Norms.L2Operator

variable {S : Bottom} {P : MarkedChart S} {k : Type} [CommRing k]
  {a : S.A →+* k}

private theorem belt_slide (b : Belt S.C P.F a) (x : b.S →+* k) (s : k) :
    (slide (S.C.map a) b.S x s).comp b.inc = slide S.C P.F (x.comp b.inc) s := by
  apply IsSlide.eq_slide
  constructor
  · intro t
    exact constant_slide _ _ _ _ _
  · intro r
    simp only [RingHom.comp_apply, b.base, slide_origin]
  · simp only [RingHom.comp_apply, b.coord_inc, slide_coord]

private def beltKit (b : Belt S.C P.F a) : Kit (S.C.map a) b.S :=
  P.frame.parts.map (fun x => [(1, b.inc x)])

private theorem step_belt (b : Belt S.C P.F a) (σ τ : qbar →+* k)
    {L : Type} [Fintype L] [DecidableEq L] (ρ : P.G → Equiv.Perm L)
    (D m : ℕ) (x y : b.S →+* k) :
    step σ ρ D m (x.comp b.inc) (y.comp b.inc) =
      Jet.step (S.C.map a) b.S (beltKit b) τ ρ x y true D m := by
  let s := y (coord (S.C.map a) b.S) - x (coord (S.C.map a) b.S)
  have hs : (y.comp b.inc) (coord S.C P.F) - (x.comp b.inc) (coord S.C P.F) = s := by
    simp only [RingHom.comp_apply, b.coord_inc, s]
  have he (z : b.S →+* k) (t : P.F.A) :
      cut S.C P.F σ (z.comp b.inc) s [(1, t)] =
        cut (S.C.map a) b.S τ z s [(1, b.inc t)] := by
    simp only [cut, price, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      RingHom.comp_apply, map_one, one_mul, add_zero]
    exact RingHom.congr_fun (belt_slide b z s).symm t
  unfold MovingGates.step Jet.step
  simp only [hs, ite_true]
  congr 1
  · ext i j : 1
    simp only [Diagonal.kit, beltKit, Parts.col, Parts.map, he]
    rfl
  · ext i j : 1
    simp only [Diagonal.kit, beltKit, Parts.row, Parts.map, he]
    rfl

/-- On a fixed complex fibre, a normalized step between markings whose coordinates are
mild at scale `2*t` has logarithmic growth at most `(W + 100*C₁*D)*t`. The constant
is chosen before the labels and modes ([M] 7313–7343). -/
theorem exists_step_norm_le (P : MarkedChart S) (base : S.A →+* ℂ)
    (C₁ : ℕ) (hC₁ : 0 < C₁) :
    ∃ W : ℕ, ∀ᶠ t : ℝ in atTop,
      ∀ {L : Type} [Fintype L] [DecidableEq L] (σ : qbar →+* ℂ)
        (ρ : P.G →* Equiv.Perm L) (D : ℕ) (x y : P.F.A →+* ℂ),
        x.comp (origin S.C P.F) = base → y.comp (origin S.C P.F) = base →
        Mild (S.C.map base) (2 * t) (x (coord S.C P.F)) →
        Mild (S.C.map base) (2 * t) (y (coord S.C P.F)) →
        ‖step σ ρ D (C₁ * D) x y‖ ≤ Real.exp ((W + 100 * C₁ * D : ℕ) * t) := by
  obtain ⟨b⟩ := belt_exists S.C P.F base
  obtain ⟨N, hN⟩ := rates (beltKit b)
  have hscale : Tendsto (fun t : ℝ => 2 * (2 * t)) atTop atTop :=
    (tendsto_id.const_mul_atTop (by norm_num)).const_mul_atTop (by norm_num)
  refine ⟨8 * N, ?_⟩
  filter_upwards [hscale.eventually hN, eventually_ge_atTop (1 : ℝ)] with t hrate ht
  intro L _ _ σ ρ D x y hx hy mx my
  obtain ⟨p, hp, rfl⟩ := b.through (RingHom.id ℂ) x (RingHom.congr_fun hx)
  obtain ⟨q, hq, rfl⟩ := b.through (RingHom.id ℂ) y (RingHom.congr_fun hy)
  let p' : Dot b.S := ⟨p, RingHom.congr_fun hp⟩
  let q' : Dot b.S := ⟨q, RingHom.congr_fun hq⟩
  rw [step_belt b σ qbar.subtype]
  simp only [RingHom.comp_apply, b.coord_inc] at mx my
  refine (rates_gate (by linarith : 1 ≤ 2 * t) p' q' mx my hrate ρ D (C₁ * D)).trans
    (Real.exp_le_exp.mpr ?_)
  push_cast
  have hD : (D : ℝ) ≤ C₁ * D := by
    exact_mod_cast Nat.le_mul_of_pos_left D hC₁
  calc
    _ ≤ 2 * (N * (2 * (2 * t))) + (C₁ * D + C₁ * D) * (50 * t) := by
      gcongr
      linarith
    _ = _ := by ring

private theorem mild_fixed (base : S.A →+* ℂ) (x : P.F.A →+* ℂ)
    (hx : x.comp (origin S.C P.F) = base) :
    ∀ᶠ t : ℝ in atTop, Mild (S.C.map base) (2 * t) (x (coord S.C P.F)) := by
  have hclear (i : ℂ) (hi : i ∈ (S.C.map base).holes) :
      x (coord S.C P.F) ≠ i := by
    obtain ⟨j, hj, rfl⟩ := S.C.mem_map_iff.mp hi
    have hj' := ((S.C.w_clear j hj).map (algebraMap S.C.B P.F)).map x
    rw [map_sub, map_sub] at hj'
    change IsUnit (x (coord S.C P.F) - (x.comp (origin S.C P.F)) j) at hj'
    rw [hx] at hj'
    exact sub_ne_zero.mp hj'.ne_zero
  have hrise : Tendsto (fun t : ℝ => 2 * t) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  have hsmall : Tendsto (fun t : ℝ => Real.exp (-(2 * t))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp hrise
  have hd := eventually_all.mpr fun i : ↥(S.C.map base).holes =>
    hsmall.eventually (gt_mem_nhds (dist_pos.mpr (hclear i i.prop)))
  filter_upwards [hrise.eventually (eventually_ge_atTop ‖x (coord S.C P.F)‖), hd]
    with t ht he
  exact ⟨ht.trans (by linarith [Real.add_one_le_exp (2*t)]),
    fun i hi => (he ⟨i, hi⟩).le⟩

private theorem clean_of_norm_exp {X : Type} [Fintype X] [DecidableEq X]
    {u : ℂ} {f : ℂ → Matrix X X ℂ} {m : ℕ}
    (h : ∀ᶠ z in 𝓝[≠] u, ‖f z‖ ≤ Real.exp ((m : ℝ) * t u z)) :
    Clean u (m + 1) f := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ (dz u)
  filter_upwards [h, eventually_mem_nhdsWithin] with z hz hne
  have hp : 0 < dist z u := dist_pos.mpr hne
  rw [norm_smul, norm_pow, ← dist_eq_norm]
  calc
    _ ≤ dist z u ^ (m+1) * Real.exp ((m : ℝ) * t u z) := by gcongr
    _ = dist z u := by
      rw [Real.exp_nat_mul, t, Real.exp_neg, Real.exp_log hp, pow_succ', mul_assoc,
        inv_pow, mul_inv_cancel₀ (by positivity), mul_one]

/-- The two moving ends of a marked path have a common affine pole cost on the
inverse disk. The intervening fixed path and the sheet chosen at each point do
not affect the cost (trcal 289–312 and [M] 7313–7343, 8121–8227). -/
theorem exists_ends_poles (P : MarkedChart S) (base : S.A →+* ℂ)
    (C₁ : ℕ) (hC₁ : 0 < C₁) :
    ∃ W : ℕ, ∀ {M E : Type} [Fintype M] [Fintype E] [DecidableEq M] [DecidableEq E]
      (σ : qbar →+* ℂ) (ρ : P.G →* Equiv.Perm (M × E)) (D : ℕ) {n : ℕ}
      (v : Fin (n + 1) → P.F.A →+* ℂ) (B : BlaschkeData) (c : ℂ),
      (∀ i, (v i).comp (origin S.C P.F) = base) →
      (∀ u ∈ B.holes, ∀ᶠ z in 𝓝[≠] u, z ∈ B.field) →
      (∀ u ∈ B.holes, ∀ᶠ z in 𝓝[≠] u, Mild (S.C.map base) (2 * t u z) (c + B.cp / z)) →
      ∀ (y : ℂ → P.F.A →+* ℂ),
      (∀ z ∈ B.field, (y z).comp (origin S.C P.F) = base ∧
        y z (coord S.C P.F) = c + B.cp / z) →
      ∀ u ∈ B.holes, ∀ b,
        Clean u (100 * C₁ * D + W) (fun z => enterStep σ ρ D (C₁ * D) v b (y z)) ∧
        Clean u (100 * C₁ * D + W) (fun z => leaveStep σ ρ D (C₁ * D) v b (y z)) := by
  obtain ⟨W, hW⟩ := exists_step_norm_le P base C₁ hC₁
  refine ⟨W + 1, ?_⟩
  intro M E _ _ _ _ σ ρ D n v B c hv hf hm y hy u hu b
  let p := if b then v (Fin.last n) else v 0
  let q := if b then v 0 else v (Fin.last n)
  have hp : p.comp (origin S.C P.F) = base := by unfold p; split <;> apply hv
  have hq : q.comp (origin S.C P.F) = base := by unfold q; split <;> apply hv
  rw [← Nat.add_assoc, add_comm (100 * C₁ * D) W]
  constructor <;> apply clean_of_norm_exp
  · filter_upwards [(rise u).eventually hW, hf u hu, hm u hu,
      (rise u).eventually (mild_fixed base p hp)] with z hz hfz hmz hmp
    exact hz σ ρ D (y z) p (hy z hfz).1 hp ((hy z hfz).2.symm ▸ hmz) hmp
  · filter_upwards [(rise u).eventually hW, hf u hu, hm u hu,
      (rise u).eventually (mild_fixed base q hq)] with z hz hfz hmz hmq
    exact hz σ ρ D q (y z) hq (hy z hfz).1 hmq ((hy z hfz).2.symm ▸ hmz)

end
end SectionConjecture.LogBound.MovingGates.Vertical
