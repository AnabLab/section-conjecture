import SectionConjecture.LogBound.PointEndpoint.EndpointArchPrice
import SectionConjecture.LogBound.PointRoots.PointDisplacement

/-!
# The actual chart readings on the deep circles

The common lift is compared with its closed point. For the arc lift the
second evaluation has the same time and every other argument zero.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PointEndpoint

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds MarkedCharts
open LocalSplitting Receiver MovingGates TraceCharts
open scoped Classical

variable {J : Type} [Fintype J]

/-- Charge the prescribed amount only on those free slots with enough
room. The remaining radii can be chosen after fixing the two held values. -/
theorem held_arch_slopes (d : Axes J) (e : J → ℕ+) (W : J → ℝ)
    (θ : J → Circle) (σ κ : ℂ) (B : ℝ) :
    ∃ g h : J → ℝ,
      (∀ j, ‖holdSample d σ κ (tint e W θ) j‖ < rad e g j) ∧
      (∀ j, ‖holdSample d σ κ (tint e W θ) j‖ ≤ rad e h j) ∧
      (∀ j, g j ≤ h j) ∧
      ∀ j ∈ d.free, B < W j → g j = B ∧ h j = W j := by
  let z := holdSample d σ κ (tint e W θ)
  let g : J → ℝ := fun j => if j ∈ d.free ∧ B < W j then B
    else -Real.log (‖z j‖ + 1) * (e j : ℕ)
  have strict (j) : ‖z j‖ < rad e g j := by
    have he : 0 < ((e j : ℕ) : ℝ) := by positivity
    by_cases hj : j ∈ d.free ∧ B < W j
    · unfold z
      rw [holdSample_free _ _ _ _ _ hj.1, norm_tint, rad, rad, show g j = B from ite_eq_left hj,
        Real.exp_lt_exp, neg_lt_neg_iff, div_lt_div_iff_of_pos_right he]
      exact hj.2
    · rw [rad, show g j = _ from ite_eq_right hj, mul_div_cancel_right₀ _ he.ne', neg_neg,
        Real.exp_log (by positivity)]
      exact lt_add_one _
  obtain ⟨h, room, free, le⟩ := held_depths d e g W θ σ κ strict
  exact ⟨g, h, strict, room, le, fun j hj hw => ⟨ite_eq_left ⟨hj, hw⟩, free j hj⟩⟩

namespace Chart

variable {k R I Z K T : Type} [CommRing k] [CommRing R] [Algebra (MvPolynomial I k) R]
    [Fintype Z] [Field K] {q : R →+* qbar} {η : I → Option Z}
    {d : Axes J} {E : IntermediateField ℚ qbar} {φ : K →+* qbar} {N : ℕ}
    {e : J → ℕ+} {M C : ℝ}

-- Lift.read chooses its equality tests before specializing to sums.
private def liftMotion {s : MovingGates.Subst Z J qbar} (D : PointEndpoint.Chart T φ s N)
    (x : T) : Puiseux J K := D.motion x

private theorem motion_eq_liftMotion {s : MovingGates.Subst Z J qbar}
    (D : PointEndpoint.Chart T φ s N) (x : T) [dZ : DecidableEq Z] [dJ : DecidableEq J] :
    D.motion x = liftMotion D x := by
  have hZ : dZ = Classical.typeDecidableEq Z := Subsingleton.elim _ _
  have hJ : dJ = Classical.typeDecidableEq J := Subsingleton.elim _ _
  subst dZ
  subst dJ
  rfl

section Read

variable (l : Receiver.Lift k q η) (u : Axes.Inputs d E Z) (entry : T → R)
    {D : PointEndpoint.Chart T φ u.subst N} (hf : ∀ x, D.f x = l.series (entry x))
    (τ : qbar →+* ℂ) {g h : J → ℝ} {z : J → ℂ}
    (price : D.Prices (Emb.ofCompleted none τ) e g)
    (strict : ∀ j, ‖z j‖ < rad e g j) (room : ∀ j, ‖z j‖ ≤ rad e h j)

include hf price strict room in
theorem read_sub_centre_le (x : T) (hx : ‖τ (q (entry x))‖ ≤ Real.exp M)
    (gain : ∀ i ∈ (D.motion x).support, C + M + depth e g i ≤ depth e h i) :
    ‖eval τ z (l.read u (entry x)) - τ (q (entry x))‖ ≤ Real.exp (-C) := by
  have he : ((Emb.ofCompleted none τ).cHom.comp φ) (D.P x ^ N) = τ (q (entry x)) := by
    rw [RingHom.comp_apply, Emb.cHom_ofCompleted, lift_power (A := D) l u entry hf]
  rw [← lift_value (A := D) l u entry hf τ price strict, ← he]
  have hP : ‖((Emb.ofCompleted none τ).cHom.comp φ) (D.P x ^ N)‖ ≤ Real.exp M := by
    rw [he]
    exact hx
  exact (sample price strict).value_sub_centre_le x hP room gain

include hf price strict room in
theorem read_sub_time_le (x : T) (hx : ‖τ (q (entry x))‖ ≤ Real.exp M)
    (time : J) (z₀ : J → ℂ) (same : z₀ time = z time) (clear : ∀ j, j ≠ time → z₀ j = 0)
    (gain : ∀ i ∈ (D.motion x).support, (∃ j, j ≠ time ∧ i j ≠ 0) →
      C + M + depth e g i ≤ depth e h i) :
    ‖eval τ z (l.read u (entry x)) - eval τ z₀ (l.read u (entry x))‖ ≤ Real.exp (-C) := by
  have strict₀ (j) : ‖z₀ j‖ < rad e g j := by
    by_cases hj : j = time
    · rw [hj, same]; exact strict time
    · rw [clear j hj, norm_zero]; exact rad_pos ..
  have hP : ‖((Emb.ofCompleted none τ).cHom.comp φ) (D.P x ^ N)‖ ≤ Real.exp M := by
    rw [RingHom.comp_apply, Emb.cHom_ofCompleted, lift_power (A := D) l u entry hf]
    exact hx
  rw [← lift_value (A := D) l u entry hf τ price strict,
    ← lift_value (A := D) l u entry hf τ price strict₀]
  exact (sample price strict).value_sub_arc_le x hP room time same clear gain

end Read

set_option maxHeartbeats 400000 in
theorem common_read_le (l : Receiver.Lift k q η) (entry : T → R)
    (D : Receiver.Control l.map entry) (τ : qbar →+* ℂ)
    {δ : Z → J} {hd : ∀ j, δ j ∈ d.free}
    (A : PointEndpoint.Chart T φ (Axes.common E e δ hd).subst N)
    (hf : ∀ x, A.f x = l.series (entry x)) {B : ℝ}
    (hb : ∀ x, liftSlope l entry D τ N x ≤ B)
    (W : J → ℝ) (θ : J → Circle) (σ κ : ℂ) (hc : 0 < C + M)
    (hδ : ∀ j, C + M + B ≤ W (δ j)) (x : T) (hx : ‖τ (q (entry x))‖ ≤ Real.exp M) :
    ‖eval τ (holdSample d σ κ (tint e W θ)) (l.read (Axes.common E e δ hd) (entry x)) -
      τ (q (entry x))‖ ≤ Real.exp (-C) := by
  obtain ⟨g, h, strict, room, _, onSlots⟩ := held_arch_slopes d e W θ σ κ B
  have eq (j) := onSlots _ (hd j) (by linarith only [hc, hδ j])
  have price := common_arch_prices l entry D τ A hf (g := g)
    (fun x j => (hb x).trans_eq (eq j).1.symm)
  refine read_sub_centre_le (D := A) l (Axes.common E e δ hd) entry hf τ price strict room x hx
    (common_gain A hc.le ?_ x)
  intro j
  rw [(eq j).1, (eq j).2]
  exact hδ j

open MovingGates.Radial MovingGates.Radial.Ground

variable {F V D₀ : Type} [Field F] {ψ : F →+* qbar}
    {v : Emb qbar} {p : Nat.Primes} {b : ℕ} {U : Rule ψ v p b}
    [Fintype D₀] {a : ℕ} {H L : ℝ} {w : V → ℕ} {c : ℕ}
    {P : Ground.Chart ψ V D₀ a H L} {y : D₀ → Small ψ v U.t b}
    {A X Y : Type} [Fintype A] [Fintype X] [Fintype Y] {hE : ∀ x, ψ x ∈ E}
    {eA : A → ℕ+} {t : A} {r : X → A} {n : ℕ} {slot : X → V}
    {δ : Y → J} {hd : ∀ i, δ i ∈ d.free} {η' : I → Option (X ⊕ Y)}

set_option maxHeartbeats 400000 in
theorem transported_arc_read_le (l : Receiver.Lift k q η') (entry : T → R)
    (D : Receiver.Control l.map entry) (τ : qbar →+* ℂ) (χ : qbar →+* qbar)
    (B : PointEndpoint.Chart T φ
      ((Axes.arc U w c P y E eA e t r n slot δ hE hd).transport χ).subst N)
    (hf : ∀ x, B.f x = l.series (entry x)) (hL : 0 ≤ L) {S : ℝ}
    (hb : ∀ x, archRate p c (U.rate D₀ L) +
      (liftSlope l entry D τ N x + Real.log ((n : ℝ) + 2)) ≤ S)
    (W : A ⊕ J → ℝ) (θ : A ⊕ J → Circle) (σ κ : ℂ) (hc : 0 < C + M)
    (ht : S < W (.inl t)) (hr : ∀ i, C + M + S ≤ W (.inl (r i)))
    (hδ : ∀ i, C + M + S ≤ W (.inr (δ i))) (x : T) (hx : ‖τ (q (entry x))‖ ≤ Real.exp M)
    (z₀ : A ⊕ J → ℂ)
    (same : z₀ (.inl t) = tint (Sum.elim eA e) W θ (.inl t))
    (clear : ∀ j, j ≠ Sum.inl t → z₀ j = 0) :
    let u := (Axes.arc U w c P y E eA e t r n slot δ hE hd).transport χ
    let z := holdSample (d.right A) σ κ (tint (Sum.elim eA e) W θ)
    ‖eval τ z (l.read u (entry x)) - eval τ z₀ (l.read u (entry x))‖ ≤ Real.exp (-C) := by
  intro u z
  obtain ⟨g, h, strict, room, le, onSlots⟩ :=
    held_arch_slopes (d.right A) (Sum.elim eA e) W θ σ κ S
  have eqₜ := onSlots _ (d.inl_free t) ht
  have eqᵣ (i) := onSlots _ (d.inl_free (r i)) (by linarith only [hc, hr i])
  have eqδ (i) := onSlots _ (d.inr_free _ (hd i)) (by linarith only [hc, hδ i])
  have ha : 0 ≤ archRate p c (U.rate D₀ L) := by
    have := U.rate_nonneg D₀ hL
    unfold archRate
    positivity
  have hn : 0 ≤ Real.log ((n : ℝ) + 2) :=
    Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
  have price := transported_arc_arch_prices entry τ l D χ B hf hL (g := g)
    (fun j => (hb j).trans_eq eqₜ.1.symm)
    (fun j i => by rw [(eqᵣ i).1]; linarith only [hb j, ha])
    (fun j i => by rw [(eqδ i).1]; linarith only [hb j, ha, hn])
  have same' : z₀ (.inl t) = z (.inl t) :=
    same.trans (holdSample_free _ _ _ _ _ (d.inl_free t)).symm
  refine read_sub_time_le (D := B) l u entry hf τ price strict room x hx (.inl t) z₀ same' clear ?_
  intro m hm touched
  refine transported_arc_gain χ B (g := g) (h := h) hc.le (le _) ?_ ?_ x m ?_ touched
  · intro i
    rw [(eqᵣ i).1, (eqᵣ i).2]
    exact hr i
  · intro i
    rw [(eqδ i).1, (eqδ i).2]
    exact hδ i
  · rw [motion_eq_liftMotion B x]
    exact hm

end Chart
end SectionConjecture.LogBound.PointEndpoint
