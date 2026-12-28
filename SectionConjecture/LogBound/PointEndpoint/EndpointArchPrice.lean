import SectionConjecture.LogBound.PointEndpoint.EndpointSample
import SectionConjecture.LogBound.PointEndpoint.TransportedDepth

/-!
# Prices of the two endpoint lifts at infinity

Use the same Taylor lift as in the endpoint comparison. On the common
chart only the independent arguments are charged. On the other chart
the time polynomial is first transported to the observed embedding.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PointEndpoint.Chart

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds MarkedCharts
open LocalSplitting Receiver MovingGates TraceCharts
open CompositeHeights (Airy)
open scoped Classical

variable {k R I Z J K T : Type} [CommRing k] [CommRing R] [Algebra (MvPolynomial I k) R]
    [Fintype Z] [Fintype J] [Field K] {q : R →+* qbar} {η : I → Option Z}
    {d : Axes J} {E : IntermediateField ℚ qbar} {φ : K →+* qbar} {N : ℕ}
    (l : Receiver.Lift k q η) (entry : T → R) (D : Receiver.Control l.map entry)
    (τ : qbar →+* ℂ)

def liftSlope (N : ℕ) (x : T) : ℝ :=
  let v := Emb.ofCompleted none τ
  displacementSlope Z v (D.slope v) (discount v N (q (entry x)))

theorem liftSlope_nonneg (N : ℕ) (x : T) : 0 ≤ liftSlope l entry D τ N x :=
  displacementSlope_nonneg _ (D.slope.nonneg _) (le_max_left _ _)

private def charge (a : qbar) : Airy qbar :=
  ⟨fun v => fee v a, fun v => toll v a, (budget_toll a).light⟩

/-- Once the lift and the entries are fixed, one bound works for every
embedding and all root orders. It also bounds the centre multiplier in
the estimate for the unnormalized endpoint. -/
theorem liftSlope_uniform [Finite T] :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (τ : qbar →+* ℂ) (N : ℕ) (x : T),
      liftSlope l entry D τ N x ≤ B ∧ ‖τ (q (entry x))‖ ≤ Real.exp B := by
  letI := Fintype.ofFinite T
  let pair (x : T) := charge (q (entry x)) + charge ((q (entry x))⁻¹)
  let F := Airy.joint Finset.univ pair
  obtain ⟨u, hu, _, hs⟩ := D.slope.envelope
  obtain ⟨v, hv, _, ht⟩ := F.envelope
  let G := geo (fun _ : Z => 1) (fun _ => 1)
  have hg : 0 ≤ G := geo_nonneg _ (fun _ => one_pos)
  have hu' := hu none
  have hv' := hv none
  refine ⟨u none + 1 + (G + (10 + v none)), by positivity, ?_⟩
  intro τ N x
  let o := Emb.ofCompleted none τ
  let a := q (entry x)
  have hf : fee o a + fee o (a⁻¹) ≤ v none :=
    (Airy.le_joint Finset.univ pair o (Finset.mem_univ x)).trans (ht o)
  have hs' : D.slope o ≤ u none := hs o
  have hp : fee o a ≤ v none := (le_add_of_nonneg_right (toll o (a⁻¹))).trans hf
  have hi : fee o (a⁻¹) ≤ v none := (le_add_of_nonneg_left (toll o a)).trans hf
  constructor
  · have hlog : Real.log ‖o.cHom a⁻¹‖ ≤ v none := by
      by_cases hz : ‖o.cHom a⁻¹‖ = 0
      · rwa [hz, Real.log_zero]
      exact ((Real.log_le_iff_le_exp (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))).mpr
        (toll_value o (a⁻¹))).trans hi
    have hl : discount o N a ≤ 10 + v none := by
      change max 0 (10 * 1 + Real.log ‖o.cHom a⁻¹‖) ≤ _
      exact max_le (by positivity) (by linarith only [hlog])
    change D.slope o + 1 + (G + discount o N a) ≤ _
    exact add_le_add (add_le_add hs' le_rfl) (add_le_add le_rfl hl)
  · have hc := toll_value o a
    unfold o at hc
    rw [Emb.cHom_ofCompleted] at hc
    exact hc.trans (Real.exp_le_exp.mpr (by linarith only [hp, hg, hu']))

private theorem power_price {e : J → ℕ+} {g : J → ℝ} (j : J) {B : ℝ}
    (hj : B ≤ g j) : Bill e none τ g 0 (-B) (Axes.power e j) := by
  have h := MovingGates.Subst.bill_powered_coordinate (e' := e) (v := none)
    (σ := τ) (h := g) (C := -B) (Function.Embedding.refl J) j
    (by change 0 ≤ -B + g j; linarith only [hj])
  rw [rename_refl] at h
  exact h

variable {e : J → ℕ+}

theorem common_arch_prices {δ : Z → J} {hd : ∀ i, δ i ∈ d.free}
    (A : PointEndpoint.Chart T φ (Axes.common E e δ hd).subst N)
    (hf : ∀ x, A.f x = l.series (entry x)) {g : J → ℝ}
    (hδ : ∀ x j, liftSlope l entry D τ N x ≤ g (δ j)) :
    A.Prices (Emb.ofCompleted none τ) e g := by
  refine lift_prices (A := A) l (Axes.common E e δ hd) entry hf D _ ?_
  intro x j
  rw [Emb.cHom_ofCompleted]
  exact power_price τ (δ j) (hδ x j)

private theorem corrected_price (χ : qbar →+* qbar) {g : J → ℝ} (t r : J)
    (n : ℕ) (a : ℕ → qbar) {B C : ℝ} (hB : 0 ≤ B) (ha : a 0 = 0)
    (hc : ∀ m : ℕ, 0 < m → ‖(τ.comp χ) (a m)‖ ≤ Real.exp (C * m))
    (hr : B + Real.log ((n : ℝ) + 2) ≤ g r)
    (ht : C + (B + Real.log ((n : ℝ) + 2)) ≤ g t) :
    Bill e none τ g 0 (-B) (up χ (Axes.corrected e t r n a)) := by
  have h := MovingGates.Subst.bill_powered_arc_pay (e' := e) (v := none) (σ := τ)
    (h := g) (Function.Embedding.refl J) t r n (fun m => χ (a m)) hB
    (by rw [ha, map_zero]) (by simpa using hr)
    (.inr ⟨C, by simpa using ht, fun m hm _ => hc m hm⟩)
  rw [rename_refl] at h
  rw [Axes.corrected, up_sew]
  simp only [map_add, map_sum, map_mul, map_pow, MvPowerSeries.map_X, MvPowerSeries.map_C] at h ⊢
  exact h

open MovingGates.Radial MovingGates.Radial.Ground

variable {F V D₀ : Type} [Field F] {ψ : F →+* qbar}
    {v : Emb qbar} {p : Nat.Primes} {b : ℕ} {U : Rule ψ v p b}
    [Fintype D₀] {a : ℕ} {H L : ℝ} {w : V → ℕ} {c : ℕ}
    {P : Ground.Chart ψ V D₀ a H L} {y : D₀ → Small ψ v U.t b}
    {A X Y : Type} [Fintype A] [Fintype X] [Fintype Y] {hE : ∀ x, ψ x ∈ E}
    {eA : A → ℕ+} {t : A} {r : X → A} {n : ℕ} {slot : X → V}
    {δ : Y → J} {hd : ∀ i, δ i ∈ d.free} {η' : I → Option (X ⊕ Y)}

set_option maxHeartbeats 400000 in
theorem transported_arc_arch_prices (l' : Receiver.Lift k q η')
    (D' : Receiver.Control l'.map entry) (χ : qbar →+* qbar)
    (B : PointEndpoint.Chart T φ
      ((Axes.arc U w c P y E eA e t r n slot δ hE hd).transport χ).subst N)
    (hf : ∀ x, B.f x = l'.series (entry x)) (hL : 0 ≤ L) {g : A ⊕ J → ℝ}
    (ht : ∀ x, archRate p c (U.rate D₀ L) +
      (liftSlope l' entry D' τ N x + Real.log ((n : ℝ) + 2)) ≤ g (.inl t))
    (hr : ∀ x i, liftSlope l' entry D' τ N x + Real.log ((n : ℝ) + 2) ≤ g (.inl (r i)))
    (hδ : ∀ x i, liftSlope l' entry D' τ N x ≤ g (.inr (δ i))) :
    B.Prices (Emb.ofCompleted none τ) (Sum.elim eA e) g := by
  let u := Axes.arc U w c P y E eA e t r n slot δ hE hd
  refine lift_prices (A := B) l' (u.transport χ) entry hf D' _ ?_
  rintro x (j | j) <;> rw [Emb.cHom_ofCompleted]
  · change Bill (Sum.elim eA e) none τ g 0 (-(liftSlope l' entry D' τ N x))
      (up χ (Axes.corrected (Sum.elim eA e) (.inl t) (.inl (r j)) n
        (U.increment w c P y (slot j))))
    exact corrected_price (e := Sum.elim eA e) (g := g) (B := liftSlope l' entry D' τ N x)
      (C := archRate p c (U.rate D₀ L)) τ χ (.inl t) (.inl (r j)) n (U.increment w c P y (slot j))
      (liftSlope_nonneg l' entry D' τ N x) (U.increment_zero w c P y (slot j))
      (increment_arch U w c P y hL (τ.comp χ) (slot j)) (hr x j) (ht x)
  · change Bill (Sum.elim eA e) none τ g 0 _
      (up χ (Axes.power (Sum.elim eA e) (.inr (δ j))))
    rw [Axes.power, up_sew, map_pow, MvPowerSeries.map_X]
    exact power_price (e := Sum.elim eA e) τ (.inr (δ j)) (hδ x j)

end SectionConjecture.LogBound.PointEndpoint.Chart
