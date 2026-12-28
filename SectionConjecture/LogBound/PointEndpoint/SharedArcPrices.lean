import SectionConjecture.LogBound.PointArc.Specialize
import SectionConjecture.LogBound.PointEndpoint.EndpointArchRead

/-!
# Prices for the two blocks of a single held arc sample

Trperiod 981–1013. The designated equations use the same time as the
ordinary coordinates. Charge the positive degrees of both blocks at
the rate of the original chart and use one radius on each free slot.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds MarkedCharts
open LocalSplitting Receiver MovingGates TraceCharts
open scoped Classical

/-- At the unit centre the cost is independent of the root order. -/
theorem PointArc.charge_at_one {K : Type} [Field K] (x : ℕ → K) (n : ℕ)
    (ι : K →+* ℂ) (N : ℕ) (hx : x 0 = 1) :
    PointArc.charge x n none ι N = 10 + Real.log ((n : ℝ) + 2) := by
  rw [PointArc.charge, if_pos rfl, PointArc.loss, wild_none, hx, inv_one, map_one, norm_one,
    Real.log_one, add_zero, mul_one, max_eq_right (by norm_num : (0 : ℝ) ≤ 10)]

namespace PointEndpoint.Chart

open MovingGates.Radial MovingGates.Radial.Ground

variable {k R I J K T : Type} [CommRing k] [CommRing R] [Algebra (MvPolynomial I k) R]
    [Fintype J] [Field K] {q : R →+* qbar}
    {d : Axes J} {E : IntermediateField ℚ qbar} {φ : K →+* qbar} {N : ℕ} {e : J → ℕ+}
    {F V D₀ : Type} [Field F] {ψ : F →+* qbar}
    {v : Emb qbar} {p : Nat.Primes} {b : ℕ} {U : Rule ψ v p b}
    [Fintype D₀] {a : ℕ} {H L : ℝ} {w : V → ℕ} {c : ℕ}
    {P : Ground.Chart ψ V D₀ a H L} {y : D₀ → Small ψ v U.t b}
    {A X Y Z : Type} [Fintype A] [Fintype X] [Fintype Y] {hE : ∀ x, ψ x ∈ E}
    {eA : A → ℕ+} {t : A} {r : X → A} {n : ℕ} {slot : X → V}
    {δ : Y → J} {hd : ∀ i, δ i ∈ d.free} {η : I → Option (X ⊕ Y)}

set_option maxHeartbeats 400000 in
/-- A single vector of prices works for the transported inverse and every
ordinary coordinate. The ordinary addresses may include more errors than
the designated arguments of the inverse. -/
theorem shared_arc_prices (l : Receiver.Lift k q η) (entry : T → R)
    (D : Receiver.Control l.map entry) (τ : qbar →+* ℂ) (χ : qbar →+* qbar)
    (B : PointEndpoint.Chart T φ
      ((Axes.arc U w c P y E eA e t r n slot δ hE hd).transport χ).subst N)
    (hf : ∀ x, B.f x = l.series (entry x)) (hL : 0 ≤ L)
    (ν : F →+* K) (ordinary : Z → V) (addr : Z → A)
    (agree : ((Emb.ofCompleted none τ).cHom.comp φ).comp ν = (τ.comp χ).comp ψ) {S : ℝ}
    (hb : ∀ x, archRate p c (U.rate D₀ L) +
      (liftSlope l entry D τ N x + Real.log ((n : ℝ) + 2)) ≤ S)
    (ho : ∀ j, archRate p c (U.rate D₀ L) +
      PointArc.charge (PointArc.coefficients ν (U.arc w c P y) (ordinary j)) n none
        ((Emb.ofCompleted none τ).cHom.comp φ) N ≤ S)
    (W : A ⊕ J → ℝ) (θ : A ⊕ J → Circle) (σ κ : ℂ)
    (ht : S < W (.inl t)) (hr : ∀ i, S < W (.inl (r i)))
    (hδ : ∀ i, S < W (.inr (δ i))) (herr : ∀ j, S < W (.inl (addr j))) :
    let z := holdSample (d.right A) σ κ (tint (Sum.elim eA e) W θ)
    ∃ g : A ⊕ J → ℝ, B.Prices (Emb.ofCompleted none τ) (Sum.elim eA e) g ∧
      (∀ i, ‖z i‖ < rad (Sum.elim eA e) g i) ∧
      ∀ j, PointArc.Priced (PointArc.coefficients ν (U.arc w c P y) (ordinary j))
        Function.Embedding.inl t (addr j) n none ((Emb.ofCompleted none τ).cHom.comp φ) N g := by
  intro z
  obtain ⟨g, _, strict, _, _, onSlots⟩ :=
    held_arch_slopes (d.right A) (Sum.elim eA e) W θ σ κ S
  have eqₜ := (onSlots _ (d.inl_free t) ht).1
  have eqᵣ (i) := (onSlots _ (d.inl_free (r i)) (hr i)).1
  have eqδ (i) := (onSlots _ (d.inr_free _ (hd i)) (hδ i)).1
  have ha : 0 ≤ archRate p c (U.rate D₀ L) := by
    have := U.rate_nonneg D₀ hL
    unfold archRate
    positivity
  have hn : 0 ≤ Real.log ((n : ℝ) + 2) :=
    Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
  have price := transported_arc_arch_prices entry τ l D χ B hf hL (g := g)
    (fun j => (hb j).trans_eq eqₜ.symm)
    (fun j i => by rw [eqᵣ i]; linarith only [hb j, ha])
    (fun j i => by rw [eqδ i]; linarith only [hb j, ha, hn])
  refine ⟨g, price, strict, fun j => ?_⟩
  have eq := (onSlots _ (d.inl_free (addr j)) (herr j)).1
  refine PointArc.priced_of_geometric _ Function.Embedding.inl t (addr j) n
    (((le_add_of_nonneg_left ha).trans (ho j)).trans_eq eq.symm)
    ((ho j).trans_eq eqₜ.symm) ?_
  intro m hm _
  have bound := increment_arch U w c P y hL (τ.comp χ) (ordinary j) m hm
  rw [Rule.increment, map_sub, PowerSeries.coeff_C_of_ne_zero hm.ne', sub_zero] at bound
  have eval (a : F) : ((Emb.ofCompleted none τ).cHom.comp φ) (ν a) = (τ.comp χ) (ψ a) :=
    RingHom.congr_fun agree a
  rw [PointArc.coefficients, eval]
  exact bound

end PointEndpoint.Chart
end SectionConjecture.LogBound
