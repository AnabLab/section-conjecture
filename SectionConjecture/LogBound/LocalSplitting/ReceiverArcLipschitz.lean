import SectionConjecture.LogBound.LocalSplitting.ReceiverLipschitz
import SectionConjecture.LogBound.TraceCharts.ArcTail
import SectionConjecture.LogBound.TraceCharts.TransportReading

/-!
# Time-only evaluation of the transported arc lift

At the comparison point every independent displacement is zero.
Only the tail of the designated time polynomials enters the estimate.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.LocalSplitting

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds MarkedCharts
open MovingGates Specialize TraceCharts
open Real (exp)
open scoped Classical

variable {J : Type} [Fintype J] {E₀ : IntermediateField ℚ qbar} {d : Axes J}

theorem Within.transport_arch {Z : Type} (ι : qbar →+* ℂ) (χ : qbar →+* qbar)
    {z : J → ℂ} {R : ℝ} {u : Axes.Inputs d E₀ Z}
    (h : Within (Emb.ofCompleted none (ι.comp χ)) z u R) :
    Within (Emb.ofCompleted none ι) z (u.transport χ) R := by
  unfold Within at h ⊢
  rw [Emb.cHom_ofCompleted] at h ⊢
  intro j
  change Absolute ι z (up χ (u.val j)) ∧ _
  rw [Puiseux.absolute_up]
  exact h j

namespace Receiver

open MovingGates.Radial MovingGates.Radial.Ground

variable {F V D₀ : Type} [Field F] {ψ : F →+* qbar}
    {v : Emb qbar} {p : Nat.Primes} {b : ℕ} (U : Rule ψ v p b)
    [Fintype D₀] {a : ℕ} {H L : ℝ} (w : V → ℕ) (c : ℕ)
    (P : Ground.Chart ψ V D₀ a H L) (y : D₀ → Small ψ v U.t b)
    {A X Y : Type} [Fintype A] [Fintype X] [Fintype Y]
    (E : IntermediateField ℚ qbar) (hE : ∀ x, ψ x ∈ E)
    (eA : A → ℕ+) (e : J → ℕ+) (t : A) (r : X → A) (n : ℕ) (slot : X → V)
    (δ : Y → J) (hd : ∀ i, δ i ∈ d.free)
    {k R I T : Type} [CommRing k] [CommRing R] [Algebra (MvPolynomial I k) R]
    {q : R →+* qbar} {η : I → Option (X ⊕ Y)}
    (l : Lift k q η) {entry : T → R} (D : Control l.map entry)

set_option maxHeartbeats 400000 in
theorem Control.time_arc_dist (ι : qbar →+* ℂ) (χ : qbar →+* qbar) {K ε : ℝ}
    (hK : D.slope (Emb.ofCompleted none ι) ≤ K) (hL : 0 ≤ L)
    (z₀ : A ⊕ J → ℂ) (clear : ∀ j, j ≠ Sum.inl t → z₀ j = 0)
    (hr : t ∉ Set.range r)
    (ht : ‖z₀ (.inl t)‖ ^ (eA t : ℕ) ≤
      exp (-arcDepth (archRate p c (U.rate D₀ L)) (chartDepth (X ⊕ Y) K 1)))
    (he : 0 ≤ ε) (hε : ε < exp (-chartDepth (X ⊕ Y) K 1))
    (target : X → ℂ)
    (tail : ∀ i, ‖eval (ι.comp χ) z₀ (Axes.corrected (Sum.elim eA e) (.inl t)
      (.inl (r i)) n (U.increment w c P y (slot i))) - target i‖ ≤ ε) (j : T) :
    let u := (Axes.arc U w c P y E eA e t r n slot δ hE hd).transport χ
    ‖eval ι z₀ (l.read u (entry j)) - eval ι (Sum.elim target 0) (l.series (entry j))‖ ≤
      inverseRate (X ⊕ Y) K * ε := by
  intro u
  have hz (i) : z₀ (.inl (r i)) = 0 :=
    clear _ (fun h => hr ⟨i, Sum.inl.inj h⟩)
  have hw : Within (Emb.ofCompleted none ι) z₀ u (chartDepth (X ⊕ Y) K 1) := by
    refine Within.transport_arch ι χ (arc_within_arch U w c P y E hE eA e t r n slot δ hd
      hL (ι.comp χ) _ z₀ ht ?_ ?_)
    · intro i
      rw [hz i, norm_zero, zero_pow (eA (r i)).ne_zero]
      exact (Real.exp_pos _).le
    · intro i
      rw [clear (.inr (δ i)) (by simp), norm_zero, zero_pow (e (δ i)).ne_zero]
      exact (Real.exp_pos _).le
  refine Control.read_dist l D u ι hK hw he hε (Sum.elim target 0) ?_ j
  rintro (i | i)
  · exact tail i
  · change ‖eval (ι.comp χ) z₀ (Axes.power (Sum.elim eA e) (.inr (δ i))) - 0‖ ≤ ε
    rw [sub_zero]
    obtain ⟨ha, hm⟩ := power_norm (ι.comp χ) z₀ (Sum.elim eA e) (.inr (δ i))
    refine (norm_tsum_le_tsum_norm ha.summable).trans (hm.le.trans ?_)
    change ‖z₀ (.inr (δ i))‖ ^ (e (δ i) : ℕ) ≤ ε
    rw [clear (.inr (δ i)) (by simp), norm_zero, zero_pow (e (δ i)).ne_zero]
    exact he

end Receiver
end SectionConjecture.LogBound.LocalSplitting
