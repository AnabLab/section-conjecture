import SectionConjecture.LogBound.LocalSplitting.ReceiverBounds
import SectionConjecture.LogBound.TraceCharts.PathIncrements

/-!
# Reading the paired lift near a fixed Fourier sample

Trmark 124–149. Work at a fixed level and a fixed sample. Smallness
of the ordinary inputs gives convergence on the whole paired chart,
including an outer corner. No shrinking of the retained coordinates
is required.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence Arith VolumeComparison Puiseux
open MovingGates Specialize LocalSplitting Receiver Filter Topology Metric
open Real (exp)
open scoped Classical

variable {k R I Z J : Type} [CommRing k] [CommRing R] [Algebra (MvPolynomial I k) R]
  [Fintype Z] [Fintype J] {q : R →+* qbar} {η : I → Option Z}
  {d : Axes J} {E : IntermediateField ℚ qbar}
  (l : Receiver.Lift k q η) (u : Axes.Inputs d E Z) (τ : qbar →+* ℂ)

omit [Fintype J] in
private theorem outer_point (z : J → ℂ) (P : (J → ℂ) → Prop) (h : ∀ᶠ c in 𝓝 z, P c) :
    ∃ c, P c ∧ ∀ j, ‖z j‖ < ‖c j‖ := by
  let c (s : ℝ) (j : J) : ℂ := if z j = 0 then s else (1 + (s : ℂ)) * z j
  have hc : Continuous c := by
    apply continuous_pi
    intro j
    by_cases hj : z j = 0 <;> simp only [c, hj, ↓reduceIte] <;> fun_prop
  have h₀ : c 0 = z := by
    funext j
    by_cases hj : z j = 0 <;> simp [c, hj]
  have ht : Tendsto c (𝓝[>] 0) (𝓝 z) := by
    rw [← h₀]
    exact hc.continuousWithinAt
  obtain ⟨s, hs, hp⟩ := (eventually_mem_nhdsWithin.and (ht.eventually h)).exists
  change 0 < s at hs
  refine ⟨c s, hp, fun j => ?_⟩
  by_cases hj : z j = 0
  · simp [c, hj, hs, abs_of_pos hs]
  simp only [c, hj, ↓reduceIte, norm_mul]
  rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity)]
  exact lt_mul_of_one_lt_left (norm_pos_iff.mpr hj) (by linarith)

variable [Algebra.Etale (MvPolynomial I k) R]

/-- At a fixed complex sample, one neighbourhood suffices for all
sections of the ordinary étale algebra. -/
theorem absolute_read_near {z₀ : J → ℂ}
    (hu : ∀ r : ℝ, ∀ᶠ z in 𝓝 z₀, ∀ i, Absolute τ z (u.val i) ∧
      termNorm τ z (u.val i) ≤ exp (-r)) :
    ∀ᶠ z in 𝓝 z₀, (∀ x, Absolute τ z (l.read u x)) ∧
      ∃ c : J → ℂ, (∀ x, Absolute τ c (l.read u x)) ∧ ∀ j, ‖z j‖ < ‖c j‖ := by
  obtain ⟨B⟩ := l.onChart.control (fun _ : Unit => 0)
  let v := Emb.ofCompleted none τ
  have hc : ∀ᶠ z in 𝓝 z₀, ∀ x, Absolute τ z (l.read u x) := by
    filter_upwards [hu (chartDepth Z (B.slope v) 0)] with z hz x
    have hh : ∀ i, Absolute v.cHom z (u.val i) ∧
        termNorm v.cHom z (u.val i) ≤ exp (-chartDepth Z (B.slope v) 0) := by
      rw [show v.cHom = τ from Emb.cHom_ofCompleted none τ]
      exact hz
    have ha := B.absolute u.subst v z (fun i _ => (hh i).1) (fun i => by
      rw [majPt, ite_eq_left (show i ∈ u.subst.moved from Finset.mem_univ _)]
      exact (hh i).2) x
    rw [show v.cHom = τ from Emb.cHom_ofCompleted none τ] at ha
    exact ha
  filter_upwards [hc, eventually_eventually_nhds.mpr hc] with z hz hz'
  exact ⟨hz, outer_point z _ hz'⟩


/-- On a neighbourhood of the chosen point, the paired formal lift
agrees on every section with the continuous lift of the displaced
polynomial coordinates. The neighbourhood can be chosen connected. -/
theorem eval_read_near {Y : Type} [TopologicalSpace Y] [LocallyConnectedSpace Y]
    {D : Set Y} {y₀ : Y} (hD : D ∈ 𝓝 y₀)
    (z : Y → J → ℂ) (hz : ContinuousOn z D)
    (hsmall : ∀ r : ℝ, ∀ᶠ w in 𝓝 (z y₀), ∀ i, Absolute τ w (u.val i) ∧
      termNorm τ w (u.val i) ≤ exp (-r))
    (χ : Y → R →+* ℂ) (hχ : ∀ x, ContinuousOn (fun y => χ y x) D)
    (hg : ∀ y ∈ D, ∀ a, χ y (algebraMap (MvPolynomial I k) R (MvPolynomial.C a)) =
      τ (ground I q a))
    (hu : ∀ y ∈ D, ∀ i, χ y (coord k R i) =
      τ (q (coord k R i)) + (η i).elim 0 (fun j => eval τ (z y) (u.val j)))
    (hz₀ : ∀ j ∈ d.free, z y₀ j = 0) (h₀ : χ y₀ = τ.comp q) :
    ∃ V ⊆ D, IsOpen V ∧ y₀ ∈ V ∧ IsConnected V ∧
      ∀ y ∈ V, ∀ x, Absolute τ (z y) (l.read u x) ∧ eval τ (z y) (l.read u x) = χ y x := by
  have ha := (hz.continuousAt hD).eventually (absolute_read_near l u τ hsmall)
  obtain ⟨V, ⟨ho, hv, hc⟩, hV⟩ :=
    (LocallyConnectedSpace.open_connected_basis y₀).mem_iff.mp (inter_mem hD ha)
  have hsub : V ⊆ D := fun y hy => (hV hy).1
  have h := eval_read_along l u τ hc.isPreconnected z (hz.mono hsub)
    (fun y hy => (hV hy).2.1) (fun y hy x => by
      obtain ⟨c, ha', hlt⟩ := (hV hy).2.2
      exact ⟨c, ha' x, hlt⟩)
    χ (fun x => (hχ x).mono hsub) (fun y hy => hg y (hsub hy))
    (fun y hy => hu y (hsub hy)) hv hz₀ h₀
  exact ⟨V, hsub, ho, hv, hc, fun y hy x => ⟨(hV hy).2.1 x, h y hy x⟩⟩

end SectionConjecture.LogBound.TraceCharts
