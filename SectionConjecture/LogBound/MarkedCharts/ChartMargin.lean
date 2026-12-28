import SectionConjecture.LogBound.MarkedCharts.FixedSheets
import SectionConjecture.LogBound.TraceCharts.ChartGerm

/-!
# An inner margin on every initial sheet of the ordered chart

Trmark 93–160. Use the same sheet for the prescribed common lift
and the reference point. Spend less than half the travel allowance
before applying the passive increments.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.MarkedCharts

open Filter Topology Metric OAI.NumberTheory.Transcendence

/-- Every point on the chosen sheet reads the local inverse of the
same reference tag, with a strict inner margin. -/
theorem chart_margin {S E R J : Type} [CommRing S] [CommRing E] [CommRing R]
    [Algebra S E] [Module.Finite S E] [Algebra.Etale S E] [Finite J]
    (o : Sol (algebraMap ℤ ℂ) S) (ref : J → Sol (algebraMap ℤ ℂ) E)
    (full : ∀ y : Sol (algebraMap ℤ ℂ) E, y.restrict S = o → ∃ j, y = ref j)
    {g : ℕ} (chart : MvPolynomial (Fin g) ℚ →+* R) (et : chart.Etale) (i : R →+* E)
    (χ : J → (Fin g → ℂ) → R →+* ℂ) (r : J → ℝ) (pos : ∀ j, 0 < r j)
    (anchor : ∀ j, χ j 0 = (ref j).toRingHom.comp i)
    (cont : ∀ j a, ContinuousOn (fun x => χ j x a) (closedBall 0 (r j)))
    (coord : ∀ j, ∀ x ∈ closedBall 0 (r j), ∀ a,
      χ j x (chart (MvPolynomial.X a)) = ref j (i (chart (MvPolynomial.X a))) + x a)
    {η : ℝ} (hη : 0 < η) :
    ∃ V : Set (Sol (algebraMap ℤ ℂ) S), ∃ ho : o ∈ V, IsOpen V ∧
      ∀ (y : Sol (algebraMap ℤ ℂ) E) (hy : y.restrict S ∈ V),
        ∃ (s : C(V, Sol (algebraMap ℤ ℂ) E)) (j : J),
          s ⟨y.restrict S, hy⟩ = y ∧ s ⟨o, ho⟩ = ref j ∧
          ∀ z, (s z).restrict S = z.val ∧
            ∃ x ∈ closedBall 0 (r j), ‖x‖ < η / 2 ∧ χ j x = (s z).toRingHom.comp i := by
  let test (y z : Sol (algebraMap ℤ ℂ) E) := ∀ j, y = ref j →
    ∃ x ∈ closedBall 0 (r j), ‖x‖ < η / 2 ∧ χ j x = z.toRingHom.comp i
  have near (y : Sol (algebraMap ℤ ℂ) E) : ∀ᶠ z in 𝓝 y, test y z := by
    dsimp only [test]
    refine eventually_all.mpr fun j => ?_
    by_cases hj : y = ref j
    · subst y
      let a (l : Fin g) := i (chart (MvPolynomial.X l))
      let δ (z : Sol (algebraMap ℤ ℂ) E) (l : Fin g) := z (a l) - ref j (a l)
      have h₀ : δ (ref j) = 0 := funext fun l => sub_self _
      have hd : Continuous δ :=
        continuous_pi fun l => (Sol.continuous_apply (a l)).sub continuous_const
      have ht : Tendsto δ (𝓝 (ref j)) (𝓝 0) := by
        rw [← h₀]
        exact hd.continuousAt
      have inside : ∀ᶠ z in 𝓝 (ref j), δ z ∈ closedBall 0 (r j) :=
        ht.eventually (closedBall_mem_nhds _ (pos j))
      let v := fun z => χ j (δ z)
      let w := fun z : Sol (algebraMap ℤ ℂ) E => z.toRingHom.comp i
      have hv (t : R) : ContinuousAt (fun z => v z t) (ref j) := by
        have hc : ContinuousAt (fun x => χ j x t) (δ (ref j)) := by
          rw [h₀]
          exact (cont j t).continuousAt (closedBall_mem_nhds _ (pos j))
        exact hc.comp hd.continuousAt
      have hw (t : R) : ContinuousAt (fun z => w z t) (ref j) :=
        (Sol.continuous_apply (i t)).continuousAt
      have atRef : v (ref j) = w (ref j) := by
        dsimp only [v, w]
        rw [h₀, anchor]
      have base : ∀ᶠ z in 𝓝 (ref j), (v z).comp chart = (w z).comp chart := by
        filter_upwards [inside] with z hz
        refine MvPolynomial.ringHom_ext (fun q => ?_) (fun l => ?_)
        · exact RingHom.congr_fun (RingHom.ext_rat
            (((v z).comp chart).comp MvPolynomial.C)
            (((w z).comp chart).comp MvPolynomial.C)) q
        · refine (coord j (δ z) hz l).trans ?_
          change ref j (a l) + (z (a l) - ref j (a l)) = z (a l)
          abel
      have small : ∀ᶠ z in 𝓝 (ref j), ‖δ z‖ < η / 2 := by
        simpa only [mem_ball, dist_zero_right] using
          (show ∀ᶠ z in 𝓝 (ref j), δ z ∈ ball 0 (η / 2) from
            ht.eventually (ball_mem_nhds _ (half_pos hη)))
      filter_upwards [inside, small, TraceCharts.EtaleLift.eq_germ chart et hv hw atRef base]
        with z hz hs he _
      exact ⟨δ z, hz, hs, he⟩
    · exact Eventually.of_forall fun _ eq => (hj eq).elim
  obtain ⟨V, ho, hv, lifts⟩ := fixed_sheets (Sol.isCoveringMap_restrict S) o
    (Sol.finite_restrictFiber E o) test (fun y _ => near y)
  refine ⟨V, ho, hv, ?_⟩
  intro y hy
  obtain ⟨s, through, ok⟩ := lifts y hy
  obtain ⟨j, hj⟩ := full _ (ok ⟨o, ho⟩).1
  exact ⟨s, j, through, hj, fun z => ⟨(ok z).1, (ok z).2 j hj⟩⟩

end SectionConjecture.LogBound.MarkedCharts
