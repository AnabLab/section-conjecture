import SectionConjecture.LogBound.GeneratingLine.CommonMotion
import SectionConjecture.LogBound.MarkedCharts.ReturnWindow

/-!
# One compact set of marked landings for the ordered motions

Trmark 155–220 and trwindow 92–116. Start at every reference mark on
the final spread. The closed balls and regular compact landing set
are fixed before the ordered windows are tested on any displacement.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.GeneratingLine

open Metric MvPolynomial OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems

/-- The same continued mark is available to all detectors at a given
displacement. Each chart starts at its own prescribed marked lift. -/
theorem compact_motion {k E J : Type} [Field k] [CommRing E] [Finite J] [Nonempty J]
    {g : ℕ} (f : MvPolynomial (Fin g) k →+* E) (hf : f.Etale)
    (z : J → E →+* ℂ) (σ : k →+* ℂ) (hz : ∀ j a, z j (f (C a)) = σ a)
    (H : Hall) (i : H.A →+* E) (y₀ : J → H.Mark) (start : ∀ j, H.eval (y₀ j) = (z j).comp i)
    (r : H.A) (hr : ∀ j, H.eval (y₀ j) r ≠ 0) :
    ∃ W : Set H.Mark, W.Nonempty ∧ IsCompact W ∧ (∀ y ∈ W, H.eval y r ≠ 0) ∧
      ∀ j, ∃ (b : (Fin g → ℂ) → E →+* ℂ) (ε : ℝ) (_ : 0 < ε)
        (y : C(↥(closedBall (0 : Fin g → ℂ) ε), H.Mark)),
        b 0 = z j ∧ (∀ t a, b t (f (C a)) = σ a) ∧
        (∀ t ∈ closedBall 0 ε, ∀ a, b t (f (X a)) = z j (f (X a)) + t a) ∧
        (∀ a, ContinuousOn (fun t => b t a) (closedBall 0 ε)) ∧
        (∀ h, y ⟨0, h⟩ = y₀ j) ∧
        ∀ t, H.eval (y t) = (b t.val).comp i ∧ y t ∈ W := by
  obtain ⟨W, V, hWne, hWc, hWr, hV, hret⟩ := MarkedCharts.compact_return_charts y₀ r hr
  refine ⟨W, hWne, hWc, hWr, fun j => ?_⟩
  obtain ⟨b, d, hd, b0, hbC, hbX, hbc, hlift⟩ := common_motion f hf (z j) σ (hz j)
  obtain ⟨Y, ⟨hY0, hYe, -⟩, -⟩ := hlift H i (y₀ j) (start j)
  -- near zero, the lifted mark projects into the interior of the chart neighbourhood
  have h0 : (0 : Fin g → ℂ) ∈ closedBall (0 : Fin g → ℂ) d := mem_closedBall_self hd.le
  have hopen : IsOpen ((fun t => H.loc (Y t)) ⁻¹' interior (V j)) :=
    isOpen_interior.preimage (H.loc.continuous.comp Y.continuous)
  have hmem : (⟨0, h0⟩ : closedBall (0 : Fin g → ℂ) d) ∈
      (fun t => H.loc (Y t)) ⁻¹' interior (V j) := by
    show H.loc (Y ⟨0, h0⟩) ∈ interior (V j)
    rw [hY0]
    exact (hV j).1
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen _ hmem
  -- shrink the ball so that it stays in that neighbourhood
  have hε : 0 < min d (δ / 2) := lt_min hd (half_pos hδ)
  have hsub : closedBall (0 : Fin g → ℂ) (min d (δ / 2)) ⊆ closedBall 0 d :=
    closedBall_subset_closedBall (min_le_left _ _)
  let ι : C(closedBall (0 : Fin g → ℂ) (min d (δ / 2)), closedBall (0 : Fin g → ℂ) d) :=
    ⟨Set.inclusion hsub, continuous_inclusion hsub⟩
  let y := Y.comp ι
  have hy0 (h : (0 : Fin g → ℂ) ∈ closedBall (0 : Fin g → ℂ) (min d (δ / 2))) :
      y ⟨0, h⟩ = y₀ j :=
    hY0 _
  have hinside (t : closedBall (0 : Fin g → ℂ) (min d (δ / 2))) : H.loc (y t) ∈ V j := by
    refine interior_subset (hball ?_)
    rw [Metric.mem_ball, Subtype.dist_eq]
    calc dist t.val 0 ≤ min d (δ / 2) := mem_closedBall.mp t.property
      _ ≤ δ / 2 := min_le_right _ _
      _ < δ := half_lt_self hδ
  have : PreconnectedSpace (closedBall (0 : Fin g → ℂ) (min d (δ / 2))) :=
    Subtype.preconnectedSpace (convex_closedBall 0 _).isPreconnected
  refine ⟨b, min d (δ / 2), hε, y, b0, hbC, fun t ht a => hbX t (hsub ht) a,
    fun a => (hbc a).mono hsub, hy0, fun t => ⟨hYe (ι t), ?_⟩⟩
  exact hret j y ⟨0, mem_closedBall_self hε.le⟩ (hy0 _) hinside t

end SectionConjecture.LogBound.SeedEstimates.GeneratingLine
