import SectionConjecture.LogBound.MarkedCharts.ReturnWindow

/-!
# Finitely many chart tests for both original displacements

In trmark 97–109 and 137–161 fix the initial markings on the desk.
The estimates concern regular functions downstairs, even though the
compactness assertion concerns the actual lifted marks.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.MarkedCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Filter Topology Set

variable {H : Hall}

/-- A neighbourhood of a point is tested by just finitely many coordinates. -/
private theorem coordinate_test (x : H.Pt) (V : Set H.Pt) (hx : x ∈ interior V) :
    ∃ (F : Finset H.A) (δ : ℝ), 0 < δ ∧
      ∀ q : H.Pt, (∀ a ∈ F, dist (q a) (x a) < δ) → q ∈ V := by
  have hn : V ∈ 𝓝 x := mem_interior_iff_mem_nhds.mp hx
  rw [Sol.isEmbedding.isInducing.nhds_eq_comap, Filter.mem_comap] at hn
  obtain ⟨U, hU, sub⟩ := hn
  rw [nhds_pi, Filter.mem_pi'] at hU
  obtain ⟨F, t, ht, small⟩ := hU
  choose ε pos inside using fun a => Metric.mem_nhds_iff.mp (ht a)
  have ev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ a ∈ F, δ < ε a :=
    (eventually_all_finset F).mpr fun a _ => (eventually_lt_nhds (pos a)).filter_mono nhdsWithin_le_nhds
  obtain ⟨δ, hδ, less⟩ := (eventually_mem_nhdsWithin.and ev).exists
  refine ⟨F, δ, hδ, fun q hq => sub ?_⟩
  change (fun a => q a) ∈ U
  exact small fun a ha => inside a (Metric.mem_ball.mpr ((hq a ha).trans (less a ha)))

/-- All centres and both sides use the same finite list of tests and tolerance.
The checks apply to the complete family, starting at its prescribed lift. -/
theorem tested_returns {J : Type} [Finite J] [Nonempty J]
    (y : J → H.Mark) (r : H.A) (hr : ∀ j, H.eval (y j) r ≠ 0) :
    ∃ (W : Set H.Mark) (F : Finset H.A) (δ : ℝ), W.Nonempty ∧ IsCompact W ∧
      (∀ t ∈ W, H.eval t r ≠ 0) ∧ 0 < δ ∧
      ∀ j {T : Type} [TopologicalSpace T] [PreconnectedSpace T]
        (g : C(T, H.Mark)) (a : T), g a = y j →
        (∀ t, ∀ b ∈ F, dist (H.eval (g t) b) (H.eval (y j) b) < δ) →
        ∀ t, g t ∈ W := by
  classical
  obtain ⟨W, V, ne, compact, regular, around, stays⟩ := compact_return_charts y r hr
  choose tests ε pos inside using fun j => coordinate_test (H.loc (y j)) (V j) (around j).1
  let := Fintype.ofFinite J
  have ev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ j, δ < ε j :=
    eventually_all.mpr fun j => (eventually_lt_nhds (pos j)).filter_mono nhdsWithin_le_nhds
  obtain ⟨δ, hδ, less⟩ := (eventually_mem_nhdsWithin.and ev).exists
  refine ⟨W, Finset.univ.biUnion tests, δ, ne, compact, regular, hδ, ?_⟩
  intro j T _ _ g a ha test
  apply stays j g a ha
  intro t
  exact inside j _ fun b hb =>
    (test t b (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hb⟩)).trans (less j)

/-- Start on the fixed sheet, continue to the specified centre, then displace.
Both legs are measured from the same origin all the way along. In particular
the second lift starts on the actual sheet reached by the first one. -/
theorem through_centre {J : Type} [Finite J] [Nonempty J]
    (y : J → H.Mark) (r : H.A) (hr : ∀ j, H.eval (y j) r ≠ 0) :
    ∃ (W : Set H.Mark) (F : Finset H.A) (δ : ℝ), W.Nonempty ∧ IsCompact W ∧
      (∀ t ∈ W, H.eval t r ≠ 0) ∧ 0 < δ ∧
      ∀ j {E : Type} [CommRing E] (f : H.A →+* E) (centre : E →+* ℂ)
        (p : unitInterval → H.A →+* ℂ) (q : unitInterval → E →+* ℂ),
        (∀ b, Continuous fun t => p t b) → (∀ b, Continuous fun t => q t b) →
        p 0 = H.eval (y j) → p 1 = centre.comp f → q 0 = centre →
        (∀ t, ∀ b ∈ F, dist (p t b) (H.eval (y j) b) < δ) →
        (∀ t, ∀ b ∈ F, dist (q t (f b)) (H.eval (y j) b) < δ) →
        ∃! g : C(unitInterval, H.Mark) × C(unitInterval, H.Mark),
          g.1 0 = y j ∧ g.2 0 = g.1 1 ∧
            ∀ t, H.eval (g.1 t) = p t ∧ H.eval (g.2 t) = (q t).comp f ∧
              g.1 t ∈ W ∧ g.2 t ∈ W := by
  obtain ⟨W, F, δ, ne, compact, regular, pos, test⟩ := tested_returns y r hr
  refine ⟨W, F, δ, ne, compact, regular, pos, ?_⟩
  intro j E _ f centre p q cp cq start mid atCentre hp hq
  have : LocallyPathConnectedSpace unitInterval :=
    (convex_Icc (𝕜 := ℝ) 0 1).locallyPathConnectedSpace
  have : ContractibleSpace unitInterval :=
    (convex_Icc (𝕜 := ℝ) 0 1).contractibleSpace ⟨0, unitInterval.zero_mem⟩
  obtain ⟨g, ⟨g₀, pg⟩, ug⟩ := return_lift H (RingHom.id _) p cp 0 (y j) (by
    rw [RingHom.comp_id]; exact start.symm)
  have proj (t) : H.eval (g t) = p t := (pg t).trans (RingHom.comp_id _)
  obtain ⟨h, ⟨h₀, ph⟩, uh⟩ := return_lift H f q cq 0 (g 1) (by rw [proj, mid, atCentre])
  let a : Path (y j) (g 1) := ⟨g, g₀, rfl⟩
  let b : Path (g 1) (h 1) := ⟨h, h₀, rfl⟩
  have inside : range (a.trans b) ⊆ W := by
    rintro _ ⟨t, rfl⟩
    refine test j (a.trans b).toContinuousMap 0 (a.trans b).source ?_ t
    intro u z hz
    have mem : a.trans b u ∈ range a ∪ range b := by
      rw [← Path.trans_range]
      exact mem_range_self u
    change dist (H.eval (a.trans b u) z) _ < δ
    rcases mem with ⟨v, hv⟩ | ⟨v, hv⟩
    · rw [← hv, show H.eval (a v) = p v from proj v]
      exact hp v z hz
    · rw [← hv, show H.eval (b v) = (q v).comp f from ph v]
      exact hq v z hz
  rw [Path.trans_range] at inside
  refine ⟨(g, h), ⟨g₀, h₀, fun t => ⟨proj t, ph t,
    inside (.inl ⟨t, rfl⟩), inside (.inr ⟨t, rfl⟩)⟩⟩, ?_⟩
  rintro ⟨g', h'⟩ ⟨orig, same, projected⟩
  have eq : g' = g := ug g' ⟨orig, fun t => (projected t).1.trans (RingHom.comp_id _).symm⟩
  subst g'
  exact Prod.ext rfl (uh h' ⟨same, fun t => (projected t).2.1⟩)

end SectionConjecture.LogBound.MarkedCharts
