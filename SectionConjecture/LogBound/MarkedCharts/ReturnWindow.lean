import SectionConjecture.LogBound.MarkedCharts.ReturnLift
import OAI.NumberTheory.Transcendence.PeriodSystems.EquivariantFunctions

/-!
# One compact window for the original marked charts

Trmark 97–109 and 137–145. Start each short continuation on the
prescribed sheet. The entire short leg must remain in its chart.
The two sides may start at different marks, even over the same point.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.MarkedCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Set

variable {H : Hall}

private theorem window_through (y : H.Mark) (r : H.A) (hr : H.eval y r ≠ 0) :
    ∃ (V : Set H.Pt) (W : Set H.Mark),
      H.loc y ∈ interior V ∧ IsCompact V ∧ IsCompact W ∧ y ∈ W ∧
      (∀ t ∈ W, H.eval t r ≠ 0) ∧
      ∀ {T : Type} [TopologicalSpace T] [PreconnectedSpace T] (g : C(T, H.Mark))
        (a : T), g a = y → (∀ t, H.loc (g t) ∈ V) → ∀ t, g t ∈ W := by
  let : LocallyCompactSpace H.Pt := PeriodSystems.AffineProbe.locallyCompactSpace_solutions
  obtain ⟨e, hy, he⟩ := H.covering.isLocalHomeomorph y
  let U := {q : H.Pt | q r ≠ 0}
  have ho : IsOpen U := isOpen_ne_fun (Sol.continuous_apply r) continuous_const
  obtain ⟨V, hc, hi, sub⟩ := exists_compact_subset (e.open_target.inter ho)
    (show H.loc y ∈ e.target ∩ U from ⟨by rw [he]; exact e.map_source hy, hr⟩)
  have src : V ⊆ e.symm.source := fun _ h => (sub h).1
  have back (x) (hx : x ∈ V) : H.loc (e.symm x) = x := by
    rw [he]
    exact e.right_inv (src hx)
  have start : e.symm (H.loc y) = y := by rw [he]; exact e.left_inv hy
  refine ⟨V, e.symm '' V, hi, hc, hc.image_of_continuousOn (e.symm.continuousOn.mono src),
    ⟨H.loc y, interior_subset hi, start⟩, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    change H.loc (e.symm x) r ≠ 0
    rw [back x hx]
    exact (sub hx).2
  · intro T _ _ g a ha inside t
    have cs : Continuous (fun z => e.symm (H.loc (g z))) :=
      e.symm.continuousOn.comp_continuous (H.loc.continuous.comp g.continuous)
        (fun z => src (inside z))
    have eq := H.covering.eq_of_comp_eq cs g.continuous
      (funext fun z => back _ (inside z)) a (by rw [ha, start])
    exact ⟨H.loc (g t), inside t, congrFun eq t⟩

/-- Fix the same window before any choices of scale or level. Every
continuous chart family over a connected parameter space with the
specified initial mark and projections in its neighbourhood stays in W. -/
theorem compact_return_charts {J : Type} [Finite J] [Nonempty J]
    (y : J → H.Mark) (r : H.A) (hr : ∀ j, H.eval (y j) r ≠ 0) :
    ∃ (W : Set H.Mark) (V : J → Set H.Pt), W.Nonempty ∧ IsCompact W ∧
      (∀ t ∈ W, H.eval t r ≠ 0) ∧ (∀ j, H.loc (y j) ∈ interior (V j) ∧ IsCompact (V j)) ∧
      ∀ j {T : Type} [TopologicalSpace T] [PreconnectedSpace T] (g : C(T, H.Mark))
        (a : T), g a = y j → (∀ t, H.loc (g t) ∈ V j) → ∀ t, g t ∈ W := by
  choose V W h using fun j => window_through (y j) r (hr j)
  refine ⟨⋃ j, W j, V, ?_, isCompact_iUnion (fun j => (h j).2.2.1), ?_, ?_, ?_⟩
  · obtain ⟨j⟩ := ‹Nonempty J›
    exact ⟨y j, mem_iUnion.mpr ⟨j, (h j).2.2.2.1⟩⟩
  · intro t ht
    obtain ⟨j, hj⟩ := mem_iUnion.mp ht
    exact (h j).2.2.2.2.1 t hj
  · exact fun j => ⟨(h j).1, (h j).2.1⟩
  · intro j T _ _ g a ha inside t
    exact mem_iUnion.mpr ⟨j, (h j).2.2.2.2.2 g a ha inside t⟩


/-- The same neighbourhoods apply to the two displacement families.
The chart hypothesis concerns projections along the whole family.
Uniqueness of the continuation fixes the mark on the chosen sheet. -/
theorem return_charts {J : Type} [Finite J] [Nonempty J]
    (y : J → H.Mark) (r : H.A) (hr : ∀ j, H.eval (y j) r ≠ 0) :
    ∃ (W : Set H.Mark) (V : J → Set H.Pt), W.Nonempty ∧ IsCompact W ∧
      (∀ t ∈ W, H.eval t r ≠ 0) ∧ (∀ j, H.loc (y j) ∈ interior (V j) ∧ IsCompact (V j)) ∧
      ∀ j {T E : Type} [TopologicalSpace T] [SimplyConnectedSpace T]
        [LocallyPathConnectedSpace T] [CommRing E] (f : H.A →+* E) (x : T → E →+* ℂ)
        (_ : ∀ b, Continuous fun t => x t b) (a : T),
        H.eval (y j) = (x a).comp f →
        (∀ t, ∃ q ∈ V j, q.toRingHom = (x t).comp f) →
        ∃! g : C(T, H.Mark), g a = y j ∧ ∀ t, H.eval (g t) = (x t).comp f ∧ g t ∈ W := by
  obtain ⟨W, V, ne, compact, regular, around, stays⟩ := compact_return_charts y r hr
  refine ⟨W, V, ne, compact, regular, around, ?_⟩
  intro j T E _ _ _ _ f x cont a ha inside
  obtain ⟨g, ⟨start, projected⟩, uniq⟩ := return_lift H f x cont a (y j) ha
  have all (t : T) : H.loc (g t) ∈ V j := by
    obtain ⟨q, hq, e⟩ := inside t
    have eq : H.loc (g t) = q := Sol.ext fun b => DFunLike.congr_fun ((projected t).trans e.symm) b
    exact eq.symm ▸ hq
  refine ⟨g, ⟨start, fun t => ⟨projected t, stays j g a start all t⟩⟩, ?_⟩
  exact fun z hz => uniq z ⟨hz.1, fun t => (hz.2 t).1⟩

end SectionConjecture.LogBound.MarkedCharts
