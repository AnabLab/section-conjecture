import Mathlib.Topology.Covering.Basic
import OAI.NumberTheory.Transcendence.Curves.Cover.Analytic
import Mathlib.Topology.UnitInterval

/-!
# The same local sheet on the two legs through a prescribed lift

In trmark 97–151 an open test around each lift of the origin is fixed
before choosing a displaced centre. Shrink the base just once. Even if
the centre already has a prescribed lift, one section on this neighbourhood
handles both the approach to the lift and the displacement from it.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.MarkedCharts

open Filter Topology

/-- The neighbourhood is independent of the point prescribed upstairs.
The test at any point uses the origin on that very same sheet. -/
theorem fixed_sheets {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {π : Y → X} (cover : IsCoveringMap π) (o : X) (fin : (π ⁻¹' {o}).Finite)
    (test : Y → Y → Prop) (near : ∀ y, π y = o → ∀ᶠ z in 𝓝 y, test y z) :
    ∃ V : Set X, ∃ ho : o ∈ V, IsOpen V ∧
      ∀ (y : Y) (hy : π y ∈ V), ∃ s : C(V, Y), s ⟨π y, hy⟩ = y ∧
        ∀ z, π (s z) = z.val ∧ test (s ⟨o, ho⟩) (s z) := by
  obtain ⟨_, U, hu, hu', _, e, proj⟩ := cover o
  let := fin.to_subtype
  let u : U := ⟨o, hu⟩
  let g (j : ↥(π ⁻¹' {o})) (z : U) : Y := (e.symm (z, j)).val
  have cont (j) : Continuous (g j) :=
    continuous_subtype_val.comp (e.symm.continuous.comp (continuous_id.prodMk continuous_const))
  have section_eq (j) (z : U) : π (g j z) = z.val := by
    simp only [g, ← proj, e.apply_symm_apply]
  have all : ∀ᶠ z in 𝓝 u, ∀ j, test (g j u) (g j z) := by
    exact eventually_all.mpr fun j =>
      (cont j).continuousAt.eventually (near _ (section_eq j u))
  obtain ⟨W, hwtest, hw, huw⟩ := mem_nhds_iff.mp all
  refine ⟨Subtype.val '' W, ⟨u, huw, rfl⟩, hu'.isOpenMap_subtype_val W hw, ?_⟩
  intro y hy
  have sub : Subtype.val '' W ⊆ U := Set.image_subset_iff.mpr fun z _ => z.property
  let i := Set.inclusion sub
  let a : ↥(π ⁻¹' U) := ⟨y, sub hy⟩
  let j := (e a).2
  refine ⟨⟨g j ∘ i, (cont j).comp (continuous_inclusion sub)⟩, ?_, ?_⟩
  · have hz : (i ⟨π y, hy⟩, j) = e a :=
      Prod.ext (Subtype.ext (proj a).symm) rfl
    change (e.symm (i ⟨π y, hy⟩, j)).val = y
    rw [hz, e.symm_apply_apply]
  · rintro ⟨_, z, hz, rfl⟩
    exact ⟨section_eq j z, hwtest hz j⟩

open OAI.NumberTheory.Transcendence

/-- Lift both base paths in the finite étale pullback of trmark 109–151,
with the prescribed point in the middle. The tests concern regular
functions on the fixed cover. In particular they can be the pullbacks
of the finite coordinate tests on the marked desk. -/
theorem short_legs {S E : Type} [CommRing S] [CommRing E] [Algebra S E]
    [Module.Finite S E] [Algebra.Etale S E] (o : Sol (algebraMap ℤ ℂ) S)
    (F : Finset E) {δ : ℝ} (pos : 0 < δ) :
    ∃ V : Set (Sol (algebraMap ℤ ℂ) S), o ∈ V ∧ IsOpen V ∧
      ∀ (x : Sol (algebraMap ℤ ℂ) E) (f g : C(unitInterval, V)),
        (f 0).val = o → (f 1).val = x.restrict S → (g 0).val = x.restrict S →
        ∃ p q : C(unitInterval, Sol (algebraMap ℤ ℂ) E),
          (p 0).restrict S = o ∧ p 1 = x ∧ q 0 = x ∧
          ∀ t, (p t).restrict S = (f t).val ∧ (q t).restrict S = (g t).val ∧
            ∀ b ∈ F, dist (p t b) (p 0 b) < δ ∧ dist (q t b) (p 0 b) < δ := by
  let test (y z : Sol (algebraMap ℤ ℂ) E) := ∀ b ∈ F, dist (z b) (y b) < δ
  have near (y : Sol (algebraMap ℤ ℂ) E) : ∀ᶠ z in 𝓝 y, test y z := by
    have atEach (b : F) : ∀ᶠ z in 𝓝 y, dist (z b.val) (y b.val) < δ :=
      (Sol.continuous_apply b.val).continuousAt.eventually (Metric.ball_mem_nhds _ pos)
    filter_upwards [eventually_all.mpr atEach] with z hz b hb
    exact hz ⟨b, hb⟩
  obtain ⟨V, ho, hv, lifts⟩ := fixed_sheets (Sol.isCoveringMap_restrict S) o
    (Sol.finite_restrictFiber E o) test (fun y _ => near y)
  refine ⟨V, ho, hv, ?_⟩
  intro x f g hf hx hg
  obtain ⟨s, through, ok⟩ := lifts x (hx ▸ (f 1).property)
  have init : f 0 = ⟨o, ho⟩ := Subtype.ext hf
  refine ⟨s.comp f, s.comp g, ((ok (f 0)).1.trans hf), ?_, ?_, ?_⟩
  · exact (congrArg s (Subtype.ext hx)).trans through
  · exact (congrArg s (Subtype.ext hg)).trans through
  · intro t
    refine ⟨(ok (f t)).1, (ok (g t)).1, ?_⟩
    intro b hb
    simp only [ContinuousMap.comp_apply, init]
    exact ⟨(ok (f t)).2 b hb, (ok (g t)).2 b hb⟩

end SectionConjecture.LogBound.MarkedCharts
