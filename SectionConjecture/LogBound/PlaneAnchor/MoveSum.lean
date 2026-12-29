import OAI.NumberTheory.Transcendence.Lefschetz.Move
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Moving points in a disjoint union

The two components of the normalization have independent local
coordinates. Movement on their union can be tested on each summand.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative.CentralStiff

open Set Filter Topology OAI.NumberTheory.Transcendence.Betti

variable {X Y B : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace B]

/-- The map from a finite disjoint union of two proper families is proper. -/
theorem proper_sum {f : X → B} {g : Y → B} (hf : IsProperMap f) (hg : IsProperMap g) :
    IsProperMap (Sum.elim f g) := by
  refine isProperMap_iff_isClosedMap_and_compact_fibers.mpr
    ⟨hf.continuous.sumElim hg.continuous, ?_, ?_⟩
  · intro s hs
    have e : Sum.elim f g '' s = f '' (Sum.inl ⁻¹' s) ∪ g '' (Sum.inr ⁻¹' s) := by
      ext b
      constructor
      · rintro ⟨x | y, h, rfl⟩
        · exact .inl ⟨x, h, rfl⟩
        · exact .inr ⟨y, h, rfl⟩
      · rintro (⟨x, h, rfl⟩ | ⟨y, h, rfl⟩)
        · exact ⟨.inl x, h, rfl⟩
        · exact ⟨.inr y, h, rfl⟩
    rw [e]
    exact (hf.isClosedMap _ (hs.preimage continuous_inl)).union
      (hg.isClosedMap _ (hs.preimage continuous_inr))
  · intro b
    have e : Sum.elim f g ⁻¹' {b} =
        Sum.inl '' (f ⁻¹' {b}) ∪ Sum.inr '' (g ⁻¹' {b}) := by
      ext (x | y) <;> simp
    rw [e]
    exact ((hf.isCompact_preimage isCompact_singleton).image continuous_inl).union
      ((hg.isCompact_preimage isCompact_singleton).image continuous_inr)

private lemma move_part {f : X → B} {g : Y → B} {x : X} {s : Set X}
    (i : X → Y) (r : Y → X) (hi : Continuous i) (hr : Continuous r)
    (hi' : IsOpen (range i)) (ri : Function.LeftInverse r i)
    (eq : ∀ z, g (i z) = f z) (h : CanMove f s x) : CanMove g (i '' s) (i x) := by
  obtain ⟨m, hm⟩ := CanMove.iff_exists.mp h
  let a : Y × B → X × B := fun p => (r p.1, p.2)
  have mem (z : X) : i z ∈ i '' s ↔ z ∈ s := by
    refine ⟨?_, fun hz => ⟨z, hz, rfl⟩⟩
    rintro ⟨w, hw, he⟩
    exact ri.injective he ▸ hw
  have ca : Continuous a := (hr.comp continuous_fst).prodMk continuous_snd
  have ha : Tendsto a (𝓝 (i x, g (i x))) (𝓝 (x, f x)) := by
    simpa only [a, ri x, eq] using ca.tendsto (i x, g (i x))
  have hn : ∀ᶠ p : Y × B in 𝓝 (i x, g (i x)), p.1 ∈ range i :=
    (hi'.preimage continuous_fst).eventually_mem ⟨x, rfl⟩
  refine CanMove.iff_exists.mpr ⟨i ∘ m ∘ a, ?_⟩
  filter_upwards [ha.eventually hm, hn] with p hmp hp
  refine ⟨hi.continuousAt.comp (hmp.1.comp ca.continuousAt), ?_, ?_, ?_⟩
  · rw [Function.comp_apply, eq]
    exact hmp.2.1
  · rw [Function.comp_apply, mem, Function.comp_apply,
      hmp.2.2.1]
    obtain ⟨z, hz⟩ := hp
    change r p.1 ∈ s ↔ p.1 ∈ i '' s
    rw [← hz, ri z, mem]
  · intro h
    have inv : i (r p.1) = p.1 := by
      obtain ⟨z, hz⟩ := hp
      rw [← hz, ri z]
    have e : (a p).2 = f (a p).1 := h.trans (by
      change g p.1 = f (r p.1)
      rw [← eq, inv])
    exact (congrArg i (hmp.2.2.2 e)).trans inv

/-- A section through a point in the left summand stays in that summand. -/
theorem move_left {f : X → B} (g : Y → B) {x : X} {s : Set X} (h : CanMove f s x) :
    CanMove (Sum.elim f g) (Sum.inl '' s) (.inl x) :=
  move_part Sum.inl (Sum.elim id (fun _ => x)) continuous_inl
    (continuous_id.sumElim continuous_const) isOpen_range_inl (fun _ => rfl) (fun _ => rfl) h

/-- The corresponding movement in the right summand. -/
theorem move_right (f : X → B) {g : Y → B} {y : Y} {s : Set Y} (h : CanMove g s y) :
    CanMove (Sum.elim f g) (Sum.inr '' s) (.inr y) :=
  move_part Sum.inr (Sum.elim (fun _ => y) id) continuous_inr
    (continuous_const.sumElim continuous_id) isOpen_range_inr (fun _ => rfl) (fun _ => rfl) h

end SectionConjecture.LogBound.PlaneAnchor.Relative.CentralStiff
