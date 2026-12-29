import SectionConjecture.LogBound.PlaneAnchor.PencilSweep
import SectionConjecture.LogBound.PlaneAnchor.WaistChart
import SectionConjecture.LogBound.PlaneAnchor.CollarFixed

/-!
# The circle test on a nearby fibre of the pencil

The fibre is allowed its own topology and coordinates, as long as
its identification with the level set in the pencil is an embedding.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.PlaneAnchor.Fermat

open Metric Smoothing OAI.NumberTheory.Transcendence Betti
open scoped unitInterval

/-- Change the presentation of a continuous map through an embedding. -/
theorem factor_map {X Y D : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace D] (j : C(Y, X)) (hj : Topology.IsEmbedding j)
    (f : C(D, X)) (hf : ∀ b, f b ∈ Set.range j) :
    ∃ g : C(D, Y), ∀ b, j (g b) = f b := by
  choose g h using hf
  exact ⟨⟨g, hj.continuous_iff.mpr
    (show Continuous (j ∘ g) by rw [show j ∘ g = f from funext h]; exact f.continuous)⟩, h⟩

variable {d : ℕ} {a : ℂ} {r s : ℝ} {Y : Type} [TopologicalSpace Y]
  {e : OpenPartialHomeomorph (Pencil d a) (ℂ × ℂ)}
  {j : C(Y, Pencil d a)}

/-- The chart and the abstract fibre refer to exactly the same level set. -/
structure InFibre (e : OpenPartialHomeomorph (Pencil d a) (ℂ × ℂ))
    (r s : ℝ) (j : C(Y, Pencil d a)) : Prop where
  radius : 0 < r
  pos : 0 < s
  small : s < r ^ 2
  into : closedBall 0 r ⊆ e.target
  prod : ∀ x ∈ e.source, time x = (e x).1 * (e x).2
  emb : Topology.IsEmbedding j
  time_eq : ∀ y, time (j y) = (s : ℂ)
  full : ∀ x, time x = (s : ℂ) → x ∈ Set.range j

namespace InFibre

variable (h : InFibre e r s j)
include h

/-- In this collar the first component alone distinguishes points. -/
theorem first_inj {x y : Y} (hx : j x ∈ filled e r) (hy : j y ∈ filled e r)
    (eq : (e (j x)).1 = (e (j y)).1) : x = y := by
  have ax := ((mem_filled e h.into).mp hx).1
  have ay := ((mem_filled e h.into).mp hy).1
  apply h.emb.injective
  apply e.injOn ax ay
  refine Prod.ext eq ?_
  have px := (h.prod _ ax).symm.trans (h.time_eq x)
  have py := (h.prod _ ay).symm.trans (h.time_eq y)
  have hn : (s : ℂ) ≠ 0 := by exact_mod_cast h.pos.ne'
  apply mul_left_cancel₀ (left_ne_zero_of_mul (px.trans_ne hn))
  rw [px, eq, py]

/-- Place the full closed annulus in the given fibre and retain all chart values. -/
theorem put {D : Type} [TopologicalSpace D] (F : C(D, ℂ × ℂ))
    (hF : Set.range F = {q : ℂ × ℂ | q.1 * q.2 = (s : ℂ) ∧ ‖q‖ ≤ r}) :
    ∃ f : C(D, Y), (∀ b, j (f b) = e.symm (F b)) ∧
      (∀ b, e (j (f b)) = F b) ∧ Set.range f = j ⁻¹' filled e r := by
  have hv (b : D) : (F b).1 * (F b).2 = (s : ℂ) ∧ ‖F b‖ ≤ r := by
    show F b ∈ {q : ℂ × ℂ | q.1 * q.2 = (s : ℂ) ∧ ‖q‖ ≤ r}
    rw [← hF]
    exact Set.mem_range_self _
  have hm (b : D) : F b ∈ e.target := h.into (by simpa using (hv b).2)
  let q : C(D, Pencil d a) := ⟨e.symm ∘ F,
    continuous_iff_continuousAt.mpr fun b =>
      (e.symm.continuousAt (hm b)).comp (f := F) F.continuous.continuousAt⟩
  have hq (b : D) : q b ∈ Set.range j := by
    apply h.full
    change time (e.symm (F b)) = _
    rw [h.prod _ (e.map_target (hm b)), e.right_inv (hm b)]
    exact (hv b).1
  obtain ⟨f, hf⟩ := factor_map j h.emb q hq
  refine ⟨f, hf, fun b => (congrArg e (hf b)).trans (e.right_inv (hm b)), ?_⟩
  ext x
  change x ∈ Set.range f ↔ j x ∈ filled e r
  constructor
  · rintro ⟨b, rfl⟩
    rw [hf]
    exact ⟨F b, by simpa using (hv b).2, rfl⟩
  · intro hx
    obtain ⟨he, hr⟩ := (mem_filled e h.into).mp hx
    have hm' : e (j x) ∈ Set.range F := by
      rw [hF]
      exact ⟨(h.prod _ he).symm.trans (h.time_eq x), hr⟩
    obtain ⟨b, hb⟩ := hm'
    refine ⟨b, h.emb.injective ((hf b).trans ?_)⟩
    exact (congrArg e.symm hb).trans (e.left_inv he)

/-- The final map of the sweep transports the collar in its angular coordinate. -/
theorem on_cylinder (M : Sweep e r s j) (T : C(Y, Y))
    (final : ∀ y, j (T y) = M.F (1, y))
    (b : C(I, ℝ)) (hb : ∀ i, 0 < b i) (f : C(I × Circle, Y))
    (hmem : ∀ w, j (f w) ∈ filled e r)
    (hfst : ∀ i z, (e (j (f (i, z)))).1 = (b i : ℂ) * (z : ℂ)) :
    ∀ (i : I) (z : Circle),
      T (f (i, z)) = f (i, z * Circle.exp (2 * Real.pi * M.ρ (b i))) := by
  intro i z
  obtain ⟨mem, eq⟩ := M.turn (f (i, z)) (hmem _)
  refine h.first_inj (by rw [final]; exact mem) (hmem _) ?_
  rw [final, eq, hfst, hfst, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (hb i), Circle.coe_mul, mul_assoc]

end InFibre
end SectionConjecture.LogBound.PlaneAnchor.Fermat
