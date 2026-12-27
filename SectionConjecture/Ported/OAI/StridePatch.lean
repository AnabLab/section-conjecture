/-
Copyright (c) 2026 The OAI contributors (openai/math).
Released under Apache 2.0 license as described in the file LICENSE of the OAI package.
-/
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.StepRoutes

/-!
# A patch for distinct points of a local chart

From openai/math at `25d68c071b4859f800ddbe07a3d51f37830104d2`,
`lean/OAI/NumberTheory/Transcendence/PeriodBounds/HodgeBounds/StepRoutesProof.lean`.
The private lemma `tiny` is exposed here under a new name for use in a
simultaneous subdivision. The imported theorem `strides_close` chooses
the subdivision on a single path.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire.ReferenceFeet

open OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds
open Set _root_.Topology Metric Filter

variable {T Y : Type} [TopologicalSpace T] [TopologicalSpace Y]
variable (p : Y → T × ℂ)

variable {p} (hp : IsLocalHomeomorph p)
include hp

theorem stride_patch (x : Y) :
    ∃ S ∈ 𝓝 x, ∀ a ∈ S, ∀ b ∈ S, (p a).2 ≠ (p b).2 → Stride p a b := by
  obtain ⟨e, he, rfl⟩ := hp x
  have ha := e.map_source he
  let x0 := (e x).2
  obtain ⟨A, hA, B, hB, h⟩ := mem_nhds_prod_iff.mp (e.open_target.mem_nhds ha)
  obtain ⟨r, hr, hrB⟩ := Metric.mem_nhds_iff.mp hB
  obtain ⟨S, hS, hs, hx⟩ := mem_nhds_iff.mp (inter_mem (e.open_source.mem_nhds he)
    ((hp.continuous.tendsto x) (prod_mem_nhds hA
      (ball_mem_nhds x0 (show 0 < r/33 by positivity)))))
  refine ⟨S, hs.mem_nhds hx, ?_⟩
  intro a h1 b h2 hne
  have hc : Continuous (fun y => (e y).2) := hp.continuous.snd
  filter_upwards [prod_mem_nhds (hs.mem_nhds h1) (hs.mem_nhds h2),
    (isOpen_ne_fun (hc.comp continuous_fst) (hc.comp continuous_snd)).mem_nhds
      (show (e (a, b).1).2 ≠ _ from hne)]
  rintro ⟨i, j⟩ ⟨hi, hj⟩ hij (ht : (e i).1 = (e j).1)
  have hball : MapsTo (Prod.mk (e i).1) (ball (e i).2 (16 * dist (e i).2 (e j).2)) e.target := by
    intro z hz
    apply h
    refine ⟨(hS hi).2.1, hrB ?_⟩
    have h3 : dist (e i).2 x0 < r/33 := (hS hi).2.2
    have h4 : dist (e j).2 x0 < r/33 := (hS hj).2.2
    rw [mem_ball] at hz
    change dist z x0 < r
    linarith [dist_triangle z (e i).2 x0, dist_triangle_right (e i).2 (e j).2 x0]
  refine ⟨hij, e.symm ∘ Prod.mk (e i).1,
    e.continuousOn_symm.comp (by fun_prop) hball, fun z hz => e.right_inv (hball hz),
    e.left_inv (hS hi).1, ?_⟩
  change e.symm ((e i).1, (e j).2) = j
  rw [ht]
  exact e.left_inv (hS hj).1

end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire.ReferenceFeet
