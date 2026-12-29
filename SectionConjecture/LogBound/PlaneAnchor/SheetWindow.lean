import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux.Sector
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Algebra.Module.LocallyConvex

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Transport

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open Set Topology
open scoped unitInterval

variable {S G : Type}

/-- Points of the chart with a choice of logarithm of transverse time. -/
def sheetDomain (V : Set (S × G × ℂ)) : Set ((S × G × ℂ) × ℂ) :=
  {u | u.1 ∈ V ∧ Puiseux.q u.2 = u.1.2.2}

/-- Over a product window, forgetting the transverse time identifies the logarithmic
domain with the product of the two base factors and the preimage of the transverse one. -/
private def sheetHomeomorph [TopologicalSpace S] [TopologicalSpace G]
    (A : Set S) (B : Set G) (W : Set ℂ) :
    sheetDomain (A ×ˢ B ×ˢ W) ≃ₜ ↥(A ×ˢ B ×ˢ (Puiseux.q ⁻¹' W)) where
  toFun u := ⟨(u.1.1.1, u.1.1.2.1, u.1.2), u.2.1.1, u.2.1.2.1,
    show Puiseux.q u.1.2 ∈ W from u.2.2 ▸ u.2.1.2.2⟩
  invFun c := ⟨((c.1.1, c.1.2.1, Puiseux.q c.1.2.2), c.1.2.2), c.2, rfl⟩
  left_inv u := Subtype.ext (Prod.ext (Prod.ext rfl (Prod.ext rfl u.2.2)) rfl)
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Shrink a chart once for every lift. Its logarithmic domain supports
a continuous lift through a prescribed mark. All real translations of
logarithmic time and the straight segment between any two lifts stay
in this same domain, with the transverse coordinate exponentiated. -/
theorem sheet_window [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {p : S} {g : G} {U : Set (S × G × ℂ)} (hU : U ∈ 𝓝 (p, g, (0 : ℂ))) :
    ∃ V : Set (S × G × ℂ), IsOpen V ∧ V ∈ 𝓝 (p, g, (0 : ℂ)) ∧ V ⊆ U ∧
      SimplyConnectedSpace (sheetDomain V) ∧ LocallyPathConnectedSpace (sheetDomain V) ∧
      (∀ y z, (y, z) ∈ sheetDomain V → ∀ r : ℝ,
        ((y.1, y.2.1, y.2.2 * Puiseux.q r), z + (r : ℂ)) ∈ sheetDomain V) ∧
      ∀ y z y' z', (y, z) ∈ sheetDomain V → (y', z') ∈ sheetDomain V →
        ∃ γ : Path y y', ∀ t : I, (γ t, Path.segment z z' t) ∈ sheetDomain V ∧
          (γ t).1 = Path.segment y.1 y'.1 t ∧
          (γ t).2.1 = Path.segment y.2.1 y'.2.1 t := by
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.mp hU
  rw [← ball_prod_same, ← ball_prod_same] at hεU
  have hsec : Puiseux.q ⁻¹' Metric.ball (0 : ℂ) ε = Puiseux.sector ε :=
    Set.ext fun _ => mem_ball_zero_iff
  have hW : Convex ℝ (Puiseux.q ⁻¹' Metric.ball (0 : ℂ) ε) := hsec ▸ Puiseux.sector_convex hε
  have hC := (convex_ball p ε).prod ((convex_ball g ε).prod hW)
  have := hC.contractibleSpace <| (Metric.nonempty_ball.2 hε).prod <|
    (Metric.nonempty_ball.2 hε).prod (hsec ▸ Puiseux.sector_nonempty hε)
  have := hC.locallyPathConnectedSpace
  let e := sheetHomeomorph (Metric.ball p ε) (Metric.ball g ε) (Metric.ball (0 : ℂ) ε)
  have := e.contractibleSpace
  refine ⟨_, Metric.isOpen_ball.prod (Metric.isOpen_ball.prod Metric.isOpen_ball),
    prod_mem_nhds (Metric.ball_mem_nhds p hε)
      (prod_mem_nhds (Metric.ball_mem_nhds g hε) (Metric.ball_mem_nhds 0 hε)), hεU,
    inferInstance, e.symm.locallyPathConnectedSpace, ?_, ?_⟩
  · rintro ⟨s, h, w⟩ z ⟨⟨h1, h2, h3⟩, (rfl : Puiseux.q z = w)⟩ r
    refine ⟨⟨h1, h2, ?_⟩, Puiseux.q_add z r⟩
    simpa [Puiseux.norm_q] using h3
  · rintro ⟨s, h, w⟩ z ⟨s', h', w'⟩ z' ⟨⟨h1, h2, h3⟩, (rfl : Puiseux.q z = w)⟩
      ⟨⟨h1', h2', h3'⟩, (rfl : Puiseux.q z' = w')⟩
    refine ⟨(Path.segment s s').prod ((Path.segment h h').prod
      ((Path.segment z z').map Puiseux.continuous_q)), fun t => ⟨⟨⟨?_, ?_, ?_⟩, rfl⟩, rfl, rfl⟩⟩
    · exact (convex_ball p ε).lineMap_mem h1 h1' t.2
    · exact (convex_ball g ε).lineMap_mem h2 h2' t.2
    · exact hW.lineMap_mem h3 h3' t.2

end SectionConjecture.LogBound.PlaneAnchor.Transport
