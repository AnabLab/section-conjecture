import SectionConjecture.LogBound.PlaneAnchor.StripPatch
import SectionConjecture.LogBound.PlaneAnchor.StripTurn

/-!
# Regular periods along a path in the face

The limit below is two-dimensional. In particular it permits changes of
the base and the free coefficients while the ray parameter goes to zero.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.MarkedStrip

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open Filter Matrix Set
open scoped Topology unitInterval Matrix.Norms.Elementwise

variable {H : Hall} {n : Type} [Fintype n] [DecidableEq n]
    {X : Type*} [TopologicalSpace X] {V : Panel 2 H n} {x : X} {w : X → ℂ}
    {S : MarkedStrip V x w}
    {m : (I × I) × I → H.Mark} {W : Set (I × I)}

/-- Remove the logarithm using the turn of the transported marking. -/
def untwisted (V : Panel 2 H n) (D : GL n ℚ) (m : (I × I) × I → H.Mark)
    (z : I × I → ℂ) (v : I × I) :=
  (1 - z v • (D.val - 1).map (algebraMap ℚ ℂ)) * (V.P (m (v, 0))).val

/-- One fixed correction relates the strip to this chart and identifies
the limit even for approaches with varying base point. -/
theorem Patch.boundary (P : S.Patch m W) (hw : IsConnected W)
    (hm : ContinuousOn (fun v => (V.P (m v)).val) (W ×ˢ univ))
    (overlap : ConstantChanges V) (D : GL n ℚ)
    (hd : ∀ v ∈ W, ∃ e, V.shift (m (v, 0)) (m (v, 1)) e = D)
    (z : I × I → ℂ) (hz : ∀ v ∈ W, P.z (v, 0) = z v)
    {i : I} (near : W ∈ 𝓝[univ ×ˢ Ioi 0] (i, (0 : I)))
    (hy : Tendsto (fun v => P.y (v, 0)) (𝓝[univ ×ˢ Ioi 0] (i, (0 : I))) (𝓝 x)) :
    ∃ B : GL n ℚ,
      (∀ v ∈ W, ∃ e, V.shift (m (v, 0)) (S.mark (P.y (v, 0)) (z v)) e = B) ∧
      (1 + S.N) * B.val = B.val * D.val ∧
      (D.val - 1) * (D.val - 1) = 0 ∧
      Tendsto (untwisted V D m z) (𝓝[univ ×ˢ Ioi 0] (i, (0 : I)))
        (𝓝 (B.inv.map (algebraMap ℚ ℂ) * S.U x)) := by
  have : NeBot (𝓝[univ ×ˢ Ioi 0] (i, (0 : I))) := by
    rw [nhdsWithin_prod_eq, nhdsWithin_univ]
    have := nhdsGT_neBot_of_exists_gt ⟨1, (zero_lt_one : (0 : I) < 1)⟩
    infer_instance
  obtain ⟨B, hb⟩ := P.change hw hm overlap
  have eq (v) (hv : v ∈ W) :
      ∃ e, V.shift (m (v, 0)) (S.mark (P.y (v, 0)) (z v)) e = B := by
    rw [← hz v hv]
    exact (hb v hv).1
  refine ⟨B, eq, S.corrected_limit hy (z := z) ?_ (fun v => m (v, 0))
    (fun v => m (v, 1)) B D ?_ ?_ ?_⟩
  · filter_upwards [near] with v hv
    rw [← hz v hv]
    exact P.time _ ⟨hv, mem_univ _⟩
  · exact Eventually.mono near hd
  · exact Eventually.mono near eq
  · filter_upwards [near] with v hv
    rw [← hz v hv]
    exact (hb v hv).2

end SectionConjecture.LogBound.PlaneAnchor.MarkedStrip
