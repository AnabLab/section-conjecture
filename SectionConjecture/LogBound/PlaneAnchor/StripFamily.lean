import SectionConjecture.LogBound.PlaneAnchor.StripBoundary

/-!
# One regular comparison on a path of the face

At each point use its own local coordinates. The matrix of the turn is
fixed on the entire lifted strip. In these coordinates the regular limit
is independent of the local patches, including at the two ends.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.MarkedStrip

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open Filter Set Matrix
open scoped Topology unitInterval Matrix.Norms.Elementwise

variable {H : Hall} {n : Type} [Fintype n] [DecidableEq n]
    {V : Panel 2 H n} {X : I → Type*} [∀ i, TopologicalSpace (X i)]
    {x : ∀ i, X i} {w : ∀ i, X i → ℂ}

/-- The base of the face need not stay fixed in any chart. The open-strip
location and the limit in each chart must refer to the same lift. -/
theorem along_path (S : ∀ i, MarkedStrip V (x i) (w i))
    (overlap : ConstantChanges V) (hp : Continuous (fun a => (V.P a).val))
    {δ : I} (hδ : 0 < δ) (m : (I × I) × I → H.Mark)
    (hm : ContinuousOn m ((univ ×ˢ Ioo 0 δ) ×ˢ univ))
    (hl : ∀ v : I × I, v.2 ∈ Ioo 0 δ → H.loc (m (v, 0)) = H.loc (m (v, 1)))
    (W : I → Set (I × I)) (hw : ∀ i, IsConnected (W i))
    (near : ∀ i, W i ∈ 𝓝[univ ×ˢ Ioi 0] (i, (0 : I)))
    (inside : ∀ i, W i ⊆ univ ×ˢ Ioo 0 δ)
    (P : ∀ i, (S i).Patch m (W i)) (z : I × I → ℂ)
    (hz : ∀ i v, v ∈ W i → (P i).z (v, 0) = z v)
    (hy : ∀ i, Tendsto (fun v => (P i).y (v, 0)) (𝓝[univ ×ˢ Ioi 0] (i, (0 : I))) (𝓝 (x i))) :
    ∃ (D : GL n ℚ) (B : I → GL n ℚ),
      (D.val - 1) * (D.val - 1) = 0 ∧
      (∀ v : I × I, v.2 ∈ Ioo 0 δ → ∃ e, V.shift (m (v, 0)) (m (v, 1)) e = D) ∧
      ∀ i,
        (∀ v ∈ W i, ∃ e, V.shift (m (v, 0)) ((S i).mark ((P i).y (v, 0)) (z v)) e = B i) ∧
        (1 + (S i).N) * (B i).val = (B i).val * D.val ∧
        Tendsto (untwisted V D m z) (𝓝[univ ×ˢ Ioi 0] (i, (0 : I)))
          (𝓝 ((B i).inv.map (algebraMap ℚ ℂ) * (S i).U (x i))) := by
  obtain ⟨D, hd⟩ := Transport.strip_turn V hδ m hm hl
  have cont (i : I) : ContinuousOn (fun v => (V.P (m v)).val) (W i ×ˢ univ) :=
    (hp.comp_continuousOn hm).mono (fun _ h => ⟨inside i h.1, h.2⟩)
  choose B hB using fun i => (P i).boundary (hw i) (cont i) overlap D
    (fun v hv => hd v (inside i hv).2) z (hz i) (near i) (hy i)
  exact ⟨D, B, (hB 0).2.2.1, hd, fun i => ⟨(hB i).1, (hB i).2.1, (hB i).2.2.2⟩⟩

end SectionConjecture.LogBound.PlaneAnchor.MarkedStrip
