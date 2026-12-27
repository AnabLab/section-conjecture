import SectionConjecture.LogBound.PlaneAnchor.StripFamily

/-!
# A continuous regular matrix in the strip marking

The local matrices may use different charts at every position. Transport
each to the strip marking with the same correction as on the ray.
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

/-- The two-variable boundary limits give a continuous invertible matrix on
the path. The corrections to the local regular values are the actual
changes of marking along the radial lines through those positions. -/
theorem regular_along_path (S : ∀ i, MarkedStrip V (x i) (w i))
    (overlap : ConstantChanges V) (hp : Continuous (fun a => (V.P a).val))
    {δ : I} (hδ : 0 < δ) (m : (I × I) × I → H.Mark)
    (hm : ContinuousOn m ((univ ×ˢ Ioo 0 δ) ×ˢ univ))
    (hl : ∀ v : I × I, v.2 ∈ Ioo 0 δ → H.loc (m (v, 0)) = H.loc (m (v, 1)))
    (W : I → Set (I × I)) (hw : ∀ i, IsConnected (W i))
    (near : ∀ i, W i ∈ 𝓝[univ ×ˢ Ioi 0] (i, (0 : I)))
    (inside : ∀ i, W i ⊆ univ ×ˢ Ioo 0 δ)
    (P : ∀ i, (S i).Patch m (W i)) (z : I × I → ℂ)
    (hz : ∀ i v, v ∈ W i → (P i).z (v, 0) = z v)
    (hy : ∀ i, Tendsto (fun v => (P i).y (v, 0)) (𝓝[univ ×ˢ Ioi 0] (i, (0 : I))) (𝓝 (x i)))
    (u : I → GL n ℂ) (hu : ∀ i, (u i).val = (S i).U (x i))
    (limits : ∀ (f : I × I → Matrix n n ℂ) (v : I → Matrix n n ℂ),
      (∀ i, Tendsto f (𝓝[univ ×ˢ Ioi 0] (i, (0 : I))) (𝓝 (v i))) → Continuous v) :
    ∃ (R : I → GL n ℂ) (B : I → GL n ℚ),
      (Continuous fun i => (R i).val) ∧
      (∀ i, (B i).val.map (algebraMap ℚ ℂ) * (R i).val = (u i).val) ∧
      ∀ i, ∀ᶠ t in 𝓝[>] (0 : I), ∃ e,
        V.shift (m ((i, t), 0)) ((S i).mark ((P i).y ((i, t), 0)) (z (i, t))) e = B i := by
  obtain ⟨D, B, _, _, hB⟩ := along_path S overlap hp hδ m hm hl W hw near inside P z hz hy
  let C i := GeneralLinearGroup.map (algebraMap ℚ ℂ) (B i)
  refine ⟨fun i => (C i)⁻¹ * u i, B, limits (untwisted V D m z) _ ?_, ?_, ?_⟩
  · intro i
    change Tendsto _ _ (𝓝 ((B i).inv.map (algebraMap ℚ ℂ) * (u i).val))
    rw [hu]
    exact (hB i).2.2
  · intro i
    change (C i).val * ((C i).inv * (u i).val) = _
    rw [← Matrix.mul_assoc, (C i).val_inv, Matrix.one_mul]
  · intro i
    have ht : Tendsto (fun t : I => (i, t)) (𝓝[>] 0) (𝓝[univ ×ˢ Ioi 0] (i, (0 : I))) := by
      rw [nhdsWithin_prod_eq, nhdsWithin_univ]
      exact tendsto_const_nhds.prodMk tendsto_id
    exact (ht.eventually (near i)).mono fun t h => (hB i).1 _ h

end SectionConjecture.LogBound.PlaneAnchor.MarkedStrip
