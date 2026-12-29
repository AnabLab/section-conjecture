import SectionConjecture.LogBound.PlaneAnchor.ClosedCut

/-!
# The exterior in one fibre

Restrict the deletion in normalized coordinates to the chosen fibre.
This identifies the range needed for either inclusion in `placed_inputs`.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.Node.Chart

open Set

variable {S G E X Y O : Type} [NormedAddCommGroup S] [NormedAddCommGroup G]
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace O]
    {F : Pencil S G} {U K : Set (S × G × ℂ)} {y : S × G × ℂ} {r : ℝ}
    {A : E → Chart S G} {u v : E → ℂ}
    {j : C(F.locus U, X)} {p : X → S × G × ℂ}

/-- An exterior cut in the total family deletes exactly the strict affine
patches in a fibre, retaining both boundary circles. -/
theorem cut_fibre_range (hj : Function.Injective j) (base : ∀ z, p (j z) = z.val.1)
    (hu : ∀ e, u e ≠ 0) (hv : ∀ e, v e ≠ 0) (bu : ∀ e, ‖u e‖ < r) (bv : ∀ e, ‖v e‖ < r)
    (hy : y ∈ U) (hK : y ∈ K)
    (i : C(Y, X)) (hi : Function.Injective i) (proj : ∀ t, p (i t) = y)
    (k : C(F.fibre y, Y)) (inc : ∀ a, i (k a) = j (Pencil.insert (F := F) hy a))
    (old : C(O, Y)) (cut : ∀ t, t ∈ range old ↔ i t ∈ (p ⁻¹' K) \
      ⋃ e, {x | x ∈ (A e).region j r ∧ ‖(A e).coordinates j (u e) (v e) x‖ < 1}) :
    range old = (⋃ e, k '' (A e).strictPatch F y (u e) (v e))ᶜ := by
  have lift (z : F.locus U) (h : z.val.1 = y) :
      ∃ a : F.fibre y, Pencil.insert (F := F) hy a = z := by
    obtain ⟨⟨s, x⟩, _hs, hx⟩ := z
    change s = y at h
    subst s
    exact ⟨⟨x, hx⟩, rfl⟩
  ext t
  rw [cut t, mem_sdiff, mem_preimage, proj, and_iff_right hK, mem_compl_iff]
  apply not_congr
  rw [mem_iUnion, mem_iUnion]
  refine exists_congr fun e => ?_
  rw [region_strict hj (hu e) (hv e) (bu e) (bv e) (A e)]
  have restrict (a : F.fibre y) := insert_mem_strictLocus (A := A e) (u := u e)
    (v := v e) (F := F) hy a
  constructor
  · rintro ⟨z, hz, hzt⟩
    have h := (base z).symm.trans ((congrArg p hzt).trans (proj t))
    obtain ⟨a, rfl⟩ := lift z h
    exact ⟨a, (restrict a).mp hz, hi ((inc a).trans hzt)⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨Pencil.insert (F := F) hy a, (restrict a).mpr ha, (inc a).symm⟩

end SectionConjecture.LogBound.PlaneAnchor.Node.Chart
