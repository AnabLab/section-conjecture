import SectionConjecture.LogBound.PlaneAnchor.ModelMap

/-!
# The moving box as a closed patch of the pullback

Keep the interval coordinate in the range test. The affine point need
only belong to the closed patch in its own fibre, including time zero.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.Node

open Metric Set Topology
open scoped unitInterval

/-- The equation of the moving box is closed inside two compact discs
times the closed parameter interval. -/
theorem isCompact_radialUnit (w : ℂ) (d : ℕ) (a b : ℝ) (h : C(I, ℂ)) :
    IsCompact (radialUnit w d a b h) := by
  let D := closedBall (0 : ℂ) a ×ˢ (closedBall (0 : ℂ) b ×ˢ (univ : Set I))
  let Z := {z : ℂ × ℂ × I | z.1 * z.2.1 = w * (z.2.2 : ℂ) ^ d * h z.2.2}
  have hc : IsCompact D :=
    (isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod isCompact_univ)
  have hz : IsClosed Z := by
    unfold Z
    apply isClosed_eq <;> fun_prop
  have eq : radialUnit w d a b h = D ∩ Z := by
    ext z
    simp only [radialUnit, D, Z, mem_inter_iff, mem_prod, mem_ofPred_eq,
      mem_closedBall_zero_iff, mem_univ, and_true, and_assoc]
  rw [eq]
  exact hc.inter_right hz

namespace Chart.Cuts

variable {S G E X : Type} [NormedAddCommGroup S] [NormedAddCommGroup G]
    [NormedSpace ℂ S] [NormedSpace ℂ G] [TopologicalSpace X]
    {F : Pencil S G} {A : E → Chart S G} {U K : Set (S × G × ℂ)} {r : ℝ}
    {u v : E → ℂ} {π : X → S × G × ℂ} {j : C(F.locus U, X)}
    (H : Cuts F A U K r u v) (e : E) {p : S} {g : G} {w : ℂ} {h : C(I, ℂ)}
    (hk : ∀ t, rayParameter p g w t ∈ K)
    (hh : ∀ t, h t = (A e).h (rayParameter p g w t))
    (base : ∀ a, π (j a) = a.val.1)

/-- The whole closed patch in each fibre lies in the moving box. -/
theorem mem_range_modelMap (q : {q : X × I // π q.1 = rayParameter p g w q.2}) :
    q ∈ range (H.modelMap e hk hh base) ↔
      ∃ z : F.locus U, j z = q.val.1 ∧ z.val.2 ∈ (A e).patch F z.val.1 (u e) (v e) := by
  constructor
  · rintro ⟨a, rfl⟩
    let z := H.modelAffine e hk hh a
    have hb : ‖(a.val.1, a.val.2.1)‖ ≤ r := by
      rw [Prod.norm_def]
      exact max_le (a.property.1.trans (H.below e).le) (a.property.2.1.trans (H.above e).le)
    have hc : (A e).uv (z.val.1, z.val.2) = (a.val.1, a.val.2.1) :=
      (H.windows.window e _ (H.sub (hk a.val.2.2))).right _ hb
    refine ⟨z, rfl, z.property.2, ?_, ?_⟩
    · exact congrArg (fun x => (A e).xy (z.val.1, x)) hc
    · rw [hc]
      exact ⟨a.property.1, a.property.2.1⟩
  · rintro ⟨z, hz, hp⟩
    have hy : z.val.1 = rayParameter p g w q.val.2 :=
      (base z).symm.trans ((congrArg π hz).trans q.property)
    let x := (A e).uv z.val
    have hw : x.1 * x.2 = z.val.1.2.2 * (A e).h z.val.1 :=
      (H.windows.window e _ z.property.1).patch_product (H.below e).le (H.above e).le hp
    rw [hy, ← hh] at hw
    have ha : (x.1, x.2, q.val.2) ∈ radialUnit w 1 ‖u e‖ ‖v e‖ h := by
      refine ⟨hp.2.2.1, hp.2.2.2, hw.trans ?_⟩
      change (q.val.2 : ℂ) * w * h q.val.2 = w * (q.val.2 : ℂ) ^ 1 * h q.val.2
      rw [pow_one, mul_comm w]
    let a : radialUnit w 1 ‖u e‖ ‖v e‖ h := ⟨(x.1, x.2, q.val.2), ha⟩
    have he : H.modelAffine e hk hh a = z := by
      apply Subtype.ext
      change (rayParameter p g w q.val.2, (A e).xy (rayParameter p g w q.val.2, x)) = z.val
      rw [← hy]
      exact Prod.ext rfl hp.2.1
    exact ⟨a, Subtype.ext (Prod.ext ((congrArg j he).trans hz) rfl)⟩

/-- The placed closed model embeds in the pullback along the ray. -/
theorem modelMap_isEmbedding [T2Space X] (hj : Function.Injective j) :
    IsEmbedding (H.modelMap e hk hh base) := by
  let : CompactSpace (radialUnit w 1 ‖u e‖ ‖v e‖ h) :=
    isCompact_iff_compactSpace.mp (isCompact_radialUnit w 1 ‖u e‖ ‖v e‖ h)
  exact ((H.modelMap e hk hh base).continuous.isClosedEmbedding
    (H.modelMap_injective e hk hh base hj)).isEmbedding

end Chart.Cuts
end SectionConjecture.LogBound.PlaneAnchor.Node
