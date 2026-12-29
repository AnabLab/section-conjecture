import SectionConjecture.LogBound.PlaneAnchor.PencilTotal
import SectionConjecture.LogBound.PlaneAnchor.CutProduct

/-!
# The affine inclusion of the original pencil

The projection into the total space retains the projective representative.
The central exterior avoids every listed node, including the tree edge.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneEquation

open AlgebraicGeometry Set Topology Smoothing.Exterior Node
open PSpace (Rep InChart normVec)
open OAI.NumberTheory.Transcendence.Analytic

variable {S G E : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
    [NormedAddCommGroup G] [NormedSpace ℂ G] {U : Set (S × G × ℂ)}
    {F : Pencil S G} {d : ℕ} {c : S × G × ℂ → Terms d → ℂ}

/-- A completed plane family with fixed readings in the two affine charts. -/
structure Completion (F : Pencil S G) (U : Set (S × G × ℂ))
    (c : S × G × ℂ → Terms d → ℂ) where
  P : PlaneCover (fun x : total U c => x.val.1) Bool
  affine : P.equation false = F.equation
  eq : ∀ i t, P.equation i t = MvPolynomial.eval (triple i t.2) (form (c t.1))
  src : ∀ i, (P.chart i).source = {x | InChart x.val.2 (patchIndex i)}
  tgt : ∀ i, (P.chart i).target = {t | t.val.1 ∈ U}
  read : ∀ i x, x ∈ (P.chart i).source → (P.chart i x).val =
    (x.val.1, normVec (patchIndex i) x.val.2 (patchIndex (!i)), normVec (patchIndex i) x.val.2 0)

namespace Completion

variable (C : Completion F U c)

/-- The analytic locus is the entire target of the first chart. -/
def target : ↥(F.locus U) ≃ₜ (C.P.chart false).target where
  toFun z := ⟨⟨z.val, by rw [C.affine]; exact z.property.2⟩,
    by rw [C.tgt]; exact z.property.1⟩
  invFun z := ⟨z.val.val, by
    have h := (C.tgt false).subset z.property
    exact ⟨h, by rw [← C.affine]; exact z.val.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by exact (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := by exact (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

/-- Affine inclusion with both coordinates unaltered. -/
def j : C(F.locus U, total U c) :=
  ⟨fun z => (C.P.chart false).symm (C.target z).val,
    (C.P.chart false).symm.isOpenEmbedding_restrict.continuous.comp C.target.continuous⟩

theorem embed : IsOpenEmbedding C.j :=
  (C.P.chart false).symm.isOpenEmbedding_restrict.comp C.target.isOpenEmbedding

theorem at_affine (z : F.locus U) :
    C.j z ∈ (C.P.chart false).source ∧ (C.P.chart false (C.j z)).val = z.val :=
  ⟨(C.P.chart false).map_target (C.target z).property,
    congrArg Subtype.val ((C.P.chart false).right_inv (C.target z).property)⟩

theorem base (z : F.locus U) : (C.j z).val.1 = z.val.1 :=
  (C.P.base false _ (C.at_affine z).1).symm.trans (congrArg Prod.fst (C.at_affine z).2)

/-- Exact coordinates for every angular label in the projective model. -/
theorem rep (z : F.locus U) : Rep (C.j z).val.2 (triple false z.val.2) := by
  obtain ⟨h, hv⟩ := C.at_affine z
  rw [C.read false _ h] at hv
  rw [C.src] at h
  have h' : InChart (C.j z).val.2 1 := h
  suffices triple false z.val.2 = normVec 1 (C.j z).val.2 by rw [this]; exact h'.rep
  funext k
  fin_cases k
  · exact (congrArg (fun y => y.2.2) hv).symm
  · exact h'.normVec_self.symm
  · exact (congrArg (fun y => y.2.1) hv).symm

variable {A : E → Node.Chart S G} {K : Set (S × G × ℂ)} {r : ℝ}
    {u v : E → ℂ} {p : S} {g : G} {a : E → S → ℂ × ℂ}

/-- All the singular points disappear under the strict deletions. -/
theorem misses (H : Node.Chart.Cuts F A U K r u v) (ha : ∀ e, (A e).At F p (a e) g)
    {x : total U c} (hx : x ∈ H.exterior (fun t => t.val.1) C.j)
    (hb : x.val.1 = (p, g, 0)) (e : E) : ¬Rep x.val.2 (triple false (a e p)) := by
  intro hr
  let y := (p, g, (0 : ℂ))
  have hxy : (A e).xy (y, 0) = a e p := (ha e).face.self_of_nhds.1
  have hz : (A e).uv (y, a e p) = 0 := by
    rw [← hxy]; exact (ha e).right.self_of_nhds
  have he : F.equation (y, a e p) = 0 := by
    rw [← hxy, (ha e).equation.self_of_nhds]
    simp
  let z : F.locus U := ⟨(y, a e p), by change y ∈ U; unfold y; rw [← hb]; exact x.property.1, he⟩
  have h : C.j z = x := by
    apply Subtype.ext
    exact Prod.ext ((C.base z).trans hb.symm)
      ((CP.proj_of_rep (C.rep z)).symm.trans (CP.proj_of_rep hr))
  apply hx.2
  apply mem_iUnion.mpr
  refine ⟨e, ?_⟩
  rw [Node.Chart.region_strict C.embed.injective (H.left e) (H.right e) (H.below e) (H.above e)]
  refine ⟨z, ?_, h⟩
  have h₁ := norm_pos_iff.mpr (H.left e)
  have h₂ := norm_pos_iff.mpr (H.right e)
  have h₃ : ‖((A e).uv z.val).1‖ < ‖u e‖ := by simpa only [z, hz, Prod.fst_zero, norm_zero] using h₁
  have h₄ : ‖((A e).uv z.val).2‖ < ‖v e‖ := by simpa only [z, hz, Prod.snd_zero, norm_zero] using h₂
  exact ⟨⟨he, by change (A e).xy (y, (A e).uv (y, a e p)) = _; rw [hz]; exact hxy,
    h₃.le, h₄.le⟩, h₃, h₄⟩

end Completion

end SectionConjecture.LogBound.PlaneAnchor.PlaneEquation
