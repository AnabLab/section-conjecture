import SectionConjecture.LogBound.SmallDivision.Patch
import SectionConjecture.LogBound.Extension.Input

/-!
# Global coordinates from a single good embedding

On the event (12.4) (`eq:gridpoints`) the local value of the
algebraic division point is known. Descend its coordinates once.
They work on every event, including those at other embeddings.
-/

open SAV Filter Topology
open scoped TensorProduct

namespace SectionConjecture.LogBound.SmallDivision

open AV AV.Local

noncomputable section

variable {k : Type} [Field k] {L : Type} [NormedField L] [Algebra k L]
  {G : AbVar k} {O : OriginChart G}

open Division Vertical

variable {M : Type} [Field M] [Algebra k M] {σ : Type} {n : ℕ}
  {V : Family G n} {s : V.Normalized O} {u : σ → O.R} {T : Tower s u}

namespace Patch

variable [IsUltrametricDist L] (W : Patch T L)

/-- The field of definition of the marked point suffices for all
its chart coordinates. -/
theorem lift (e : M →ₐ[k] L) (P : G.Point M) (x : W.ball.Point)
    (h : G.map e P = O.toChart.point x.val) :
    ∃ q : O.R →ₐ[k] M, O.toChart.point q = P ∧ e.comp q = x.val ∧ ∀ r, T.Allowed r q := by
  let f := e.equivFieldRange
  have he : e.fieldRange.val.comp f.toAlgHom = e := rfl
  have hp : O.toChart.point x.val = G.map e.fieldRange.val (G.map f.toAlgHom P) := by
    rw [← G.map_comp, he, h]
  obtain ⟨g, hg, _⟩ := chart_over e.fieldRange x.val _ hp
  let q := f.symm.toAlgHom.comp g
  have hq : O.toChart.point q = P := by
    have hi : f.symm.toAlgHom.comp f.toAlgHom = AlgHom.id k M :=
      AlgHom.ext fun a => f.symm_apply_apply a
    rw [show q = f.symm.toAlgHom.comp g from rfl, ← O.toChart.map_point, hg,
      ← G.map_comp, hi, G.map_id]
  have hq' : e.comp q = x.val := O.toChart.point_injective (by
    rw [← O.toChart.map_point, hq, h])
  refine ⟨q, hq, hq', fun r => W.allowed_of_map e r q ?_⟩
  rw [hq']
  exact x.property

/-- For a single global point choose its chart coordinates before
testing any further embeddings or translations. -/
theorem simultaneous (P : G.Point M) (h : ∃ (e : M →ₐ[k] L) (x : W.ball.Point),
    G.map e P = O.toChart.point x.val) :
    ∃ q : O.R →ₐ[k] M, O.toChart.point q = P ∧ (∀ r, T.Allowed r q) ∧
      ∀ (e : M →ₐ[k] L) (x : O.R →ₐ[k] L), G.map e P = O.toChart.point x → e.comp q = x := by
  obtain ⟨e, x, hx⟩ := h
  obtain ⟨q, hq, _, hv⟩ := W.lift e P x hx
  refine ⟨q, hq, hv, fun b y hy => O.toChart.point_injective ?_⟩
  rw [← O.toChart.map_point, hq, hy]

end Patch

end
end SectionConjecture.LogBound.SmallDivision
