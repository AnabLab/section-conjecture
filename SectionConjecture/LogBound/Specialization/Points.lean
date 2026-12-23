import SectionConjecture.LogBound.Specialization.Model

/-!
# The same original point in the algebraic closure and on the graph

The open in Lemma 12.2 (`lem:equations`) is a condition on
the original model. Evaluation at a closed point commutes with
extending its field. Every sufficiently late distinguished graph
meets that same open with its given coordinates.
-/

open SAV Filter Topology OAI.NumberTheory.Transcendence.Arith

namespace SectionConjecture.LogBound.Counterexample

open AV Vertical Projection.Geometry Coordinates Equations Division Complexity JetHeight

noncomputable section

variable {k : Type} [Field k] [CharZero k] {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {o : x.Original} {c : x.Coordinates}
  {P : Projector G p} {l : o.Charts P} {s : l.Multiple}
  {σ ρ : Type} {u : σ → l.T.R} {z : ρ → l.T.R} {T : Tower l.sectionAtZero u}
  {a : Rate T.forms} {K : IntermediateField ℚ k} {e : ℕ}

namespace Original.Charts.Multiple.Ring

attribute [local instance] completedAlgebra

namespace ListOnOpen

variable {D : s.Ring c} (B : D.ListOnOpen z a K e)

include B in
/-- Compatibility of the extension with all further embeddings. -/
theorem compatible {M N : Type} [Field M] [Algebra k M] [Field N] [Algebra k N]
    (f : M →ₐ[k] N) (g : D.S →ₐ[k] M) (g' : D.S →ₐ[k] N)
    (hg : D.restrict g B.avoid ≠ 0) (h : D.restrict g' = f.comp (D.restrict g)) :
    g' = f.comp g := by
  have hu := B.extends_point (f.comp (D.restrict g)) ((map_ne_zero_iff f f.injective).mpr hg)
  exact hu.unique h rfl

/-- All sufficiently late distinguished graphs meet the common
open, even with additional proximity conditions on the same sheet. -/
theorem graphs (b : c.Prepared o.I.u) (W : Set (D.S → ℂ_[p]))
    (hW : W ∈ 𝓝 (completion k p ∘ D.S.val)) :
    ∀ᶠ n in atTop, ∃ C : D.Centre b n,
      (b.model.graph n).val ∘ C.eval ∈ W ∧ D.restrict C.eval B.avoid ≠ 0 ∧
      D.restrict C.eval ∘ Specialization.input k (c.entries o) = b.model.coord n ∧
      B.list.Valid (D.evaluate C.eval z) := by
  let t := Subalgebra.inclusion D.input B.avoid
  have hn : D.S.val t ≠ 0 := fun h => B.nz (Subtype.ext h)
  have he := D.nonzero (fun _ : Unit => t) (fun _ => hn)
  filter_upwards [D.centres b (inter_mem hW he)] with n h
  obtain ⟨C, hw, hv⟩ := h
  have hd : D.restrict C.eval B.avoid ≠ 0 := by
    intro hz
    exact hv () ((congrArg (b.model.graph n).val hz).trans (map_zero _))
  refine ⟨C, hw, hd, ?_, B.valid _ hd⟩
  funext j
  exact Graph.Matches.input _ C.matchInput j (D.input
    (Algebra.subset_adjoin (Set.mem_range_self j)))

end ListOnOpen

end Original.Charts.Multiple.Ring
end
end SectionConjecture.LogBound.Counterexample
