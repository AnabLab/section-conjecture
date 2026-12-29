import SectionConjecture.LogBound.TorusSelection.ArcCharts
import SectionConjecture.LogBound.TorusExpansion.TapeHalf

/-!
# A horizontal-first Lie frame before the choice of scale

The chart fixes both the basis and its ordered slots. Every source with
this chart uses the same reindexing of the primitive, and the last half
of the basis remains vertical on every model to which it descends.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TorusExpansion

open SAV AV Vertical AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open Counterexample Counterexample.Coordinates

attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {k : Type} [Field k] [CharZero k] {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)]
    {G : AbVar k} {X : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
    {x : Counterexample G X m y} {o : x.Original} {P : Projector G p} {l : o.Charts P}
    {ι : Type} {z : ι → l.T.R}

set_option maxHeartbeats 400000 in
/-- The ordered Lie slots are chosen once, before any clearing factor or descent. -/
theorem ArcChart.ordered_frame (C : ArcChart l z) (σ : k →+* ℂ) :
    ∃ (D₀ : Module.Basis (Fin (2 * P.a)) k l.φ.W.E.total.ratLie)
      (lie₀ : Fin (2 * P.a) ↪ ι ⊕ Fin P.a),
      (∀ {F : Type} [Field F] {v : Sp k ⟶ Sp F} {Y : AGp (Sp F)} {B : Y.VecExt}
        {a : AGp.Cart v (Vertical.model (Projection.Geometry.target P)) Y}
        {c : AGp.Cart v l.φ.W.E.total B.total},
        c.Comm a l.φ.W.E.p B.p → ∀ {d : Module.Basis (Fin (2 * P.a)) F B.total.ratLie},
        c.liftBasis d = D₀ → ∀ j : Fin (2 * P.a),
          (2 * P.a) / 2 ≤ j.val → B.p.d (Sp.pt (.id F)) (d j) = 0) ∧
      ∀ S : ArcSource l z, ArcChart.ofSource S = C →
        ∃ (D : Module.Basis (Fin S.r) k l.φ.W.E.total.ratLie)
          (lie : Fin S.r ↪ ι ⊕ Fin P.a) (E : Fin S.r ≃ Fin (2 * P.a)),
          CompatibleFrame l.sectionAtZero S.order D ∧
          (∀ i, lie i = Sum.map S.b.index id (S.order.symm i)) ∧
          (∀ i, RegularForms.entries S.primitive z (lie i) = S.primitive.series i) ∧
          (∀ i : S.b.J, (E (S.order (.inl i))).val < (2 * P.a) / 2) ∧
          D.reindex E = D₀ ∧ E.symm.toEmbedding.trans lie = lie₀ := by
  obtain ⟨_, D, lie, eq, he, hv⟩ := tapeLieFrameGoal l.φ.W l.sectionAtZero C.b C.order
  have compat : CompatibleFrame l.sectionAtZero C.order D := hv
  obtain ⟨E, hor⟩ :=
    exists_half_order l.φ.W (b := C.b) C.order σ (chart_arity P).symm D
  refine ⟨D.reindex E, E.symm.toEmbedding.trans lie, ?_, ?_⟩
  · intro F _ v Y B a c comm d lift
    exact compat.descended_vertical E hor comm lift
  · intro S hS
    subst C
    exact ⟨D, lie, E, compat, eq, he S.primitive, hor, rfl, rfl⟩

end SectionConjecture.LogBound.TorusExpansion
