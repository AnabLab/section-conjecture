import SectionConjecture.LogBound.MarkedJets.Descent

/-!
# Recovering the whole evaluation from the closed tuple

Lemma 12.2. Use the principal open in the original model so
that projection coordinates and closed coordinates descend
through the very same homomorphism.
-/

namespace SectionConjecture.LogBound.MarkedJets

noncomputable section

open SAV Filter Topology OAI.NumberTheory.Transcendence.Arith
open AV Vertical Division Complexity Equations JetHeight
open Counterexample Counterexample.Coordinates Projection.Geometry
attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {o : x.Original} {c : x.Coordinates}
  {P : Projector G p} {l : o.Charts P} {s : l.Multiple}
  {σ ρ : Type} {u : σ → l.T.R} {z : ρ → l.T.R} {T : Tower l.sectionAtZero u}
  {a : Rate T.forms} {K : IntermediateField ℚ k} {e : ℕ} {D : s.Ring c}
  (H : D.ListOnOpen z a K e)

/-- Descend the entire chart evaluation, including every
projected coordinate. The height identity concerns only the
tuple at the original closed point. -/
theorem recover
    {M : Type} [Field M] [CharZero M] [Algebra k M]
    {F : Type} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F]
    (f : D.S →ₐ[k] M) (hf : D.restrict f H.avoid ≠ 0)
    (φ : F →+* M) (w : (c.s ⊕ c.t) ⊕ Fin (model G).dim → F)
    (hw : ∀ i, φ (w i) = D.restrict f (Specialization.input k (c.entries o) i)) :
    ∃ g : D.S →ₐ[k] k, (Algebra.ofId k M).comp g = f ∧ D.restrict g H.avoid ≠ 0 ∧
      affineHeight (D.restrict g ∘ Specialization.input k (c.entries o)) = affineHeight w := by
  obtain ⟨b, hb, hm⟩ := from_sample (D.restrict f) φ w hw
  have hn : b H.avoid ≠ 0 := by
    intro h
    apply hf
    rw [← hb, AlgHom.comp_apply, h, map_zero]
  obtain ⟨g, hg, _⟩ := H.extends_point b hn
  have hv : D.restrict g H.avoid ≠ 0 := by rwa [hg]
  refine ⟨g, ?_, hv, by rw [hg, hm]⟩
  exact (H.compatible (Algebra.ofId k M) g f hv (by rw [hg, hb])).symm

end
end SectionConjecture.LogBound.MarkedJets
