import SectionConjecture.LogBound.Specialization.Points

/-!
# Change of field in the estimate of Lemma 12.2

The height on the right can always be measured in the field of
the original point, independently of the division point's field.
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

variable {D : s.Ring c}

omit [CharZero k] in
/-- The evaluated tuple commutes with field extension. -/
theorem map_evaluate {F M : Type} [Field F] [Field M] [Algebra k F] [Algebra k M]
    (g : D.S →ₐ[k] F) (b : F →ₐ[k] M) (z : ρ → l.T.R) :
    (D.evaluate g z).map b = D.evaluate (b.comp g) z := rfl

namespace ListOnOpen

variable (B : D.ListOnOpen z a K e)

/-- Field extensions for the divisions do not change the base height. -/
theorem mapped (R : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {F M : Type} [Field F] [CharZero F] [Algebra k F] [Field M] [CharZero M]
        [Algebra.IsAlgebraic ℚ M] [Algebra k M] (f : Base c o →ₐ[k] F) (g : D.S →ₐ[k] F)
        (b : F →ₐ[k] M) (r i : ℕ) (X : Tuple l.T ρ P.a M),
        f B.avoid ≠ 0 → D.restrict g = f → T.Allowed r X.q →
        Maps l.sectionAtZero (2 ^ r) X ((D.evaluate g z).map b) →
        1 + affineHeight (X.entries u) +
          affineHeight (joint (matrix i (algebraMap k M) (X.entries u) (B.list.rows r R))) ≤
          C * ((2 : ℝ) ^ r) ^ e * (1 + affineHeight (f ∘ Specialization.input k (c.entries o))) := by
  obtain ⟨C, hc, h⟩ := B.estimate R
  refine ⟨C, hc, ?_⟩
  intro F M _ _ _ _ _ _ _ f g b r i X hf hg ha hy
  rw [map_evaluate] at hy
  have hu : D.restrict (b.comp g) = b.comp f := by rw [← hg]; rfl
  have hn : D.restrict (b.comp g) B.avoid ≠ 0 := by
    rw [hu, AlgHom.comp_apply]
    exact (map_ne_zero_iff b b.injective).mpr hf
  refine (h _ hn r i X ha hy).trans ?_
  rw [hu]
  have he : affineHeight (b.comp f ∘ Specialization.input k (c.entries o)) =
      affineHeight (f ∘ Specialization.input k (c.entries o)) :=
    affineHeight_map b (f ∘ Specialization.input k (c.entries o))
  rw [he]

end ListOnOpen

end Original.Charts.Multiple.Ring
end
end SectionConjecture.LogBound.Counterexample
