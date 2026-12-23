import SectionConjecture.LogBound.Specialization.Extension

/-!
# All assertions for one algebraic point and all allowed divisions

Apply Lemma 12.2 (`lem:equations`) at the original coordinates b.
The chosen extension to the coordinate algebra precedes the
division point and all embeddings. The exponent and the constant
for each cutoff precede even the original point. The statement
tracks the same Taylor matrix in the rank and height comparisons.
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

/-- The joint vanishing, height and rank conclusions after any field
extension and division (12.5). The height on the right is measured in
the field of b, regardless of the field containing a division point. -/
theorem selected [Finite σ] [Finite ρ] (R : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {F : Type} [Field F] [CharZero F] [Algebra k F]
        (f : Base c o →ₐ[k] F), f B.avoid ≠ 0 →
        ∃ g : D.S →ₐ[k] F, D.restrict g = f ∧
          ∀ {M : Type} [Field M] [CharZero M] [Algebra.IsAlgebraic ℚ M] [Algebra k M]
            (b : F →ₐ[k] M) (r : ℕ) (q : l.T.R →ₐ[k] M),
            let Y := (D.evaluate g z).map b
            2 ^ r • l.T.toChart.point q = l.T.toChart.point Y.q → T.Allowed r q →
            let X := (Y.divide l.sectionAtZero (2 ^ r) q).entries u
            (∀ j, MvPolynomial.aeval X (B.list.rows r R j) = 0) ∧
            ∀ i : ℕ, i + 1 ≤ R →
              let A := matrix (i + 1) (algebraMap k M) X (B.list.rows r R)
              1 + affineHeight X + affineHeight (joint A) ≤
                C * ((2 : ℝ) ^ r) ^ e * (1 + affineHeight (f ∘ Specialization.input k (c.entries o))) ∧
              ∃ J : Pivot A, Nat.card (Column (Slots σ ρ P.a) (i + 1)) - J.index.1.val ≤
                (i + 1) ^ (2 * P.a - 1) ∧
                ∀ v : M →+* ℂ, J.index.1.val =
                  Module.finrank ℂ (Jet.images (i + 1) v X (B.list.rows r R)) := by
  obtain ⟨C, hc, h⟩ := B.mapped R
  refine ⟨C, hc, ?_⟩
  intro F _ _ _ f hf
  obtain ⟨g, hg, _⟩ := B.extends_point f hf
  have ht : D.restrict g B.avoid ≠ 0 := by rwa [hg]
  have hv : B.list.Valid (D.evaluate g z) := B.valid g ht
  refine ⟨g, hg, ?_⟩
  intro M _ _ _ _ b r q Y hq ha X
  refine ⟨(hv b r q hq ha).1 R, ?_⟩
  intro i hi A
  refine ⟨?_, B.list.jet_pivot hv b r q hq ha i R hi⟩
  have hd : ((2 ^ r : ℕ) : M) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
  exact h f g b r (i + 1) (Y.divide l.sectionAtZero (2 ^ r) q) hf hg ha
    (Y.maps_divide l.sectionAtZero q hd hq)

end ListOnOpen

end Original.Charts.Multiple.Ring
end
end SectionConjecture.LogBound.Counterexample
