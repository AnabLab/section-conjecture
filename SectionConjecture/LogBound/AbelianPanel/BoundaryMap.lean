import SectionConjecture.LogBound.AbelianPanel.PointFrame
import SectionConjecture.LogBound.AbelianPanel.Blocks

/-!
# The point boundary is a unit injection of panels

Apply the connecting morphism to the degree-zero point frame. The
prescribed first Betti vector at the original marking identifies the
matrix of this map with the first column inclusion.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems GeometricFamilies Cell Module Matrix

namespace SectionConjecture.LogBound.AbelianPanel

variable {H : Hall} {G : AGp (Sp H.E)} {Y : G.pt (Sp.pt (algebraMap H.E H.A))}
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {a : Basis ι ℚ ((single G.alg).HB (base H) ℚ 1)} {d : Basis ι H.E ((single G.alg).HN 1)}

private lemma boundary_matrix (F : Framed Y a d) (h : G.AbVar)
    (ha : (pointMark H).DefinesArithmeticTransport (Panel.tate 2 H 0).toArithmeticSystem) :
    ∃ u : (Panel.tate 2 H 0).Map F.P, Expresses u.β
      (boundaryB (sectionOf G 0) (sectionOf G Y) (H.seat (H.loc H.zero)) ∘
        (pointMark H).b H.zero) (F.m.b H.zero) := by
  have := MarkedGeneratorLaws.holds
  have := smooth_overHall G h.toGood
  have := projective_overHall G h
  obtain ⟨d₀, hm⟩ := point_panel H ha
  have hd := MarkedGeneratorLaws.panel_delta (H := H) (i := 0) (j := 1)
    (X := single (SFT.base (Sp H.A))) (Y := single (overHall G))
    (f := difference (sectionOf G 0) (sectionOf G Y))
    (compatible_point H) (Compatible.single (SnPair.compact (overHall G)))
    (compatible_eCell G h Y) (m := pointMark H) (k := F.m) (d := d₀) (d' := F.c)
    (R := Panel.tate 2 H 0) (S := F.P) hm F.frame (show (0 : ℤ) + 1 = 1 from rfl)
  exact ⟨hd.choose, hd.choose_spec.2 H.zero⟩

/-- The boundary line, including the prescribed injection matrix. -/
theorem Framed.boundary_inclusion (F : Framed Y a d) (h : G.AbVar)
    (ha : (pointMark H).DefinesArithmeticTransport (Panel.tate 2 H 0).toArithmeticSystem) :
    ∃ u : (Panel.tate 2 H 0).Map F.P, u.β = inclusion ℚ ι ∧ u.Mono := by
  obtain ⟨u, he⟩ := boundary_matrix F h ha
  have hu : u.β = inclusion ℚ ι := by
    refine he.unique (expresses_inclusion ?_) (F.m.b H.zero).linearIndependent
    rw [Function.comp_apply, pointMark_apply]
    exact F.firstB
  refine ⟨u, hu, ?_⟩
  change Function.Injective u.β.mulVec
  rw [hu]
  intro x y e
  funext j
  cases j
  simpa [mulVec, dotProduct, inclusion] using congrFun e (.inl ())

end SectionConjecture.LogBound.AbelianPanel
