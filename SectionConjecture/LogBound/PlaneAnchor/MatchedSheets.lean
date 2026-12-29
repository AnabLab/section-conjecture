import SectionConjecture.LogBound.PlaneAnchor.PairedSubdivisions

/-!
# The two marked lifts of an affine subdivision

In trperiod, Lemma `lem:gen`, apply the uniform subdivision at each
lift of the logarithm. Only the reference chart needs to follow the
specified branch on the ray.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneChart

open Matrix Filter PlaneTest
open OAI.NumberTheory.Transcendence Geo PeriodBounds MarkedSystems GeometricFamilies
open OAI.AlgebraicGeometry.ZilberPink Jacobi
open scoped Topology unitInterval

variable {n X : Type} [Fintype n] [DecidableEq n] [NormedAddCommGroup X] [NormedSpace ℂ X]
    {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {ι τ : Type} {S : AffineChart E} {z : ι → S.A}
    {f : MvPolynomial (Option τ) S.A} {P : PlaneChart S z f}
    {Z : MarkedPlane P.star.U.H n}
    {x : P.Y.Pt} {l : I → ℂ} {t : I → P.star.U.H.Mark}
    {round : I → P.star.U.H.Mark → Prop}
    {w : X → ℂ} {c : P.Y.Pt → X} {a a₀ : X} {c₀ : I → X}

/-- One subdivision in the loop basis of the marked lift. This is the
output of `MarkedPlane.uniform_sheets` in the coordinates of the pencil. -/
def OnSheets (P : PlaneChart S z f) (Z : MarkedPlane P.star.U.H n)
    (b : Z.LoopCoordinates) (D : Matrix n n ℚ)
    (A : n → PeriodBlock n a w a₀) (mark : X → ℂ → P.star.U.H.Mark) : Prop :=
  ∀ᶠ y in 𝓝 a, ∀ v, Puiseux.q v = w y →
    (b.plane Z).Subdivides (k := fun i => (A i).size) (mark y v)
      (fun i => (A i).forms y v) ∧ (b.plane Z).OneTurn D (mark y v) (mark y (v + 1))

/-- Both ends of the turn lie in the same neighbourhood of the parameters. -/
theorem OnSheets.turn {b : Z.LoopCoordinates} {D : Matrix n n ℚ}
    {A : n → PeriodBlock n a w a₀} {mark : X → ℂ → P.star.U.H.Mark}
    (h : P.OnSheets Z b D A mark) :
    ∀ᶠ y in 𝓝 a, ∀ v, Puiseux.q v = w y →
      b.Turn Z A D y v (mark y v) (mark y (v + 1)) := by
  filter_upwards [h] with y hy
  intro v hv
  exact ⟨(hy v hv).1, (hy _ ((Puiseux.q_add_one v).trans hv)).1, (hy v hv).2⟩

/-- Match the moving and reference sheets on their common central curve. -/
theorem PairedSubdivisions.of_sheets (D : Matrix n n ℚ) (sq : D * D = 0)
    (A : n → PeriodBlock n (c x) w a₀) (B : n → PeriodBlock n a₀ w a₀)
    (agree : ∀ i j, (A i).total j a₀ = (B i).total j a₀)
    (b b₀ : Z.LoopCoordinates) (mark ref : X → ℂ → P.star.U.H.Mark)
    (h : P.OnSheets Z b D A mark) (h₀ : P.OnSheets Z b₀ D B ref)
    (cont : ContinuousAt c x)
    (loc : ∀ᶠ y in 𝓝 x, ∀ v, Puiseux.q v = w (c y) →
      P.star.loc.pt (P.star.U.H.loc (mark (c y) v)) = y)
    (lim : Tendsto c₀ (𝓝[>] 0) (𝓝 a₀))
    (align : ∀ᶠ i in 𝓝[>] (0 : I), Puiseux.q (l i) = w (c₀ i) ∧
      ref (c₀ i) (l i) = t i ∧ ∀ u, round i u → ref (c₀ i) (l i + 1) = u) :
    Nonempty (P.PairedSubdivisions Z x l t round w c a₀ c₀) := by
  refine ⟨D, sq, A, B, agree, b, b₀, ?_, ?_⟩
  · filter_upwards [loc, cont.eventually h.turn] with y hy read
    intro v hv
    exact ⟨_, _, hy v hv, read v hv⟩
  · filter_upwards [align, lim.eventually h₀.turn] with i hi read
    intro u hu
    rw [← hi.2.1, ← hi.2.2 u hu]
    exact read _ hi.1

end SectionConjecture.LogBound.PlaneAnchor.PlaneChart
