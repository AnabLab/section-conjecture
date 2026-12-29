import SectionConjecture.LogBound.PlaneAnchor.RimIntegral
import SectionConjecture.LogBound.PlaneAnchor.MeasuredTrials
import SectionConjecture.LogBound.PlaneAnchor.ReturnTurn

/-!
# A return read on a single sheet

For trperiod, Lemma `lem:gen`, C2.14–16 of #2721, first realize the
ordered pieces by a closed affine chain. Its projected loop is tested
on rational classes. The comparison with the period matrix then holds
for all the columns, uniformly in the choice of logarithm and marking.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneTest.MarkedPlane

open AlgebraicGeometry Matrix Filter PlaneAnchor
open OAI.NumberTheory.Transcendence Geo Betti PeriodBounds MarkedSystems
open scoped Topology

variable {H : Hall} {n : Type} [Fintype n] [DecidableEq n] (P : MarkedPlane H n)
  {X Z : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {x : X} {w : X → ℂ} {q : Z}

/-- A closed affine chain on the specified sheet, with the given
rational evaluations on the complete fibre. -/
def RealizesLoop (s : H.Mark) (D : PeriodBlock n x w q) (y : X) (z : ℂ) (row : n → ℚ) : Prop :=
  ∃ (p : P.X.pt (Sp.pt (H.eval s))) (γ : Path p p),
    (∀ i, loopValue γ (Cell.singleB _ ℚ 1 P.X (P.m.b s i)) = row i) ∧
    let b := (P.cart s).hom.appTop.hom
    Clock.RealizesRow (Y := (P.loops s).Y) (b P.x) (b P.y) (b P.p) (b P.q)
      (fun j => b (P.A j)) (P.toFull s) (D.forms y z) (fun a => pathEval γ a)

/-- The comparison can be applied at both ends of the marked turn. -/
theorem read_loop [Comparison] {f : MvPolynomial (Fin 2) H.A} (pres : P.Presentation f)
    (D : PeriodBlock n x w q) :
    ∀ᶠ y in 𝓝 x, ∀ z, Puiseux.q z = w y → ∀ (s : H.Mark) (row : n → ℚ),
      P.RealizesLoop s D y z row →
      (algebraMap ℚ ℂ ∘ row) ᵥ* P.matrix s = D.integrated y z := by
  have cont := eventually_all.mpr fun j => eventually_all.mpr fun r => (D.expansion j r).formula
  filter_upwards [cont] with y hy
  intro z hz s row h
  have := pres.aff
  obtain ⟨aff, gen⟩ := plane_generators (H.eval s) (P.cart s) P.x P.y pres.gen
  obtain ⟨p, γ, read, chain⟩ := h
  funext j
  have he := P.chain_integral s gen γ (D.forms y z) chain j (fun r => (hy j r z hz).1)
  simp_rw [read] at he
  exact he

end SectionConjecture.LogBound.PlaneTest.MarkedPlane
