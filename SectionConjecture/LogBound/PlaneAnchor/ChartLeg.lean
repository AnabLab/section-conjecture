import OAI.NumberTheory.Transcendence.IteratedPeriods.Etale.Comparison

/-!
# One ambient chart class on both endpoint legs

A cell `A` over `S` restricts to a cell `D` over `V` along `p : V ⟶ S`. Let `U` be an étale chart
of `S` and `W` a scheme over both `U` and `V`, with a cartesian model `B` of `D` over it. A
cohomology class of the ambient chart is pulled back once to `B`. This file proves that its value
on any model of the fibre of `D` at a complex point `x` of `V`, read in Betti cohomology, is the
pullback of the value of the ambient chart class at the image of `x`.

Source: C2.16, the link between steps 3 and 4 of the finite comparison in the plan on
issue #2721.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Transport

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence Cell IteratedPeriods.Etale

/-- Restrict a class on an ambient chart to the auxiliary chart before
choosing either endpoint. The value on any model of the endpoint fibre
compares with the value used in the ambient radial probe. -/
theorem chart_leg [ArtinKit]
    {S V W : Scheme.{0}} {A : Cell (SFT S)} {D : Cell (SFT V)} {B : Cell (SFT W)}
    (U : S.EtChart) {p : V ⟶ S} {v : W ⟶ V} (w : W ⟶ U.left)
    (sq : w ≫ U.hom = v ≫ p)
    (d : Along D A p) (f : Along B D v) (hf : f.IsCart) :
    ∃ k : Along B (A.bch U.hom) w, k.base ≫ (A.bc U.hom).base = f.base ≫ d.base ∧
      ∀ (x : V.pt ℂ) (y : S.pt ℂ) (e : p.pt x = y)
        (s : (Arch.toGeomPt x).Lift v) (t : (Arch.toGeomPt y).Lift U.hom),
        s.hom ≫ w = t.hom → ∀ l : D.Leg (Arch.toGeomPt x),
          ∃ α : Along l.cell B s.hom, α.base ≫ f.base = l.arrow.base ∧
            ∀ (N : ℕ) (a : (A.bch U.hom).Het (ZMod N) 1),
              D.relEB (ZMod N) 1 x
                  (l.stalk (ZMod N) 1 (α.pullHet (ZMod N) 1 (k.pullHet (ZMod N) 1 a))) =
                d.pullB (ZMod N) 1 e
                  (A.relEB (ZMod N) 1 y (chartHet (A := A) U a (Arch.toGeomPt y) t)) := by
  have hU := A.isCart_bc U.hom
  have hk : (hU.lift (f.comp d) w sq).base ≫ (A.bc U.hom).base = f.base ≫ d.base :=
    (hU.lift_base (f.comp d) w sq).trans (by simp)
  refine ⟨hU.lift (f.comp d) w sq, hk, ?_⟩
  rintro x _ rfl s t hst l
  have hα := hf.lift_base l.arrow s.hom s.fac
  refine ⟨hf.lift l.arrow s.hom s.fac, hα, fun N a => ?_⟩
  rw [l.stalk_pull (ZMod N) 1 hf s _ hα]
  refine Eq.trans ?_ (relEB_fiber d (ZMod N) 1 x _)
  exact congrArg (D.relEB (ZMod N) 1 x)
    (d.fiberHet_germ (ZMod N) 1 (Arch.toGeomPt x) hU hf _ hk s t hst a).symm

end SectionConjecture.LogBound.PlaneAnchor.Transport
