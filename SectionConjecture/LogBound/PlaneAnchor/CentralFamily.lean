import SectionConjecture.LogBound.PlaneAnchor.CentralWitness
import SectionConjecture.LogBound.PlaneAnchor.IncidenceFramesPass
import SectionConjecture.LogBound.PlaneAnchor.CentralSource
import SectionConjecture.LogBound.PlaneAnchor.AdjointMarked
import SectionConjecture.LogBound.PlaneAnchor.AdjointUniversal

/-!
# The same labelled central plane before and after restriction

Use the projection of piece I and the equations of the actual pencil,
with one common restriction of the coefficient Hall. Both the joining
line and the projection to the curve are identified on the distinguished
generic complex fibre before choosing that restriction.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative

open AlgebraicGeometry CategoryTheory MvPolynomial Module PlaneEquation PlaneTest Adjoint
open OAI.NumberTheory.Transcendence Cell PeriodBounds MarkedSystems GeometricFamilies Geo

variable {H : Hall} {s₀ : H.Mark} (S : PlaneSpread H.A (H.loc s₀).toRingHom)

variable {S} {d : ℕ} (W : S.Source d)

/-- Change the coefficient Hall once, keeping all labels including the
tree attachment, the plane coordinates, and the equation of the pencil. -/
structure PlaneSpread.Source.Restriction (W : S.Source d) (J : Hall) where
  p : Pass J H
  atZero : p.lift J.zero = s₀
  I : IncidenceSpread J
  c : SFT.Cart (Sp.map p.ψ) I.C S.C
  l : SFT.Cart (Sp.map p.ψ) I.J S.L
  z : SFT.Cart (Sp.map p.ψ) I.Z S.Z
  eo : S.o → (SFT.base (Sp J.A) ⟶ I.O)
  ea : S.a → (SFT.base (Sp J.A) ⟶ I.A)
  links : S.IncidenceLinks p I c l z eo ea
  inf : IsUnit (infinityTest (p.ψ ∘ W.a))
  nodal : ∀ v : J.A →+* ℂ, NodalForm ((v.comp p.ψ) ∘ W.a)
    (fun i => (v.comp p.ψ) ∘ W.ν i)

namespace PlaneSpread.Source

variable {W} {J : Hall} (r : W.Restriction J)

abbrev Rows (S : PlaneSpread H.A (H.loc s₀).toRingHom) (B : Type) :=
  ((S.o ⊕ S.a) ⊕ Unit) ⊕ B ⊕ ((S.o ⊕ S.a) ⊕ Unit)

/-- The integration coordinates of the actual plane, restricted before
choosing the marking. The equivalence is the one indexing its adjoints. -/
def Restriction.face {B : Type} [Fintype B] [DecidableEq B] [DecidableEq S.o] [DecidableEq S.a]
    (e : Rows S B ≃ FrameLabels d) : r.I.Face S.o S.a B where
  eo := r.eo
  ea := r.ea
  view := fun _ x => (model W.a).incl ((W.m.hom.an _) (r.z.pt x))
  f := fun s => dehom (form ((J.eval s).comp r.p.ψ ∘ W.a))
  col := fun s k => MvPolynomial.map (J.eval s)
    (frameColumn (chosenSplits W.hd (r.p.ψ ∘ W.a) r.inf) (e k))
  node := fun s i => ![J.eval s (r.p.ψ (W.ν (.inl i) 2)), J.eval s (r.p.ψ (W.ν (.inl i) 0))]
  low := regularSet e
  half := regularSet_half e

end PlaneSpread.Source
end SectionConjecture.LogBound.PlaneAnchor.Relative
