import SectionConjecture.LogBound.PlaneAnchor.AdjointMarked
import SectionConjecture.LogBound.PlaneAnchor.AdjointUniversal
import SectionConjecture.LogBound.PlaneAnchor.PlaneLoops

/-!
# The adjoint frame on the marked, smooth family

The lower rank test precedes the indexing of the projective classes.
The only dimension input for that indexing is the opposite bound on
the number of Betti labels. The affine integrands are fixed over the
coefficient ring of the equations on the infinity open.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneEquation

open AlgebraicGeometry CategoryTheory MvPolynomial PlaneTest
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeometricFamilies Geo

variable {H : Hall} [IsNoetherianRing H.A] {d : ℕ} (c : Terms d → H.A)
  (hd : 3 ≤ d) (inf : IsUnit (infinityTest c))
  {n : Type} [DecidableEq n] [Fintype n]
  (m : Marking H n (Cell.single (model c).sft) 1)

omit [IsNoetherianRing H.A] in
include inf in
theorem good_mark (s : H.Mark) : goodInfinity (MvPolynomial.map (H.eval s) (form c)) d := by
  have test := inf.map (H.eval s)
  rw [map_infinityTest] at test
  rw [map_form]
  exact test

/-- The chart at every fibre and its map to the original plane model. -/
structure IntegrationChart (s : H.Mark) where
  γ : GeometricLoop (Cell.singleMap (incl c 1)) m s
  affine : SFT.Cart (Sp.map (H.eval s)) γ.Y (patch c 1)
  total : SFT.Cart (Sp.map (H.eval s)) (model (H.eval s ∘ c)).sft (model c).sft
  j : γ.Y ⟶ (model (H.eval s ∘ c)).sft
  projection : γ.v = Cell.Along.singleCart affine
  comm : affine.Comm total j (incl c 1)
  isOpen : IsOpenImmersion j.hom
  proj : (model (H.eval s ∘ c)).j = total.hom ≫ (model c).j


/-- A frame with the original marking and the fixed representatives. -/
structure AdjointFrame where
  e : n ≃ FrameLabels d
  zGen : Generator c 1 2
  xGen : Generator c 2 1
  lifts : Lifted c (chosenSplits hd c inf) zGen
  charts : ∀ s, IntegrationChart c m s

variable [Smooth (model c).sft.π] (dim : ∀ x, (model c).sft.π.rdim x = 1)
    (cp : Compatible (Cell.single (model c).sft))
    (lat : m.Lattice) (D : AdjointFrame c hd inf m)

include dim lat in
theorem adjoint_frame [Comparison] [TopSite.LocalSlice.{0,0}]
    (gc : GeometricallyConnected (model c).π)
    (minor : IsUnit (matrix d (form c)).det)
    (upper : Fintype.card (FrameLabels d) ≤ Fintype.card n → Nonempty (n ≃ FrameLabels d)) :
    Nonempty (AdjointFrame c hd inf m) := by
  have top : IsUnit (eval ![1, 0, 0] (form c)) := (IsUnit.mul_iff.mp inf).1
  obtain ⟨g⟩ := z_generator c hd minor
  obtain ⟨h⟩ := x_generator c hd minor
  obtain ⟨L⟩ := lift_adjoints c (chosenSplits hd c inf) hd g h dim top
  obtain ⟨e⟩ := upper (Lifted.card_le c _ hd g L dim H.zero (good_mark c inf H.zero) m)
  refine ⟨e, g, h, L, fun s => Classical.choice ?_⟩
  obtain ⟨γ, a, t, j, v, sq, op, pr⟩ := plane_loops c m lat
    (inferInstanceAs (Smooth (model c).sft.π)) gc dim top s
  exact ⟨γ, a, t, j, v, sq, op, pr⟩

def AdjointFrame.marked : MarkedPlane H n :=
  Lifted.marked c _ D.zGen D.lifts dim cp m lat D.e
    (fun s => (D.charts s).γ) (fun s => (D.charts s).affine) (fun s => (D.charts s).projection)

theorem AdjointFrame.matrix_unit [Comparison] (s : H.Mark) :
    IsUnit ((D.marked c hd inf m dim cp lat).matrix s) :=
  Lifted.isUnit_marked c _ hd D.zGen D.lifts dim cp m lat D.e
    _ _ _ s (good_mark c inf s)

theorem AdjointFrame.regular (s : H.Mark) (k : n) (hk : k ∈ regularSet D.e) :
    Nonempty ((D.marked c hd inf m dim cp lat).Extension s k) :=
  Lifted.regular c _ hd D.zGen D.lifts dim cp m lat D.e
    _ _ _ (IsUnit.mul_iff.mp inf).1 D.xGen s k hk

end SectionConjecture.LogBound.PlaneAnchor.PlaneEquation
