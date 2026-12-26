/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SectionConjecture.LogBound.PlaneAnchor.LoopFibre
import OAI.NumberTheory.Transcendence.Geo.Point.Sub
import OAI.NumberTheory.Transcendence.PeriodRelations.Tame.Frame

/-! # From the marked complete curve to affine paths

The two inputs concern integral characters and avoidance of a finite divisor.
They are used on each fibre of the original marking. The construction retains
the specified open and cartesian projection for specialization of forms.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneTest

open AlgebraicGeometry CategoryTheory Module
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeometricFamilies
open Analytic Betti

/-- Independent inputs to the construction of loops. -/
structure LoopInputs : Prop where
  dual : ∀ {R : Type} [CommRing R] (X : SchFT R) (s : (Sp R).pt ℂ)
    [PathConnectedSpace (X.pt s)] (x : X.pt s) {ι : Type} [Fintype ι]
    (b : Basis ι ℚ ((Cell.single X).HB s ℚ 1)),
    (Cell.single X).IntegralBasis s 1 b → ∀ v : ι → ℤ,
    ∃ p : Path x x, ∀ i, loopValue p (Cell.singleB s ℚ 1 X (b i)) = (v i : ℚ)
  avoid : ∀ (C : SchFT ℂ) [Smooth C.π] [IsProjective C.π]
    (_hd : ∀ x, C.π.rdim x = 1) (U : C.X.Opens),
    Set.Finite {x : C.pt (Sp.pt (RingHom.id ℂ)) | x.val.support ∉ U} →
    ∀ (x : (C.openSub U).pt (Sp.pt (RingHom.id ℂ)))
      (p : Path ((C.openImm U).pt x) ((C.openImm U).pt x)),
    ∃ (q : Path x x) (g : ℝ → (C.openSub U).pt (Sp.pt (RingHom.id ℂ))),
      SmoothOn g (Set.Icc 0 1) ∧ (∀ t : unitInterval, g t = q t) ∧
        p.Homotopic (q.map ((C.openImm U).an (Sp.pt (RingHom.id ℂ))).continuous)

variable {n : Type} [DecidableEq n] [Fintype n] {H : Hall}
  {X V : SchFT H.A} {C : SchFT ℂ} {s : H.Mark}
  (m : Marking H n (Cell.single X) 1) (j : V ⟶ X)
  (B : LoopInputs) (hm : m.Lattice)
  [Smooth C.π] [IsProjective C.π] [PathConnectedSpace (C.pt (Sp.pt (RingHom.id ℂ)))]
  (hd : ∀ x, C.π.rdim x = 1) (U : C.X.Opens)
  (hf : Set.Finite {x : C.pt (Sp.pt (RingHom.id ℂ)) | x.val.support ∉ U})
  (x : (C.openSub U).pt (Sp.pt (RingHom.id ℂ)))
  (a : SFT.Cart (Sp.map (H.eval s)) C X)
  (b : SFT.Cart (Sp.map (H.eval s)) (C.openSub U) V)
  (hc : b.Comm a (C.openImm U) j)
  (h : (Sp.map (H.eval s)).pt (Sp.pt (RingHom.id ℂ)) = Sp.pt (H.eval s))

include B hm hd hf a hc in
/-- The loop can be chosen dual to a row of the prescribed lattice marking
while living entirely on the specified open. -/
theorem smooth_dual (i : n) :
    ∃ (q : Path x x) (g : ℝ → (C.openSub U).pt (Sp.pt (RingHom.id ℂ))),
      SmoothOn g (Set.Icc 0 1) ∧ (∀ t : unitInterval, g t = q t) ∧ ∀ k,
        loopValue q (Cell.singleB _ ℚ 1 (C.openSub U)
          ((Cell.Along.singleCart b).pullB ℚ 1 h (Cell.pullB (Sp.pt (H.eval s)) ℚ 1
            (Cell.singleMap j) (m.b s k)))) = if k = i then 1 else 0 := by
  let v : n → ℤ := fun k => if k = i then 1 else 0
  have lat := PeriodRelations.Tame.cart_integral (Cell.Along.isCart_singleCart a) h (hm s)
  obtain ⟨p, hp⟩ := B.dual C _ ((C.openImm U).pt x) _ lat v
  obtain ⟨q, g, hg, ht, he⟩ := B.avoid C hd U hf x p
  refine ⟨q, g, hg, ht, fun k => ?_⟩
  erw [← (Cell.Along.comm_singleCart hc).pullB ℚ 1 h (m.b s k), Cell.singleB_pullB]
  change loopValue q ((Betti.pull ℚ ((C.openImm U).an _)).H 1 _) = _
  rw [loopValue_pull, ← loopValue_homotopic he]
  have hk := hp k
  erw [Basis.map_apply, Cell.Along.IsCart.pullBEquiv_apply] at hk
  refine hk.trans ?_
  simp [v]

/-- Choose the loops on this very open. In particular both the fibre and
its projection to the chart over the base remain definitionally fixed. -/
def GeometricLoop.ofOpen : GeometricLoop (Cell.singleMap j) m s where
  Y := C.openSub U
  smooth := by
    change Smooth (U.ι ≫ C.π)
    infer_instance
  v := Cell.Along.singleCart b
  cart := Cell.Along.isCart_singleCart b
  h := h
  point _ := x
  loop i := (smooth_dual m j B hm hd U hf x a b hc h i).choose
  path i := (smooth_dual m j B hm hd U hf x a b hc h i).choose_spec.choose
  hs i := (smooth_dual m j B hm hd U hf x a b hc h i).choose_spec.choose_spec.1
  hp i := (smooth_dual m j B hm hd U hf x a b hc h i).choose_spec.choose_spec.2.1
  dual_rat i := (smooth_dual m j B hm hd U hf x a b hc h i).choose_spec.choose_spec.2.2

end SectionConjecture.LogBound.PlaneTest
