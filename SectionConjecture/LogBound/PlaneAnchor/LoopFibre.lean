/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SectionConjecture.LogBound.PlaneAnchor.Joins

/-! # Affine loops and the marked Betti functionals

Rational duality on classes restricted from the complete curve suffices
to build the complex cycle functionals. The affine fibres and the smooth
parametrizations of the loops are retained for integration.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneTest

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeometricFamilies
open Betti OAI.NumberTheory.Transcendence.Analytic

variable {n : Type} [DecidableEq n] {H : Hall} {X U : Cell (SchFT H.A)}
  (j : U ⟶ X) (m : Marking H n X 1)

/-- A family of smooth affine loops at one mark, dual over ℚ to the given
marking after pullback to the chosen affine fibre. -/
structure GeometricLoop (s : H.Mark) where
  Y : SchFT ℂ
  smooth : Smooth Y.π
  v : Cell.Along (Cell.single Y) U (Sp.map (H.eval s))
  cart : v.IsCart
  h : (Sp.map (H.eval s)).pt (Sp.pt (RingHom.id ℂ)) = Sp.pt (H.eval s)
  point : n → Y.pt (Sp.pt (RingHom.id ℂ))
  loop : ∀ i, Path (point i) (point i)
  path : n → ℝ → Y.pt (Sp.pt (RingHom.id ℂ))
  hs (i) : SmoothOn (path i) (Set.Icc 0 1)
  hp (i) (t : unitInterval) : path i t = loop i t
  dual_rat (i k : n) :
    loopValue (loop i) (Cell.singleB _ ℚ 1 Y
      (v.pullB ℚ 1 h (Cell.pullB (Sp.pt (H.eval s)) ℚ 1 j (m.b s k)))) =
        if k = i then 1 else 0

namespace GeometricLoop

variable {j m} {s : H.Mark} (F : GeometricLoop j m s)

/-- Evaluate an arbitrary complex affine class on one of the chosen loops. -/
def atCycle (i : n) : U.HB (Sp.pt (H.eval s)) ℂ 1 →ₗ[ℂ] ℂ where
  toFun x := loopValue (F.loop i) (Cell.singleB _ ℂ 1 F.Y (F.v.pullB ℂ 1 F.h x))
  map_add' _ _ := by simp only [map_add]
  map_smul' _ _ := by simp only [map_smul, loopValue_smul, RingHom.id_apply]

/-- Evaluation on the affine fibre commutes with extension of coefficients. -/
theorem atCycle_cast (i : n) (x : U.HB (Sp.pt (H.eval s)) ℚ 1) :
    F.atCycle i (U.castB (Sp.pt (H.eval s)) 1 ℚ ℂ x) =
      algebraMap ℚ ℂ (loopValue (F.loop i)
        (Cell.singleB _ ℚ 1 F.Y (F.v.pullB ℚ 1 F.h x))) := by
  let a := (algebraMap ℚ ℂ).toAddMonoidHom
  have he : Cell.singleB _ ℂ 1 F.Y (F.v.pullB ℂ 1 F.h
      (U.castB (Sp.pt (H.eval s)) 1 ℚ ℂ x)) =
      (post (F.Y.pt (Sp.pt (RingHom.id ℂ))) a).H 1
        (Cell.singleB _ ℚ 1 F.Y (F.v.pullB ℚ 1 F.h x)) := by
    rw [Cell.castB_apply, ← Cell.Along.postS_pullB]
    exact Cell.singleS_postS (SFT.anFunctor _) ℚ a _
  change loopValue (F.loop i) (Cell.singleB _ ℂ 1 F.Y (F.v.pullB ℂ 1 F.h _)) = _
  rw [he, loopValue_post]
  rfl

theorem dual (i k : n) :
    F.atCycle i (Cell.pullB (Sp.pt (H.eval s)) ℂ 1 j
      (X.castB (Sp.pt (H.eval s)) 1 ℚ ℂ (m.b s k))) = if k = i then 1 else 0 := by
  have he : U.castB (Sp.pt (H.eval s)) 1 ℚ ℂ
      (Cell.pullB (Sp.pt (H.eval s)) ℚ 1 j (m.b s k)) =
      Cell.pullB (Sp.pt (H.eval s)) ℂ 1 j (X.castB (Sp.pt (H.eval s)) 1 ℚ ℂ (m.b s k)) :=
    Cell.postS_pullS _ _ (algebraMap ℚ ℂ).toAddMonoidHom j _
  rw [← he, F.atCycle_cast, F.dual_rat]
  split <;> simp

variable (L : ∀ s, GeometricLoop j m s)

/-- Use the chosen loops at every mark in the same marking. -/
def cycles : Cycles j m where
  atCycle s := (L s).atCycle
  dual s := (L s).dual

/-- The reading on the original affine fibre is given by construction. -/
def fibre (s : H.Mark) : Fibre j m (cycles L) s where
  Y := (L s).Y
  smooth := (L s).smooth
  v := (L s).v
  cart := (L s).cart
  h := (L s).h
  point := (L s).point
  loop := (L s).loop
  path := (L s).path
  hs := (L s).hs
  hp := (L s).hp
  read _ _ := rfl

end GeometricLoop
end SectionConjecture.LogBound.PlaneTest
