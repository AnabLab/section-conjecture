/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SectionConjecture.LogBound.PlaneAnchor.SpecializedIntegral
import SectionConjecture.LogBound.PlaneAnchor.MarkedOpen

/-! # Marked plane integrals before the determinant test

The complete curve, marking and normalized affine forms fix the period entries.
At an individual mark one can use different smooth affine loops dual to the
same marking. No continuity of these choices across marks is required.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneTest

open AlgebraicGeometry CategoryTheory Module
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeometricFamilies
open Geo LogFam LogSch

variable {H : Hall} {n : Type} [DecidableEq n]

section Cycles

variable {X U : Cell (SchFT H.A)} {j : U ⟶ X} {m : Marking H n X 1}

/-- Duality determines the periods of all classes coming from the complete
curve, even if two cycles differ around deleted points. -/
theorem Cycles.agree [Cell.HBFinite] (C D : Cycles j m) (s : H.Mark) (i : n)
    (v : X.HB (Sp.pt (H.eval s)) ℂ 1) :
    C.atCycle s i (Cell.pullB (Sp.pt (H.eval s)) ℂ 1 j v) =
      D.atCycle s i (Cell.pullB (Sp.pt (H.eval s)) ℂ 1 j v) := by
  obtain ⟨b, hb⟩ := cast_basis (m.b s)
  have h : (C.atCycle s i).comp (Cell.pullB (Sp.pt (H.eval s)) ℂ 1 j) =
      (D.atCycle s i).comp (Cell.pullB (Sp.pt (H.eval s)) ℂ 1 j) := by
    apply b.ext
    intro k
    rw [congrFun hb k]
    exact (C.dual s i k).trans (D.dual s i k).symm
  exact LinearMap.congr_fun h v

variable {a : n → U.HN 1}

/-- The individual lifts need not be known to form a basis. -/
theorem Readings.period_before_basis [Comparison] (r : Readings j m a)
    (s : H.Mark) (i k : n) (v : X.HN 1) (hv : Cell.pullN 1 j v = a k) :
    r.cycles.atCycle s i (Cell.pullB (Sp.pt (H.eval s)) ℂ 1 j
      (X.periodN (H.eval s) 1 v)) = r.matrix j m a s i k :=
  before_basis j m a r.cycles (r.fib s) (r.forms s k) v hv i

/-- Both the choice of lifts and the choice of representatives may vary. -/
theorem Readings.matrix_unique [Comparison] (r r' : Readings j m a)
    (s : H.Mark) : r.matrix j m a s = r'.matrix j m a s := by
  ext i k
  rw [← r.period_before_basis s i k (r.lift k) (r.restrict k),
    ← r'.period_before_basis s i k (r.lift k) (r.restrict k)]
  exact r.cycles.agree r'.cycles s i _

end Cycles

/-- Data common to the determinant computation and to the readings on a ray.
The convention on F(x,y) = 0 is p = F_y and q = −F_x. -/
structure MarkedPlane (H : Hall) (n : Type) [DecidableEq n] [Fintype n] where
  X : SchFT H.A
  V : SchFT H.A
  [smooth : Smooth V.π]
  hd : ∀ x, V.π.rdim x = 1
  j : V ⟶ X
  compat : Compatible (Cell.single X)
  m : Marking H n (Cell.single X) 1
  lattice : m.Lattice
  x : Γ(V.X, ⊤)
  y : Γ(V.X, ⊤)
  p : Γ(V.X, ⊤)
  q : Γ(V.X, ⊤)
  A : n → Γ(V.X, ⊤)
  cop : IsCoprime p q
  w : (rd (Sp.adj V.π)).cdga.Piece 1
  hx : (rd (Sp.adj V.π)).dx₁ x = p • w
  hy : (rd (Sp.adj V.π)).dx₁ y = q • w
  z : n → (Cell.single X).HN 1
  hz : ∀ k, Cell.pullN 1 (Cell.singleMap j) (z k) = Column.ringClass V (A k • w)
  loops : ∀ s, GeometricLoop (Cell.singleMap j) m s
  cart : ∀ s, SFT.Cart (Sp.map (H.eval s)) (loops s).Y V
  projection : ∀ s, (loops s).v = Cell.Along.singleCart (cart s)

namespace MarkedPlane

variable [Fintype n] (P : MarkedPlane H n)

attribute [local instance] smooth

def a (k : n) : (Cell.single P.V).HN 1 := Column.ringClass P.V (P.A k • P.w)

def readings : Readings (Cell.singleMap P.j) P.m P.a :=
  readingsOfColumns P.z P.hz P.loops (Column.ofRing P.V P.hd (fun k => P.A k • P.w))

def matrix (s : H.Mark) : Matrix n n ℂ :=
  P.readings.matrix (Cell.singleMap P.j) P.m P.a s

theorem matrix_eq (s : H.Mark) (i k : n) :
    P.matrix s i k =
      ∫ t in (0 : ℝ)..1, chartDensity ((P.loops s).path i) ((P.cart s).hom.appTop.hom P.x)
        ((P.cart s).hom.appTop.hom P.y) ((P.cart s).hom.appTop.hom P.p)
        ((P.cart s).hom.appTop.hom P.q) ((P.cart s).hom.appTop.hom (P.A k)) t :=
  matrix_of_ring P.hd P.x P.y P.p P.q P.A P.cop P.w P.hx P.hy P.loops P.z P.hz
    (P.cart s) (P.projection s) i k

/-- Use a local family at just this mark, e.g. one given by plumbing cycles.
Its marking and the Cartesian projection are kept explicit. -/
theorem matrix_on [Comparison] (s : H.Mark)
    (L : GeometricLoop (Cell.singleMap P.j) P.m s)
    (c : SFT.Cart (Sp.map (H.eval s)) L.Y P.V)
    (hv : L.v = Cell.Along.singleCart c) (i k : n) :
    P.matrix s i k =
      ∫ t in (0 : ℝ)..1, chartDensity (L.path i) (c.hom.appTop.hom P.x)
        (c.hom.appTop.hom P.y) (c.hom.appTop.hom P.p) (c.hom.appTop.hom P.q)
        (c.hom.appTop.hom (P.A k)) t := by
  classical
  let K := Function.update P.loops s L
  let r := readingsOfColumns P.z P.hz K
    (Column.ofRing P.V P.hd (fun l => P.A l • P.w))
  have h (c' : SFT.Cart (Sp.map (H.eval s)) (K s).Y P.V)
      (h' : (K s).v = Cell.Along.singleCart c') :
      P.matrix s i k =
        ∫ t in (0 : ℝ)..1, chartDensity ((K s).path i) (c'.hom.appTop.hom P.x)
          (c'.hom.appTop.hom P.y) (c'.hom.appTop.hom P.p) (c'.hom.appTop.hom P.q)
          (c'.hom.appTop.hom (P.A k)) t := by
    unfold matrix
    rw [P.readings.matrix_unique r s]
    exact matrix_of_ring P.hd P.x P.y P.p P.q P.A P.cop P.w P.hx P.hy K P.z P.hz
      c' h' i k
  have e : K s = L := Function.update_self s L P.loops
  rw [e] at h
  exact h c hv

end MarkedPlane
end SectionConjecture.LogBound.PlaneTest
