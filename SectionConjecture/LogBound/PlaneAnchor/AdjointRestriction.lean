import SectionConjecture.LogBound.PlaneAnchor.AdjointGenerators
import SectionConjecture.LogBound.PlaneAnchor.AdjointTransition
import SectionConjecture.LogBound.PlaneAnchor.OpenLifts

/-!
# Pulling both normalized forms back to the intersection

The opposite affine coordinates are t = 1/x and r = y/x. We verify the
relations on the section ring and use the same relative differential on
the intersection for the two sets of columns.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneEquation

open CategoryTheory AlgebraicGeometry MvPolynomial PlaneTest Adjoint
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeometricFamilies Geo LogFam LogSch

variable {H : Hall} {V W : SchFT H.A}

theorem pull_multiple (a : W ⟶ V) (p : Γ(V.X, ⊤))
    (w : (rd (Sp.adj V.π)).cdga.Piece 1) :
    Column.restrictForm a (p • w) = a.hom.appTop.hom p • Column.restrictForm a w := by
  unfold Column.restrictForm
  erw [LinearMap.map_smulₛₗ]
  rfl

theorem pull_dx (a : W ⟶ V) (x : Γ(V.X, ⊤)) :
    Column.restrictForm a ((rd (Sp.adj V.π)).dx₁ x) =
      (rd (Sp.adj W.π)).dx₁ (a.hom.appTop.hom x) := by
  unfold Column.restrictForm
  exact Diff.Allows.pieceMap_dx₁ _ _

private theorem leibniz (W : SchFT H.A) (x y : Γ(W.X, ⊤)) :
    (rd (Sp.adj W.π)).dx₁ (x * y) =
      x • (rd (Sp.adj W.π)).dx₁ y + y • (rd (Sp.adj W.π)).dx₁ x := by
  simpa only [map_add, map_smul, Diff.gen_dx] using
    congrArg (rd (Sp.adj W.π)).gen (Diff.dx_mul (rd (Sp.adj W.π)) x y)

variable [IsNoetherianRing H.A] {d : ℕ} (c : Terms d → H.A) {i j : Fin 3}

/-- The evaluated homogeneous coordinates on an arbitrary restriction. -/
def localVector (a : W ⟶ patch c i) (k : Fin 3) : Γ(W.X, ⊤) :=
  a.hom.appTop.hom (ratio c i k)

theorem pull_eval (a : W ⟶ patch c i) (P : MvPolynomial (Fin 3) H.A) :
    a.hom.appTop.hom (patchEval c i P) =
      eval₂Hom (Sp.adj W.π) (localVector c a) P := by
  have eq : a.hom.appTop.hom.comp (Sp.adj (patch c i).π) = Sp.adj W.π := by
    ext r
    change a.hom.appTop (Sp.adj (patch c i).π r) = _
    rw [← Sp.adj_comp, a.over]
  unfold patchEval
  rw [map_eval₂Hom, eq]
  rfl

theorem pull_generator (a : W ⟶ patch c i) (g : Generator c i j) :
    let E := eval₂Hom (Sp.adj W.π) (localVector c a)
    let D := (rd (Sp.adj W.π)).dx₁
    let u := Column.restrictForm a g.w
    E (form c) = 0 ∧
    IsCoprime (E (pderiv 0 (form c))) (-E (pderiv j (form c))) ∧
    D (localVector c a j) = E (pderiv 0 (form c)) • u ∧
    D (localVector c a 0) = (-E (pderiv j (form c))) • u := by
  have h := congrArg (Column.restrictForm a) g.first
  have k := congrArg (Column.restrictForm a) g.second
  have hcop := g.cop.map a.hom.appTop.hom
  rw [pull_dx, pull_multiple, pull_eval] at h
  rw [pull_dx, pull_multiple, map_neg, pull_eval] at k
  rw [pull_eval, map_neg, pull_eval] at hcop
  refine ⟨?_, hcop, h, k⟩
  rw [← pull_eval, show patchEval c i (form c) = 0 from patch_equation c i, map_zero]


local notation "zv" => localVector c (toZ c)
local notation "xv" => localVector c (toX c)
local notation "zω" => Column.restrictForm (toZ c)
local notation "xη" => Column.restrictForm (toX c)

theorem z_vector : (zv) = ![(zv) 0, 1, (zv) 2] := by
  funext j
  fin_cases j
  · rfl
  · change (toZ c).hom.appTop.hom (ratio c 1 1) = 1
    rw [ratio_self, map_one]
  · rfl

theorem x_vector : (xv) = ![(xv) 0, (xv) 1, 1] := by
  funext j
  fin_cases j
  · rfl
  · rfl
  · change (toX c).hom.appTop.hom (ratio c 2 2) = 1
    rw [ratio_self, map_one]

theorem invert_ratio : (zv) 2 * (xv) 1 = 1 := by
  rw [mul_comm]
  exact (ratio_overlap c 2).trans (by rw [ratio_self, map_one])

variable (hd : 3 ≤ d) (g : Generator c 1 2) (h : Generator c 2 1)

include hd in
theorem low_on_overlap (a b : ℕ) (hab : a + b ≤ d - 3) :
    (zv 2 ^ a * zv 0 ^ b) • zω g.w =
    (-(xv 1 ^ (d - 3 - (a + b)) * xv 0 ^ b)) • xη h.w := by
  have ex := pull_generator c (toZ c) g
  have et := pull_generator c (toX c) h
  rw [z_vector c] at ex
  rw [x_vector c] at et
  exact (low_transition (rd (Sp.adj (overlap c).π)).dx₁ (leibniz _) hd (homogeneous c) (invert_ratio c)
    (ratio_overlap c 0) ex.1 ex.2.2.1 ex.2.2.2 et.2.2.1 et.2.2.2 ex.2.1).2 a b hab

include hd in
theorem high_on_overlap {a b : ℕ} (N : Numerators (form c) d a b) (ha : 0 < a) :
    zω ((-patchEval c 1 N.L) • g.w) - xη ((-patchEval c 2 N.R) • h.w) =
      (rd (Sp.adj (overlap c).π)).dx₁ (xv 1 ^ a * zv 0 ^ (a + b)) := by
  have ex := pull_generator c (toZ c) g
  have et := pull_generator c (toX c) h
  rw [z_vector c] at ex
  rw [x_vector c] at et
  rw [pull_multiple, pull_multiple, map_neg, map_neg, pull_eval, pull_eval,
    z_vector c, x_vector c]
  exact high_transition (rd (Sp.adj (overlap c).π)).dx₁ (leibniz _) hd (homogeneous c) (invert_ratio c)
    (ratio_overlap c 0) ex.1 ex.2.2.1 ex.2.2.2 et.2.2.1 et.2.2.2 ex.2.1 N ha

end SectionConjecture.LogBound.PlaneAnchor.PlaneEquation
