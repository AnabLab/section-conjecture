import OAI.NumberTheory.Transcendence.Groups.Group.Localization
import OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds.IntegralFlags
import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Split integral arrows and their dyadic turns

Trmark 8–16, 189–196 and trwindow 92–116. Fix the basis at the child.
Use the image lattice for a quotient and the intersection lattice
for a subobject. A splitting over the integers need not commute with
the turns. It gives an integral formula for each induced action and
for its inverse. Only then reduce to any of the finite levels.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Motion

open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds.SchwarzBounds
open LatticeSplittings

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

local notation "iq" => Int.castRingHom ℚ
local notation "iz" => Int.castRingHom ℤ_[2]
local notation "id₂" => Int.castRingHom ℚ_[2]
local notation "up₂" => algebraMap ℤ_[2] ℚ_[2]
local notation "mod₂" => PadicInt.toZModPow (p := 2)

/-- An image in the specified child basis. The chosen coordinates on
the target are fixed before any arithmetic return or level. -/
theorem image_frame (B : Matrix J I ℚ) (epi : Function.Surjective B.mulVec) (g : GL I ℚ) :
    ∃ (h : GL J ℚ) (C : Matrix J I ℤ) (D : Matrix I J ℤ),
      h.val * B * g⁻¹.val = C.map iq ∧ C * D = 1 ∧
      (∀ v, Integral v ↔ ∃ u, Integral u ∧ C.map iq *ᵥ u = v) ∧
      ∀ k, (C.map iz).map (mod₂ k) * (D.map iz).map (mod₂ k) = 1 := by
  obtain ⟨h, C, D, split, e⟩ := split_epi _ (msurj_mul epi (msurj_gl g⁻¹))
  refine ⟨h, C, D, (Matrix.mul_assoc ..).trans e, split, image split, fun k => ?_⟩
  rw [← Matrix.map_mul, ← Matrix.map_mul, split, Matrix.map_one _ (map_zero iz) (map_one iz),
    Matrix.map_one _ (map_zero _) (map_one _)]

/-- The subobject inherits the intersection with the given child lattice. -/
theorem intersection_frame (B : Matrix J I ℚ) (mono : Function.Injective B.mulVec) (h : GL J ℚ) :
    ∃ (g : GL I ℚ) (C : Matrix J I ℤ) (D : Matrix I J ℤ),
      h.val * B * g⁻¹.val = C.map iq ∧ D * C = 1 ∧
      (∀ v, Integral (C.map iq *ᵥ v) ↔ Integral v) ∧
      ∀ k, (D.map iz).map (mod₂ k) * (C.map iz).map (mod₂ k) = 1 := by
  obtain ⟨g, C, D, split, e⟩ := split_mono _ (minj_mul (minj_gl h) mono)
  refine ⟨g⁻¹, C, D, by rw [inv_inv, e], split, intersection split, fun k => ?_⟩
  rw [← Matrix.map_mul, ← Matrix.map_mul, split, Matrix.map_one _ (map_zero iz) (map_one iz),
    Matrix.map_one _ (map_zero _) (map_one _)]

variable {X : GL I ℚ_[2]} {Y : GL J ℚ_[2]} {C : Matrix J I ℤ} {D : Matrix I J ℤ}

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
private theorem cast_dyadic (C : Matrix J I ℤ) :
    (C.map iz).map up₂ = C.map id₂ := by
  ext i j
  exact map_intCast up₂ _

private theorem lift_pair (A : GL I ℚ_[2]) (u v : Matrix I I ℤ_[2])
    (e : u.map up₂ = A.val) (f : v.map up₂ = A⁻¹.val) :
    ∃ a : GL I ℤ_[2], GeneralLinearGroup.map up₂ a = A := by
  apply exists_GL_map _ (IsFractionRing.injective ℤ_[2] ℚ_[2])
  rintro ⟨(_|_), i, j⟩
  · exact ⟨u i j, congrFun (congrFun e i) j⟩
  · exact ⟨v i j, congrFun (congrFun f i) j⟩

/-- Both actions reduce in the same square at every exponent. -/
def SquareAt (C : Matrix J I ℤ) (x : GL I ℤ_[2]) (y : GL J ℤ_[2]) : Prop :=
  ∀ k, (C.map iz).map (mod₂ k) * x.val.map (mod₂ k) =
    y.val.map (mod₂ k) * (C.map iz).map (mod₂ k)

theorem squareAt_of_map (e : C.map id₂ * X.val = Y.val * C.map id₂)
    {x : GL I ℤ_[2]} {y : GL J ℤ_[2]}
    (hx : GeneralLinearGroup.map up₂ x = X) (hy : GeneralLinearGroup.map up₂ y = Y) :
    SquareAt C x y := by
  subst X Y
  have h : C.map iz * x.val = y.val * C.map iz := by
    apply Matrix.map_injective (IsFractionRing.injective ℤ_[2] ℚ_[2])
    beta_reduce
    rw [Matrix.map_mul, Matrix.map_mul, cast_dyadic]
    exact e
  exact fun k => msq_map (mod₂ k) h

private theorem quotient_formula (split : C * D = 1)
    (e : C.map id₂ * X.val = Y.val * C.map id₂)
    {x : GL I ℤ_[2]} (hx : GeneralLinearGroup.map up₂ x = X) :
    (C.map iz * x.val * D.map iz).map up₂ = Y.val := by
  subst X
  rw [Matrix.map_mul, Matrix.map_mul, cast_dyadic, cast_dyadic]
  change C.map id₂ * (GeneralLinearGroup.map up₂ x).val * D.map id₂ = _
  rw [e, Matrix.mul_assoc, ← Matrix.map_mul, split, Matrix.map_one _ (map_zero _) (map_one _),
    Matrix.mul_one]

private theorem subobject_formula (split : D * C = 1)
    (e : C.map id₂ * X.val = Y.val * C.map id₂)
    {y : GL J ℤ_[2]} (hy : GeneralLinearGroup.map up₂ y = Y) :
    (D.map iz * y.val * C.map iz).map up₂ = X.val := by
  subst Y
  rw [Matrix.map_mul, Matrix.map_mul, cast_dyadic, cast_dyadic]
  change D.map id₂ * (GeneralLinearGroup.map up₂ y).val * C.map id₂ = _
  rw [Matrix.mul_assoc, ← e, ← Matrix.mul_assoc, ← Matrix.map_mul, split,
    Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul]

theorem quotient_turn (split : C * D = 1) (e : C.map id₂ * X.val = Y.val * C.map id₂)
    {x : GL I ℤ_[2]} (hx : GeneralLinearGroup.map up₂ x = X) :
    ∃ y : GL J ℤ_[2], GeneralLinearGroup.map up₂ y = Y ∧ SquareAt C x y := by
  obtain ⟨y, hy⟩ := lift_pair Y _ _ (quotient_formula split e hx)
    (quotient_formula split (msq_inv e) ((_root_.map_inv _ x).trans (congrArg Inv.inv hx)))
  exact ⟨y, hy, squareAt_of_map e hx hy⟩

theorem subobject_turn (split : D * C = 1) (e : C.map id₂ * X.val = Y.val * C.map id₂)
    {y : GL J ℤ_[2]} (hy : GeneralLinearGroup.map up₂ y = Y) :
    ∃ x : GL I ℤ_[2], GeneralLinearGroup.map up₂ x = X ∧ SquareAt C x y := by
  obtain ⟨x, hx⟩ := lift_pair X _ _ (subobject_formula split e hy)
    (subobject_formula split (msq_inv e) ((_root_.map_inv _ y).trans (congrArg Inv.inv hy)))
  exact ⟨x, hx, squareAt_of_map e hx hy⟩

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Motion
