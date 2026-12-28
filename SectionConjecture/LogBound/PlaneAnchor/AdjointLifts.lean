import SectionConjecture.LogBound.PlaneAnchor.AdjointRank
import SectionConjecture.LogBound.PlaneAnchor.AdjointRestriction

/-!
# Projective lifts of both families of plane adjoints

Both coordinate systems use the same polynomial split. For the low
columns the two regular forms already agree. For the other columns
the primitive is written in the overlap ring.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneEquation

open CategoryTheory AlgebraicGeometry MvPolynomial PlaneTest Adjoint
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeometricFamilies Geo LogFam LogSch

variable {H : Hall} [IsNoetherianRing H.A] {d : ℕ} (c : Terms d → H.A)

/-- Integrands in the affine chart. -/
def affineScalar (N : Splits (form c) d) (i : FrameLabels d) : Γ((patch c 1).X, ⊤) :=
  planeEval (patch c 1) (ratio c 1 2) (ratio c 1 0) (frameColumn N i)

/-- Integrands in the chart at infinity. -/
def otherScalar (N : Splits (form c) d) : FrameLabels d → Γ((patch c 2).X, ⊤) :=
  Sum.elim (fun e => -(ratio c 2 1 ^ (d - 3 - (e.val 2 + e.val 0)) * ratio c 2 0 ^ e.val 0))
    (fun e => -patchEval c 2 (N e).R)

/-- The primitive of the difference of the two forms. -/
def primitive : FrameLabels d → Γ((overlap c).X, ⊤) :=
  Sum.elim (fun _ => 0) (fun e =>
    localVector c (toX c) 1 ^ (e.val 2 + 1) *
      localVector c (toZ c) 0 ^ (e.val 2 + 1 + (e.val 0 + 1)))

theorem eval_dehom (P : MvPolynomial (Fin 3) H.A) :
    planeEval (patch c 1) (ratio c 1 2) (ratio c 1 0) (dehom P) = patchEval c 1 P := by
  have h : (planeEval (patch c 1) (ratio c 1 2) (ratio c 1 0)).comp dehom =
      patchEval c 1 := by
    ext i
    · simp [planeEval, dehom, patchEval]
    · fin_cases i <;> simp [planeEval, dehom, patchEval, ratio_self]
  exact DFunLike.congr_fun h _

variable (N : Splits (form c) d) (hd : 3 ≤ d) (g : Generator c 1 2) (h : Generator c 2 1)

theorem affineScalar_low (e : Terms (d - 3)) :
    affineScalar c N (.inl e) = ratio c 1 2 ^ e.val 2 * ratio c 1 0 ^ e.val 0 := by
  change eval₂ (Sp.adj (patch c 1).π) ![ratio c 1 2, ratio c 1 0] (monomial (lowExp (d := d) e) (1 : H.A)) = _
  rw [eval₂_monomial, map_one, one_mul]
  simp [Finsupp.prod_fintype, Fin.prod_univ_two, lowExp]

include hd in
theorem low_regular (e : Terms (d - 3)) :
    Column.restrictForm (toZ c) (affineScalar c N (.inl e) • g.w) =
      Column.restrictForm (toX c) (otherScalar c N (.inl e) • h.w) := by
  have bound : e.val 2 + e.val 0 ≤ d - 3 := by
    have eq := e.property
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_three] at eq
    omega
  rw [affineScalar_low, pull_multiple, pull_multiple]
  simp only [otherScalar, Sum.elim_inl, map_mul, map_pow, map_neg]
  exact low_on_overlap c hd g h _ _ bound

include hd in
theorem column_difference (i : FrameLabels d) :
    Column.restrictForm (toZ c) (affineScalar c N i • g.w) -
      Column.restrictForm (toX c) (otherScalar c N i • h.w) =
    (rd (Sp.adj (overlap c).π)).dx₁ (primitive c i) := by
  cases i with
  | inl e =>
    rw [low_regular c N hd g h, sub_self]
    exact (map_zero _).symm
  | inr e =>
    rw [show affineScalar c N (.inr e) = -patchEval c 1 (N e).L from
      (eval_dehom c (-(N e).L)).trans (map_neg _ _)]
    exact high_on_overlap c hd g h (N e) (Nat.succ_pos _)

/-- The original classes and the representatives on the integration chart. -/
structure Lifted where
  z : FrameLabels d → (Cell.single (model c).sft).HN 1
  hz : ∀ k, Cell.pullN 1 (Cell.singleMap (incl c 1)) (z k) =
    Column.ringClass (patch c 1) (affineScalar c N k • g.w)

section Smooth

variable [Smooth (model c).sft.π] (dim : ∀ x, (model c).sft.π.rdim x = 1)

theorem smooth_open (O : (model c).X.Opens) : Smooth ((model c).sft.openSub O).π := by
  rw [← ((model c).sft.openImm O).over]
  infer_instance

include dim in
theorem dimension_open (O : (model c).X.Opens) (x : ((model c).sft.openSub O).X) :
    ((model c).sft.openSub O).π.rdim x = 1 := by
  rw [← ((model c).sft.openImm O).over, Scheme.Hom.rdim_comp, Scheme.Hom.rdim_of_etale,
    zero_add, dim]

include hd dim h in
theorem lift_adjoints [TopSite.LocalSlice.{0,0}] (top : IsUnit (eval ![1, 0, 0] (form c))) :
    Nonempty (Lifted c N g) := by
  have : Smooth (patch c 1).π := smooth_open c _
  have : Smooth (patch c 2).π := smooth_open c _
  have : Smooth (overlap c).π := smooth_open c _
  obtain ⟨z, hz, -⟩ := lift_columns (j := incl c 1) (k := incl c 2) (a := toZ c) (b := toX c)
    (patch_excision c top) (overlap_pullback c)
    (dimension_open c dim _) (dimension_open c dim _) (dimension_open c dim _)
    (fun k => affineScalar c N k • g.w) (fun k => otherScalar c N k • h.w)
    (primitive c) (column_difference c N hd g h)
  exact ⟨z, hz⟩

end Smooth
end SectionConjecture.LogBound.PlaneAnchor.PlaneEquation
