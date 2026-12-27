import SectionConjecture.LogBound.SeedEstimates.Puncture
import SectionConjecture.LogBound.SeedEstimates.LaurentKernel
import SectionConjecture.LogBound.SeedCategory.PivotKernel
import OAI.NumberTheory.Transcendence.Shared.Rank
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.IntegralFrames
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Common columns on the puncture for every step of a plan

Part 4 of #2721, trmark 95–161 and the Addendum, Proposition `prop:moving` (M3).
By induction on `Puncture`: the selected columns of the frame at a leaf, block sums at a
sum, the Betti matrix at a map, and at a comap the first rows of the cleared kernel columns
of `exists_laurent_kernelColumns` for the de Rham arrow beside the negated child columns.
The relation `PointComparison.Agree.P` converts between the Betti and de Rham arrows.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open OAI.AlgebraicGeometry.ZilberPink Availability
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open FlagInterpolation (Tape)
open scoped LaurentSeries
open scoped PowerSeries

/-- The columns of degree at least `j`, the others replaced by zero. -/
private def selCols {a b S : Type} [Zero S] (d : b → ℤ) (j : ℤ) (M : Matrix a b S) :
    Matrix a b S :=
  Matrix.of fun x y => if j ≤ d y then M x y else 0

private theorem range_selCols {a b K : Type} [Fintype b] [Field K] (Q : Matrix a b K)
    (d : b → ℤ) (j : ℤ) :
    LinearMap.range (selCols d j Q).mulVecLin = (FlagInterpolation.std d j).map Q.mulVecLin := by
  classical
  let δ : b → K := fun y => if j ≤ d y then 1 else 0
  have hQ : selCols d j Q = Q * Matrix.diagonal δ := by
    refine Matrix.ext fun x y => ?_
    rw [Matrix.mul_diagonal]
    by_cases h : j ≤ d y <;> simp [selCols, δ, h]
  have hD : LinearMap.range (Matrix.diagonal δ).mulVecLin = FlagInterpolation.std d j := by
    ext v
    change _ ↔ v ∈ Submodule.pi {i | d i < j} ⊥
    rw [Submodule.mem_pi]
    constructor
    · rintro ⟨x, rfl⟩ y hy
      have hy' : d y < j := hy
      change (Matrix.diagonal δ).mulVec x y ∈ (⊥ : Submodule K K)
      rw [Matrix.mulVec_diagonal, Submodule.mem_bot]
      simp [δ, not_le.mpr hy']
    · intro hv
      refine ⟨v, funext fun y => ?_⟩
      rw [Matrix.mulVecLin_apply, Matrix.mulVec_diagonal]
      by_cases h : j ≤ d y
      · simp [δ, h]
      · have hy : v y = 0 := (Submodule.mem_bot K).mp (hv y (not_le.mp h))
        simp [δ, h, hy]
  rw [hQ, Matrix.mulVecLin_mul, LinearMap.range_comp, hD]

private theorem analyticAt_selCols {a b : Type} (d : b → ℤ) (j : ℤ) (M : ℂ → Matrix a b ℂ)
    (hM : ∀ x y, AnalyticAt ℂ (fun z => M z x y) 0) :
    ∀ x y, AnalyticAt ℂ (fun z => selCols d j (M z) x y) 0 := by
  intro x y
  by_cases h : j ≤ d y
  · simpa [selCols, h] using hM x y
  · simpa [selCols, h] using analyticAt_const

private theorem laurentMatrix_selCols {a b : Type} (d : b → ℤ) (j : ℤ) (M : ℂ → Matrix a b ℂ) :
    laurentMatrix (fun z => selCols d j (M z)) = selCols d j (laurentMatrix M) := by
  refine Matrix.ext fun x y => ?_
  by_cases h : j ≤ d y
  · have hf : (fun z => selCols d j (M z) x y) = fun z => M z x y :=
      funext fun z => by simp [selCols, h]
    simp only [selCols, Matrix.of_apply, h, ite_true]
    change algebraMap ℂ⟦X⟧ ℂ⸨X⸩ (taylorSeries 0 fun z => selCols d j (M z) x y) =
      algebraMap ℂ⟦X⟧ ℂ⸨X⸩ (taylorSeries 0 fun z => M z x y)
    rw [hf]
  · simp only [selCols, Matrix.of_apply, h, ite_false]
    change algebraMap ℂ⟦X⟧ ℂ⸨X⸩ (taylorSeries 0 fun z => selCols d j (M z) x y) = 0
    simp [selCols, h]

private theorem algebraMap_C (c : ℂ) :
    algebraMap ℂ⟦X⟧ ℂ⸨X⸩ (PowerSeries.C c) = algebraMap ℂ ℂ⸨X⸩ c := by
  rw [LaurentSeries.coe_algebraMap, HahnSeries.ofPowerSeries_C, HahnSeries.C_eq_algebraMap]

private theorem analyticAt_const_mul {a b c : Type} [Fintype a] (C : Matrix c a ℂ)
    (M : ℂ → Matrix a b ℂ) (hM : ∀ x y, AnalyticAt ℂ (fun z => M z x y) 0) :
    ∀ x y, AnalyticAt ℂ (fun z => (C * M z) x y) 0 := by
  intro x y
  simp only [Matrix.mul_apply]
  exact Finset.univ.analyticAt_fun_sum fun c _ => analyticAt_const.mul (hM c y)

private theorem laurentMatrix_const_mul {a b c : Type} [Fintype a] (C : Matrix c a ℂ)
    (M : ℂ → Matrix a b ℂ) (hM : ∀ x y, AnalyticAt ℂ (fun z => M z x y) 0) :
    laurentMatrix (fun z => C * M z) = castL C * laurentMatrix M := by
  refine Matrix.ext fun x y => ?_
  change algebraMap ℂ⟦X⟧ ℂ⸨X⸩ (taylorSeries 0 fun z => ∑ c, C x c * M z c y) =
    ∑ c, algebraMap ℂ ℂ⸨X⸩ (C x c) * algebraMap ℂ⟦X⟧ ℂ⸨X⸩ (taylorSeries 0 fun z => M z c y)
  rw [taylorSeries_fun_sum (f := fun c z => C x c * M z c y)
    (fun c _ => analyticAt_const.mul (hM c y)), map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [taylorSeries_const_mul, map_mul, algebraMap_C]

private theorem range_fromBlocks {m n p q K : Type} [Fintype p] [Fintype q] [Field K]
    (M : Matrix m p K) (N : Matrix n q K) :
    LinearMap.range (Matrix.fromBlocks M 0 0 N).mulVecLin =
      ((LinearMap.range M.mulVecLin).prod (LinearMap.range N.mulVecLin)).comap
        (vecSumEquiv m n K).symm.toLinearMap := by
  ext v
  simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, Submodule.mem_comap,
    Submodule.mem_prod, LinearEquiv.coe_coe]
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨⟨x ∘ Sum.inl, ?_⟩, ⟨x ∘ Sum.inr, ?_⟩⟩
    · funext i
      simp [vecSumEquiv, Matrix.fromBlocks_mulVec, Matrix.mulVec, dotProduct]
    · funext i
      simp [vecSumEquiv, Matrix.fromBlocks_mulVec, Matrix.mulVec, dotProduct]
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    refine ⟨Sum.elim x y, funext fun i => ?_⟩
    rcases i with i | i
    · simpa [Matrix.fromBlocks_mulVec, Matrix.mulVec, dotProduct, vecSumEquiv] using
        congrFun hx i
    · simpa [Matrix.fromBlocks_mulVec, Matrix.mulVec, dotProduct, vecSumEquiv] using
        congrFun hy i

private theorem range_pull {m n r K : Type} [Fintype n] [Fintype r] [Field K]
    (f : Matrix m n K) (C : Matrix m r K) (B : Matrix (n ⊕ r) (n ⊕ r) K)
    (h : LinearMap.range B.mulVecLin = LinearMap.ker (Matrix.fromCols f (-C)).mulVecLin) :
    (LinearMap.range C.mulVecLin).comap f.mulVecLin =
      LinearMap.range (B.submatrix Sum.inl id).mulVecLin := by
  have eq (v : n ⊕ r → K) : (B.submatrix Sum.inl id).mulVec v = B.mulVec v ∘ Sum.inl := rfl
  ext v
  change (∃ y, C.mulVec y = f.mulVec v) ↔ ∃ z, (B.submatrix Sum.inl id).mulVec z = v
  constructor
  · rintro ⟨y, hy⟩
    have hv : Sum.elim v y ∈ LinearMap.ker (Matrix.fromCols f (-C)).mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.fromCols_mulVec_sumElim,
        Matrix.neg_mulVec, hy, add_neg_cancel]
    rw [← h] at hv
    obtain ⟨z, hz⟩ := hv
    refine ⟨z, ?_⟩
    rw [eq, ← Matrix.mulVecLin_apply, hz]
    rfl
  · rintro ⟨z, rfl⟩
    have hz : B.mulVec z ∈ LinearMap.range B.mulVecLin := ⟨z, rfl⟩
    rw [h, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.fromCols_mulVec, Matrix.neg_mulVec,
      ← sub_eq_add_neg, sub_eq_zero] at hz
    exact ⟨B.mulVec z ∘ Sum.inr, hz.symm⟩

private theorem map_unit {m K : Type} [Fintype m] [DecidableEq m] [Field K] (U : GL m K)
    (S : Submodule K (m → K)) : S.map U.val.mulVecLin = S.comap (U⁻¹).val.mulVecLin := by
  ext v
  simp only [Submodule.mem_map, Submodule.mem_comap, Matrix.mulVecLin_apply]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rwa [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
  · intro hv
    exact ⟨_, hv, by rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]⟩

private theorem inv_mul_of_agree {m n S : Type} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] [CommRing S] (P : GL m S) (Q : GL n S) (D b : Matrix n m S)
    (h : Q.val * D = b * P.val) : Q⁻¹.val * b = D * P⁻¹.val := by
  calc Q⁻¹.val * b = Q⁻¹.val * (b * P.val) * P⁻¹.val := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
    _ = D * P⁻¹.val := by rw [← h, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]

/-- Carry analytic columns through the ordered tree. -/
theorem Puncture.columns :
  ∀ {R P : Type} [CommRing R] [Tangent.Current] {φ : P → R →+* ℂ}
    {n : FI} {B : P → PointComparison n}
    {Y : ∀ (K : Type) [Field K], (R →+* K) → ModuleFlag K⸨X⸩ n}
    {p : P} {d : Plan φ n B Y} {G : ℂ → Tape ℂ n},
    Puncture p d G → ∀ j : ℤ, CommonColumns (B p).P (Y ℂ (φ p)) G j := by
  intro R P _ _ φ n B Y p d G h
  induction h with
  | fuel s e U hU ht =>
    intro j
    let L := (s.shot p).P
    refine ⟨s.n.α, inferInstance, fun z => L.val * selCols e j (U z),
      analyticAt_const_mul _ _ (analyticAt_selCols e j U hU), ?_, ?_⟩
    · refine Filter.Eventually.of_forall fun z => ?_
      change (FlagInterpolation.std e j).map (L.val * U z).mulVecLin = _
      rw [Matrix.mulVecLin_mul L.val (selCols e j (U z)), LinearMap.range_comp, range_selCols,
        ← Submodule.map_comp, ← Matrix.mulVecLin_mul]
    · have hf : (fun z => L⁻¹.val * (L.val * selCols e j (U z))) = fun z => selCols e j (U z) :=
        funext fun z => by rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
      rw [ht, hf, laurentMatrix_selCols, range_selCols]
      rfl
  | @plus i k Xc Yc F G a c A C left right ihl ihr =>
    intro j
    obtain ⟨J₁, _, A₁, hA₁, hG₁, hY₁⟩ := ihl j
    obtain ⟨J₂, _, A₂, hA₂, hG₂, hY₂⟩ := ihr j
    refine ⟨J₁ ⊕ J₂, inferInstance, fun z => Matrix.fromBlocks (A₁ z) 0 0 (A₂ z), ?_, ?_, ?_⟩
    · rintro (a | a) (b | b)
      · exact hA₁ a b
      · exact analyticAt_const
      · exact analyticAt_const
      · exact hA₂ a b
    · filter_upwards [hG₁, hG₂] with z h₁ h₂
      change ((A z j).prod (C z j)).comap _ = _
      rw [h₁, h₂, range_fromBlocks]
    · have hinv : ((Xc p).sum (Yc p)).P⁻¹.val =
          Matrix.fromBlocks (Xc p).P⁻¹.val 0 0 (Yc p).P⁻¹.val := glSum_inv_val _
      rw [hinv]
      have hf : (fun z => Matrix.fromBlocks (Xc p).P⁻¹.val 0 0 (Yc p).P⁻¹.val *
          Matrix.fromBlocks (A₁ z) 0 0 (A₂ z)) =
          fun z => Matrix.fromBlocks ((Xc p).P⁻¹.val * A₁ z) 0 0 ((Yc p).P⁻¹.val * A₂ z) :=
        funext fun z => by simp [Matrix.fromBlocks_multiply]
      rw [hf]
      have hL : laurentMatrix (fun z => Matrix.fromBlocks ((Xc p).P⁻¹.val * A₁ z) 0 0
          ((Yc p).P⁻¹.val * A₂ z)) =
          Matrix.fromBlocks (laurentMatrix fun z => (Xc p).P⁻¹.val * A₁ z) 0 0
            (laurentMatrix fun z => (Yc p).P⁻¹.val * A₂ z) := by
        refine Matrix.ext fun a b => ?_
        rcases a with a | a <;> rcases b with b | b
        · rfl
        · change algebraMap ℂ⟦X⟧ ℂ⸨X⸩ (taylorSeries 0 fun _ => 0) = 0
          simp
        · change algebraMap ℂ⟦X⟧ ℂ⸨X⸩ (taylorSeries 0 fun _ => 0) = 0
          simp
        · rfl
      rw [hL, range_fromBlocks, ← hY₁, ← hY₂]
      rfl
  | @map i k Xc Yc F a A f hf hs child ih =>
    intro j
    obtain ⟨J₁, _, A₁, hA₁, hG₁, hY₁⟩ := ih j
    let b := f.betti.map (algebraMap ℚ ℂ)
    let D := f.dr.map (φ p)
    refine ⟨J₁, inferInstance, fun z => b * A₁ z, analyticAt_const_mul _ _ hA₁, ?_, ?_⟩
    · filter_upwards [hG₁] with z h₁
      change (A z j).map b.mulVecLin = _
      rw [h₁, Matrix.mulVecLin_mul, LinearMap.range_comp]
    · have hD := inv_mul_of_agree _ _ D b (hf p).P
      have hfun : (fun z => (Yc p).P⁻¹.val * (b * A₁ z)) =
          fun z => D * ((Xc p).P⁻¹.val * A₁ z) :=
        funext fun z => by rw [← Matrix.mul_assoc, hD, Matrix.mul_assoc]
      rw [hfun, laurentMatrix_const_mul D _ (analyticAt_const_mul _ _ hA₁),
        Matrix.mulVecLin_mul, LinearMap.range_comp, ← hY₁]
      rfl
  | @comap i k Xc Yc G a C f hf hi child ih =>
    intro j
    classical
    obtain ⟨J₁, _, C₁, hC₁, hG₁, hY₁⟩ := ih j
    let b := f.betti.map (algebraMap ℚ ℂ)
    let D := f.dr.map (φ p)
    let Ch := fun z => (Yc p).P⁻¹.val * C₁ z
    have hCh : ∀ x y, AnalyticAt ℂ (fun z => Ch z x y) 0 := analyticAt_const_mul _ _ hC₁
    let T := fun z => Matrix.fromCols D (-(Ch z))
    have hT : ∀ x y, AnalyticAt ℂ (fun z => T z x y) 0 := by
      rintro x (y | y)
      · exact analyticAt_const
      · exact (hCh x y).neg
    obtain ⟨r, s, hK⟩ := exists_laurent_kernelColumns T hT
    obtain ⟨-, hKa, hKev, hKL⟩ := hK
    let K := fun z => SeedCategory.Pivot.kernelColumns (T z) r s
    refine ⟨i.α ⊕ J₁, inferInstance, fun z => (Xc p).P.val * (K z).submatrix Sum.inl id,
      analyticAt_const_mul _ _ (fun x y => hKa (Sum.inl x) y), ?_, ?_⟩
    · filter_upwards [hG₁, hKev] with z h₁ h₂
      change (C z j).comap b.mulVecLin = _
      rw [h₁, Matrix.mulVecLin_mul, LinearMap.range_comp, ← range_pull D (Ch z) (K z) h₂.2,
        Matrix.mulVecLin_mul, LinearMap.range_comp, map_unit, map_unit, inv_inv,
        ← Submodule.comap_comp, ← Submodule.comap_comp, ← Matrix.mulVecLin_mul,
        ← Matrix.mulVecLin_mul, ← Matrix.mul_assoc, (hf p).P, Matrix.mul_assoc, Units.mul_inv,
        Matrix.mul_one]
    · have hfun : (fun z => (Xc p).P⁻¹.val * ((Xc p).P.val * (K z).submatrix Sum.inl id)) =
          fun z => (K z).submatrix Sum.inl id :=
        funext fun z => by rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
      have hLT : laurentMatrix T = Matrix.fromCols (castL D) (-(laurentMatrix Ch)) := by
        refine Matrix.ext fun x y => ?_
        rcases y with y | y
        · change algebraMap ℂ⟦X⟧ ℂ⸨X⸩ (taylorSeries 0 fun _ => D x y) =
            algebraMap ℂ ℂ⸨X⸩ (D x y)
          rw [taylorSeries_const, algebraMap_C]
        · change algebraMap ℂ⟦X⟧ ℂ⸨X⸩ (taylorSeries 0 fun z => -(Ch z x y)) =
            -algebraMap ℂ⟦X⟧ ℂ⸨X⸩ (taylorSeries 0 fun z => Ch z x y)
          rw [taylorSeries_fun_neg, map_neg]
      rw [hfun]
      change ((G ℂ (φ p)) j).comap (castL D).mulVecLin =
        LinearMap.range ((laurentMatrix K).submatrix Sum.inl id).mulVecLin
      rw [hY₁]
      exact range_pull (castL D) (laurentMatrix Ch) (laurentMatrix K) (hKL.trans (by rw [hLT]))

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
