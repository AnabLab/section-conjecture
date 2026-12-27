import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.Cov
import SectionConjecture.LogBound.Requests

/-!
# The flag of the two realizations of the intermediate polynomials

Trperiod 1097–1131 (§14.2, the flag `eq:flag`) and addendum,
Proposition `prop:L142` (i) and (iii). On `V ⊕ D` take the algebraic
de Rham frame: the monomials `w^μ`, `|μ| ≤ d`, of `V = Sym^d E^∨` on
the slice `t₀ = 1` in the de Rham coordinates `w = Ωx' - log Y'` of
`eq:path`, and for each `μ` the centred monomials `u^ν`, `|ν| < R`, of
`D_μ`, with `u = τ(𝓛' - ℓ')`. In this frame the rows
`r_μ = e_μ - c_μ` of `eq:relative` are constant vectors: `e_μ(D)` is
the constant coefficient of `D_μ` and `c_μ(P)` is `(-1)^{|μ|}` times
the coefficient of `w^μ` in `P`. The dependence on the endpoint
enters only through the connection, whose matrix involves the
derivative of `log_{B'} Y'` in the invariant forms and the logarithmic
derivatives of the torus chart `y'`.

The step `i - R` of the flag, `1 ≤ i ≤ R`, is the common kernel of
the covariant derivatives of the rows of order at most `i - 1` along
the coordinates `y'`. It is the whole space through step `-R` and zero
above step zero. The flag is Griffiths transverse for every
derivation, since the `y'` are independent coordinates. This is the
input to the generation theorem of [M] (`thm:Mgeneration`), in the
form of `FormalFlags.ModuleFlag.Good` and `FormalFlags.ModuleFlag.Griff`.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PeriodFlags

noncomputable section

open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags
open Matrix

variable {K : Type} [Field K] [CharZero K] {h : ℕ}

/-- Algebraic data of trperiod §14 at the generic point of `B'`: the
étale torus chart `y'` (trperiod 1098) with the derivations along its
coordinates, and the derivative of `log_{B'} Y'` in the basis of
invariant forms of `eq:path`. The torus and `B'` both have dimension
`h`, the number of invariant one-forms (trperiod 1051–1058). -/
structure FlagData (K : Type) [Field K] [CharZero K] (h : ℕ) where
  /-- The coordinates of the étale torus chart `y'`. -/
  y : Fin h → K
  y_ne : ∀ j, y j ≠ 0
  /-- Differentiation along the coordinate `y'_j`. -/
  δ : Fin h → Derivation ℚ K K
  δ_y : ∀ j k, δ j (y k) = if j = k then 1 else 0
  /-- The `y'` are independent coordinates. -/
  span : ∀ D : Derivation ℚ K K, D = ∑ j, D (y j) • δ j
  /-- The derivative of `log_{B'} Y'` along a derivation, in the
  invariant forms. -/
  dlog : Derivation ℚ K K →ₗ[K] (Fin h → K)

/-- The algebraic de Rham frame of `V ⊕ D`: the monomials `w^μ` of `P`,
indexed by `Request h d`, then the monomials `u^ν` of each `D_μ`, indexed
by `JointPlan.Centres.Coeff h d R = Request h d × Request h (R - 1)`. -/
abbrev Ix (h d R : ℕ) := Request h d ⊕ (Request h d × Request h (R - 1))

/-- Differentiation in the `i`-th variable on coefficient columns
indexed by exponents. -/
def diffMat {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ} (e : ι → Fin m → ℕ) (i : Fin m) :
    Matrix ι ι K :=
  Matrix.of fun α β => if e β = e α + Pi.single i 1 then ((e α i + 1 : ℕ) : K) else 0

variable (S : FlagData K h) (d R : ℕ)

/-- The connection on `V`: a flat section is a polynomial in the Betti
coordinates `Ω⁻¹(w + log Y')`. -/
def connV (D : Derivation ℚ K K) : Matrix (Request h d) (Request h d) K :=
  -∑ i, S.dlog D i • diffMat (Request.exp (d := d)) i

/-- The connection on each `D_μ`: a flat section has constant
coefficients in `𝓛' = (u + log y') / τ`. -/
def connD (D : Derivation ℚ K K) : Matrix (Request h (R - 1)) (Request h (R - 1)) K :=
  -∑ j, (D (S.y j) / S.y j) • diffMat (Request.exp (d := R - 1)) j

/-- The connection matrix of `V ⊕ D` in the algebraic de Rham frame. -/
def conn : Coeff K (Ix h d R) := fun D =>
  Matrix.fromBlocks (connV S d D) 0 0
    (Matrix.of fun p q => if p.1 = q.1 then connD S R D p.2 q.2 else 0)

/-- The dual connection on rows. -/
def rowCov (D : Derivation ℚ K K) : Module.End ℚ (Ix h d R → K) where
  toFun r := D ∘ r - (conn S d R D)ᵀ *ᵥ r
  map_add' r s := by
    funext x
    simp only [Function.comp_apply, map_add, mulVec_add, Pi.add_apply, Pi.sub_apply]
    ring
  map_smul' c r := by
    funext x
    simp only [Function.comp_apply, Pi.smul_apply, Derivation.map_smul, mulVec_smul,
      Pi.sub_apply, RingHom.id_apply, smul_sub]

/-- Covariant differentiation of rows along the coordinate `y'_j`. -/
def rowCovAt (j : Fin h) : Module.End ℚ (Ix h d R → K) := rowCov S d R (S.δ j)

/-- Pairing with a row. -/
def pairing (v : Ix h d R → K) : (Ix h d R → K) →ₗ[K] K where
  toFun s := v ⬝ᵥ s
  map_add' s t := dotProduct_add v s t
  map_smul' c s := by simp [dotProduct_smul]

/-- The row `r_μ = e_μ - c_μ` of `eq:relative` and `eq:flag`: the
constant coefficient of `D_μ` minus `(-1)^{|μ|}` times the coefficient
of `w^μ` in `P`. The constant monomial is `default`. -/
def row (μ : Request h d) : Ix h d R → K :=
  Pi.single (Sum.inr (μ, default)) 1 - ((-1 : K) ^ μ.degree) • Pi.single (Sum.inl μ) 1

/-- The flag `eq:flag` on `V ⊕ D`. The step `k`, for `-R < k ≤ 0`, is
the common kernel of the covariant derivatives of the rows along the
coordinates `y'`, of order less than `k + R`. -/
def flag : ModuleFlag K (Ix h d R) := fun k =>
  if k ≤ -(R : ℤ) then ⊤ else if 0 < k then ⊥ else
    ⨅ μ, ⨅ w : List (Fin h), ⨅ (_ : (w.length : ℤ) < k + R),
      LinearMap.ker (pairing d R (word (rowCovAt S d R) w (row d R μ)))

/-- Differentiating a pairing of a row with a vector uses the dual
connection on the row and the connection on the vector. -/
theorem deriv_pairing (D : Derivation ℚ K K) (r s : Ix h d R → K) :
    D (r ⬝ᵥ s) = rowCov S d R D r ⬝ᵥ s + r ⬝ᵥ covK (conn S d R) D s := by
  have key : D (r ⬝ᵥ s) = (D ∘ r) ⬝ᵥ s + r ⬝ᵥ (D ∘ s) := by
    simp only [dotProduct, map_sum, Derivation.leibniz, smul_eq_mul, Function.comp_apply,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [rowCov, LinearMap.coe_mk, AddHom.coe_mk, covK, cov_apply]
  rw [key, sub_dotProduct, dotProduct_add, mulVec_transpose, dotProduct_mulVec]
  abel

/-- The connection depends on a derivation only through its values on
the coordinates `y'`. -/
theorem conn_eq_sum (D : Derivation ℚ K K) :
    conn S d R D = ∑ j, D (S.y j) • conn S d R (S.δ j) := by
  have hD : S.dlog D = ∑ j, D (S.y j) • S.dlog (S.δ j) := by
    conv_lhs => rw [S.span D]
    simp only [map_sum, map_smul]
  ext (α | ⟨μ, α⟩) (β | ⟨μ', β⟩)
  · simp only [conn, fromBlocks_apply₁₁, Matrix.sum_apply, Matrix.smul_apply, connV,
      Matrix.neg_apply, smul_eq_mul, hD, Finset.sum_apply, Pi.smul_apply]
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib, mul_neg, mul_assoc]
    exact Finset.sum_comm
  · simp [conn, Matrix.sum_apply]
  · simp [conn, Matrix.sum_apply]
  · simp only [conn, fromBlocks_apply₂₂, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul]
    split_ifs with hμ
    · simp only [connD, Matrix.neg_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        S.δ_y, Finset.mul_sum, mul_neg, Finset.sum_neg_distrib, neg_inj]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [ite_div, one_div, zero_div, ite_mul, zero_mul, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      ring
    · simp

/-- The dual connection along a derivation is the combination of the
dual connections along the coordinates `y'`. -/
theorem rowCov_eq_sum (D : Derivation ℚ K K) (r : Ix h d R → K) :
    rowCov S d R D r = ∑ j, D (S.y j) • rowCovAt S d R j r := by
  have hr : D ∘ r = ∑ j, D (S.y j) • (S.δ j ∘ r) := by
    funext x
    conv_lhs => rw [Function.comp_apply, S.span D]
    simp [Finset.sum_apply]
  simp only [rowCovAt, rowCov, LinearMap.coe_mk, AddHom.coe_mk]
  rw [hr, conn_eq_sum S d R D, transpose_sum, Matrix.sum_mulVec]
  simp only [transpose_smul, smul_mulVec, smul_sub, Finset.sum_sub_distrib]

/-- The flag `eq:flag` is a flag: decreasing, the whole space through
step `-R` and zero above step zero. -/
theorem flag_good : (flag S d R).Good where
  anti := by
    intro k k' hk
    simp only [flag]
    split_ifs with h₁ h₂ h₃ h₄ h₅ h₆
    all_goals first
      | exact le_top
      | exact bot_le
      | (exfalso; omega)
      | exact iInf_mono fun μ => iInf_mono fun w => iInf_mono' fun hw => ⟨by omega, le_rfl⟩
  top := ⟨-(R : ℤ), by simp [flag]⟩
  bot := ⟨1, by simp [flag]; omega⟩

/-- **Griffiths transversality** (addendum, Proposition `prop:L142`
(iii)). If a vector satisfies all rows through order `i - 1`, each of
its covariant derivatives satisfies them through order `i - 2`, by
differentiating the equations. -/
theorem flag_griff (D : Derivation ℚ K K) : (flag S d R).Griff (covK (conn S d R) D) := by
  intro k v hv
  by_cases hlow : k - 1 ≤ -(R : ℤ)
  · simp [flag, hlow]
  by_cases hpos : 0 < k
  · have hv0 : v = 0 := by
      by_cases hk : k ≤ -(R : ℤ)
      · omega
      · simpa [flag, hk, hpos] using hv
    subst hv0
    simp
  have hk : ¬ k ≤ -(R : ℤ) := by omega
  have hk' : ¬ 0 < k - 1 := by omega
  simp only [flag, hk, hpos, ite_false, Submodule.mem_iInf, LinearMap.mem_ker] at hv
  simp only [flag, hlow, hk', ite_false, Submodule.mem_iInf, LinearMap.mem_ker]
  intro μ w hw
  have h0 := hv μ w (by omega)
  simp only [pairing, LinearMap.coe_mk, AddHom.coe_mk] at h0 ⊢
  have hd := deriv_pairing S d R D (word (rowCovAt S d R) w (row d R μ)) v
  rw [h0, map_zero, rowCov_eq_sum, sum_dotProduct] at hd
  have hz : ∑ j, (D (S.y j) • rowCovAt S d R j (word (rowCovAt S d R) w (row d R μ))) ⬝ᵥ v
      = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [smul_dotProduct]
    have := hv μ (j :: w) (by simp; omega)
    simp only [pairing, LinearMap.coe_mk, AddHom.coe_mk, word_cons, LinearMap.comp_apply] at this
    rw [this, smul_zero]
  rw [hz, zero_add] at hd
  exact hd.symm

end
end SectionConjecture.LogBound.PeriodFlags
