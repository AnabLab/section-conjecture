import SectionConjecture.Standard.ObstructionCup

/-!
# The Weil pairing with the divisor class of a Brauer class

Let `X` be a smooth projective curve over `k` with function field `F`, and `L` the function field of
`X_{K̄}`. Let `f : Gal(K̄/k)² → Lˣ` be a cochain and `D_σ` divisors on `X_{K̄}` with

`σ D_τ - D_{στ} + D_σ = div f(σ, τ)`.

Suppose that `n D_σ` is principal, let `E` be a divisor of degree zero on `X_{K̄}` and `φ` a
function such that `E' = n E + div φ` is Galois invariant. Then the cup product, for the Weil
pairing `e_n`, of the cocycle `[D_σ]` with the Kummer cocycle `[σ E - E]` of `E'` is the value
of `f` at `E'`:

`e_n([D_σ], σ [τ E - E]) = f(σ, τ)(E')` up to the coboundary of a cochain `Gal(K̄/k) → K̄ˣ`

(`isUnitCoboundary_eval_div_cup`). This is the compatibility between the pairing
`Br(X) × Pic⁰(X) → Br(k)` given by evaluation and Tate's pairing `H¹(k, J) × J(k) → Br(k)`; see
S. Lichtenbaum, *Duality theorems for curves over p-adic fields*, Invent. Math. 7 (1969).

Proof. Write `n D_σ = div r_σ` and put `ρ(σ) = r_σ(σ E)`, `ψ(σ) = (σ φ)(D_σ)`. As
`r_σ · σ r_τ = f(σ, τ)ⁿ r_{στ}` up to constants, and by Weil reciprocity for `f(σ, τ)` and `στ φ`,
the quotient of the two sides is the coboundary of `ρ ψ`.
-/

noncomputable section

namespace SectionConjecture.Standard

open TauCeti.AlgebraicGeometry AbelKummer ConstantExtension
open TauCeti.Divisor (principal degree eval IsUnitAtSupport)
open scoped TensorProduct

variable {k F Kb L : Type} [Field k] [Field F] [Algebra k F] [Field Kb] [Algebra k Kb]
  [Field L] [Algebra Kb L] [Algebra (Kb ⊗[k] F) L] [IsScalarTower Kb (Kb ⊗[k] F) L]
  [IsFractionRing (Kb ⊗[k] F) L]

section Coboundary

variable (F) in
/-- The coboundary `σ u_τ / u_{στ} · u_σ` of a cochain `u : Gal(K̄/k) → Lˣ`. -/
def funCob (u : Gal(Kb/k) → Lˣ) (p : Gal(Kb/k) × Gal(Kb/k)) : Lˣ :=
  funAct F p.1 (u p.2) / u (p.1 * p.2) * u p.1

omit [Algebra Kb L] [IsScalarTower Kb (Kb ⊗[k] F) L] in
/-- The coboundary of a product of cochains is the product of their coboundaries. -/
theorem funCob_mul (u v : Gal(Kb/k) → Lˣ) (p : Gal(Kb/k) × Gal(Kb/k)) :
    funCob F (u * v) p = funCob F u p * funCob F v p := by
  simp only [funCob, Pi.mul_apply, map_mul, div_eq_mul_inv, mul_inv]
  ac_rfl

omit [Algebra Kb L] [IsScalarTower Kb (Kb ⊗[k] F) L] in
/-- The coboundary of the inverse cochain is the inverse coboundary. -/
theorem funCob_inv (u : Gal(Kb/k) → Lˣ) (p : Gal(Kb/k) × Gal(Kb/k)) :
    funCob F u⁻¹ p = (funCob F u p)⁻¹ := by
  simp only [funCob, Pi.inv_apply, map_inv, div_eq_mul_inv, mul_inv]

omit [Algebra Kb L] [IsScalarTower Kb (Kb ⊗[k] F) L] in
/-- A coboundary is a locally constant function. -/
theorem isLocallyConstant_funCob [IsAlgClosure k Kb] {u : Gal(Kb/k) → Lˣ}
    (hu : IsLocallyConstant u) : IsLocallyConstant (funCob F u) :=
  ((isLocallyConstant_apply_snd (fun f ↦ isLocallyConstant_funAct F f) hu).div
    (hu.comp_continuous continuous_mul)).mul (hu.comp_continuous continuous_fst)

variable {hL : TauCeti.IsFunctionField Kb L}

/-- The divisor of a coboundary. -/
theorem principal_funCob (u : Gal(Kb/k) → Lˣ) (σ τ : Gal(Kb/k)) :
    principal hL (funCob F u (σ, τ)) = divAct F σ (principal hL (u τ)) -
      principal hL (u (σ * τ)) + principal hL (u σ) := by
  rw [funCob, div_eq_mul_inv, TauCeti.Divisor.principal_mul, TauCeti.Divisor.principal_mul,
    TauCeti.Divisor.principal_inv, divAct_principal, ← sub_eq_add_neg]

end Coboundary

variable [IsAlgClosure k Kb] {hL : TauCeti.IsFunctionField Kb L}

omit [IsAlgClosure k Kb] in
/-- Supports are carried along by Galois. -/
theorem disjoint_divAct {A B : TauCeti.Divisor Kb L} (σ : Gal(Kb/k))
    (h : Disjoint A.support (divAct F σ⁻¹ B).support) :
    Disjoint (divAct F σ A).support B.support := by
  have h2 := WeilPairing.disjoint_transport (σ := σ.toRingEquiv)
    (τ := extendConstants (E := F) (L := L) σ) (hστ := extendConstants_algebraMap_const σ) h
  have h3 : divAct F σ (divAct F σ⁻¹ B) = B := by
    rw [← divAct_mul, mul_inv_cancel]
    exact (divAct F (1 : Gal(Kb/k))).injective (by rw [← divAct_mul, mul_one])
  rw [← h3]
  exact h2

private theorem cup_aux_add {G : Type*} [AddCommGroup G] (y a w b v z c d : G) :
    y + a - w + (b - v + z) - (y - c - (d - z)) + (w + v) = a + b + (c + d) := by abel

private theorem cup_aux {G : Type*} [CommGroup G] (y a w b v z c d : G) :
    y * a / w * (b / v * z) / (y / c / (d / z)) * (w * v) = a * b * (c * d) :=
  cup_aux_add (G := Additive G) y a w b v z c d

/-- The cup product with the divisor class of `f` agrees with evaluation of `f`, up to a
coboundary. This is the compatibility of evaluation and the Weil pairing in Lichtenbaum's
*Duality theorems for curves over p-adic fields*. -/
theorem isUnitCoboundary_eval_div_cup [CharZero k] (hF : IsCurveFunctionField k F) {n : ℕ}
    {f : Gal(Kb/k) × Gal(Kb/k) → Lˣ} {D : Gal(Kb/k) → TauCeti.Divisor Kb L}
    (hDloc : IsLocallyConstant D)
    (hDf : ∀ σ τ, divAct F σ (D τ) - D (σ * τ) + D σ = principal hL (f (σ, τ)))
    {r : Gal(Kb/k) → Lˣ} (hrloc : IsLocallyConstant r)
    (hr : ∀ σ, principal hL (r σ) = (n : ℤ) • D σ)
    {E : TauCeti.Divisor Kb L} (hE : degree E = 0) {φ : Lˣ}
    (hinv : ∀ σ : Gal(Kb/k), divAct F σ ((n : ℤ) • E + principal hL φ) =
      (n : ℤ) • E + principal hL φ)
    (hdE : ∀ σ τ : Gal(Kb/k), Disjoint (D σ).support (divAct F τ E).support)
    (hdφ : ∀ σ τ : Gal(Kb/k),
      Disjoint (D σ).support (principal hL (funAct F τ φ)).support) :
    IsUnitCoboundary fun p ↦ eval ((n : ℤ) • E + principal hL φ) (f p) /
      (eval (divAct F p.1 (divAct F p.2 E - E)) (r p.1) /
        eval (D p.1) (funAct F p.1 (φ / funAct F p.2 φ))) := by
  classical
  have : IsAlgClosed Kb := IsAlgClosure.isAlgClosed k
  -- the divisor of `f` is disjoint from the conjugates of `E` and of `div φ`
  have hfsupp {B : TauCeti.Divisor Kb L}
      (hB : ∀ σ τ : Gal(Kb/k), Disjoint (D σ).support (divAct F τ B).support) (σ τ : Gal(Kb/k)) :
      Disjoint B.support (principal hL (f (σ, τ))).support := by
    have h1 (ρ : Gal(Kb/k)) : Disjoint (D ρ).support B.support := by
      have h := hB ρ 1
      rwa [show divAct F (1 : Gal(Kb/k)) B = B from
        (divAct F (1 : Gal(Kb/k))).injective (by rw [← divAct_mul, mul_one])] at h
    rw [← hDf]
    refine Disjoint.symm (Disjoint.mono_left Finsupp.support_add ?_)
    rw [Finset.disjoint_union_left]
    refine ⟨Disjoint.mono_left Finsupp.support_sub ?_, h1 σ⟩
    rw [Finset.disjoint_union_left]
    exact ⟨disjoint_divAct σ (hB τ σ⁻¹), h1 _⟩
  have hact (ρ : Gal(Kb/k)) {B : TauCeti.Divisor Kb L}
      (hB : ∀ σ τ : Gal(Kb/k), Disjoint (D σ).support (divAct F τ B).support) (σ τ : Gal(Kb/k)) :
      Disjoint (D σ).support (divAct F τ (divAct F ρ B)).support := by
    rw [← divAct_mul]
    exact hB _ _
  have hdφ' (σ τ : Gal(Kb/k)) :
      Disjoint (D σ).support (divAct F τ (principal hL φ)).support := by
    rw [divAct_principal F hL]
    exact hdφ σ τ
  -- all functions are units where they are evaluated
  have hrE (σ τ : Gal(Kb/k)) : IsUnitAtSupport (divAct F τ E) (r σ) := by
    rw [TauCeti.Divisor.isUnitAtSupport_iff_disjoint hL, hr]
    exact ((hdE σ τ).mono_left Finsupp.support_smul).symm
  have hrE' (σ τ : Gal(Kb/k)) : IsUnitAtSupport (divAct F (σ * τ) E) (funAct F σ (r τ)) := by
    rw [TauCeti.Divisor.isUnitAtSupport_iff_disjoint hL, ← divAct_principal, hr]
    refine Disjoint.symm (disjoint_divAct σ ?_)
    exact (hact _ hdE _ _).mono_left Finsupp.support_smul
  have hfE (σ τ ρ : Gal(Kb/k)) : IsUnitAtSupport (divAct F ρ E) (f (σ, τ)) := by
    rw [TauCeti.Divisor.isUnitAtSupport_iff_disjoint hL]
    exact hfsupp (hact ρ hdE) σ τ
  have hφD (σ τ : Gal(Kb/k)) : IsUnitAtSupport (D σ) (funAct F τ φ) := by
    rw [TauCeti.Divisor.isUnitAtSupport_iff_disjoint hL]
    exact hdφ σ τ
  let ρ (σ : Gal(Kb/k)) : Kbˣ := eval (divAct F σ E) (r σ)
  let ψ (σ : Gal(Kb/k)) : Kbˣ := eval (D σ) (funAct F σ φ)
  have hρ (σ τ : Gal(Kb/k)) : eval (divAct F (σ * τ) E) (r σ) * unitsAct σ (ρ τ) =
      eval (divAct F (σ * τ) E) (f (σ, τ)) ^ (n : ℤ) * ρ (σ * τ) := by
    obtain ⟨d, hd⟩ := exists_constL_mul_eq (hL := hL) (f := r σ * funAct F σ (r τ))
      (h := f (σ, τ) ^ (n : ℤ) * r (σ * τ)) (by
        rw [TauCeti.Divisor.principal_mul, TauCeti.Divisor.principal_mul,
          TauCeti.Divisor.principal_zpow, ← divAct_principal F hL, hr, hr, hr, ← hDf, map_zsmul,
          ← smul_add, ← smul_add]
        congr 1
        abel)
    have hu := (hfE σ τ (σ * τ)).zpow (n : ℤ)
    have h1 := congrArg (eval (divAct F (σ * τ) E)) hd
    rw [TauCeti.Divisor.eval_mul (hrE _ _) (hrE' _ _),
      eval_constL_mul (k := k) hL (hu.mul (hrE _ _)), degree_divAct, hE, zpow_zero, one_mul,
      TauCeti.Divisor.eval_mul hu (hrE _ _), TauCeti.Divisor.eval_zpow, divAct_mul,
      eval_divAct_funAct F hL, ← divAct_mul] at h1
    exact h1
  have hψ (σ τ : Gal(Kb/k)) : eval (principal hL (funAct F (σ * τ) φ)) (f (σ, τ)) =
      unitsAct σ (ψ τ) / ψ (σ * τ) * eval (D σ) (funAct F (σ * τ) φ) := by
    have h1 : Disjoint (principal hL (funAct F (σ * τ) φ)).support
        (principal hL (f (σ, τ))).support := by
      rw [← divAct_principal]
      exact hfsupp (hact _ hdφ') σ τ
    rw [WeilReciprocity.eval_principal_comm hL h1, ← hDf, TauCeti.Divisor.eval_add,
      TauCeti.Divisor.eval_sub, funAct_mul, eval_divAct_funAct F hL]
    simp only [ψ, funAct_mul]
  refine ⟨fun σ ↦ ρ σ * ψ σ, ?_, fun σ τ ↦ ?_⟩
  · refine IsLocallyConstant.mul ?_ ?_
    · exact ((isLocallyConstant_divAct F hF hL E).prodMk hrloc).comp
        fun p : TauCeti.Divisor Kb L × Lˣ ↦ eval p.1 p.2
    · exact (hDloc.prodMk (isLocallyConstant_funAct F φ)).comp
        fun p : TauCeti.Divisor Kb L × Lˣ ↦ eval p.1 p.2
  · have h1 : eval (divAct F σ (divAct F τ E - E)) (r σ) =
        eval (divAct F (σ * τ) E) (r σ) / ρ σ := by
      rw [map_sub, TauCeti.Divisor.eval_sub, divAct_mul]
    have h2 : eval (D σ) (funAct F σ (φ / funAct F τ φ)) =
        ψ σ / eval (D σ) (funAct F (σ * τ) φ) := by
      rw [map_div, ← funAct_mul, TauCeti.Divisor.eval_div (hφD _ _) (hφD _ _)]
    have h3 : eval ((n : ℤ) • E + principal hL φ) (f (σ, τ)) =
        eval (divAct F (σ * τ) E) (f (σ, τ)) ^ (n : ℤ) *
          eval (principal hL (funAct F (σ * τ) φ)) (f (σ, τ)) := by
      rw [← hinv (σ * τ), map_add, map_zsmul, TauCeti.Divisor.eval_add,
        TauCeti.Divisor.eval_zsmul, divAct_principal F hL]
    dsimp only
    rw [h1, h2, h3, hψ, map_mul]
    have h4 := hρ σ τ
    generalize eval (divAct F (σ * τ) E) (f (σ, τ)) ^ (n : ℤ) = x at *
    generalize eval (divAct F (σ * τ) E) (r σ) = y at *
    generalize eval (D σ) (funAct F (σ * τ) φ) = z at *
    generalize ρ (σ * τ) = w at *
    generalize ψ (σ * τ) = v at *
    have h5 : x = y * unitsAct σ (ρ τ) / w := by rw [h4, mul_div_cancel_right]
    rw [h5]
    generalize unitsAct σ (ρ τ) = a
    generalize unitsAct σ (ψ τ) = b
    generalize ρ σ = c
    generalize ψ σ = d
    exact cup_aux ..

end SectionConjecture.Standard
