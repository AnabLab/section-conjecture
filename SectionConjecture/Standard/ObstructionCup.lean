import SectionConjecture.Standard.BrauerObstruction

/-!
# The Brauer obstruction as a cup product for the Weil pairing

Let `D` be a divisor on `X_{K̄}` such that the class of `n D` is Galois invariant, and `E` a divisor
of degree zero such that the class of `n E` is Galois invariant. The classes `a_σ = [σ D - D]` and
`b_σ = [σ E - E]` are one-cocycles with values in `Pic⁰(X_{K̄})[n]`, and their cup product for the
Weil pairing, with values in `Br(k)`, is `deg D` times the obstruction of the class of `n E`:

`e_n(a_σ, σ b_τ) = c(σ, τ) ^ deg D` up to the coboundary of a cochain `Gal(K̄/k) → K̄ˣ`

(`IsObstruction.isUnitCoboundary_cup`). For `deg D = 1` this describes the obstruction map
`Pic⁰(X_{K̄})^G → Br(k)` as the pairing with the class of the torsor `Pic¹` (S. Lichtenbaum, *Duality
theorems for curves over p-adic fields*, Invent. Math. 7 (1969), 120–136), and for `deg D = 0` it
says that Kummer classes are isotropic.

The proof is a computation with functions. Write `div r_σ = n (σ D - D)` and
`div g_σ = n (σ E - E)`, with `D` and `E` in general position. Then
`e_n(a_σ, σ b_τ) = r_σ(σ τ E - σ E) / (σ g_τ)(σ D - D)`, and the cocycle relations for `r` and `g`
express it through `ρ(σ) = r_σ(σ E)` and `γ(σ) = g_σ(D)`.
-/

noncomputable section

namespace SectionConjecture.Standard

open TauCeti.AlgebraicGeometry AbelKummer ConstantExtension
open TauCeti.Divisor (principal degree eval IsUnitAtSupport)
open scoped TensorProduct

variable {k F Kb L : Type} [Field k] [Field F] [Algebra k F] [Field Kb] [Algebra k Kb]
  [Field L] [Algebra Kb L] [Algebra (Kb ⊗[k] F) L] [IsScalarTower Kb (Kb ⊗[k] F) L]
  [IsFractionRing (Kb ⊗[k] F) L] [IsAlgClosure k Kb]

variable {hL : TauCeti.IsFunctionField Kb L}

include k in
/-- The value of a constant multiple of a function on a divisor. -/
theorem eval_constL_mul (hL : TauCeti.IsFunctionField Kb L) {D : TauCeti.Divisor Kb L} {f : Lˣ}
    (hf : IsUnitAtSupport D f) (u : Kbˣ) :
    eval D (constL u * f) = u ^ degree D * eval D f := by
  have : IsAlgClosed Kb := IsAlgClosure.isAlgClosed k
  have hc : IsUnitAtSupport D (constL (L := L) u) :=
    TauCeti.Divisor.isUnitAtSupport_iff.2 fun P _ ↦ P.ord_algebraMap (u : Kb)
  rw [TauCeti.Divisor.eval_mul hc hf]
  exact congrArg (· * _) (eval_algebraMap (WeilPairing.degree_place hL) D u)

/-- If the divisor of `f` is `m (A - B)`, then `f` is a unit along every divisor disjoint from `A`
and `B`. -/
theorem isUnitAtSupport_of_disjoint_sub {A B E : TauCeti.Divisor Kb L} {m : ℤ} {f : Lˣ}
    (hf : principal hL f = m • (A - B)) (hA : Disjoint E.support A.support)
    (hB : Disjoint E.support B.support) : IsUnitAtSupport E f := by
  classical
  rw [TauCeti.Divisor.isUnitAtSupport_iff_disjoint hL, hf]
  exact (Finset.disjoint_union_right.mpr ⟨hA, hB⟩).mono_right
    (Finsupp.support_smul.trans Finsupp.support_sub)

variable {D E : TauCeti.Divisor Kb L} {n : ℕ} {r g : Gal(Kb/k) → Lˣ}
  {d c : Gal(Kb/k) × Gal(Kb/k) → Kbˣ}

/-- **The cup product of `[σ D - D]` and `[σ E - E]` for the Weil pairing is `deg D` times the
obstruction of `n E`**, for divisors `D` and `E` with invariant classes `n D` and `n E`, with
`deg E = 0` and disjoint Galois orbits. -/
theorem IsObstruction.isUnitCoboundary_cup [CharZero k] (hF : IsCurveFunctionField k F)
    (hr : IsObstruction F hL ((n : ℤ) • D) r d) (hg : IsObstruction F hL ((n : ℤ) • E) g c)
    (hE : degree E = 0)
    (hdisj : ∀ σ τ : Gal(Kb/k), Disjoint (divAct F σ D).support (divAct F τ E).support) :
    IsUnitCoboundary fun p ↦ c p ^ degree D /
      (eval (divAct F p.1 (divAct F p.2 E - E)) (r p.1) /
        eval (divAct F p.1 D - D) (funAct F p.1 (g p.2))) := by
  have : IsAlgClosed Kb := IsAlgClosure.isAlgClosed k
  have hone (A : TauCeti.Divisor Kb L) : divAct F (1 : Gal(Kb/k)) A = A :=
    (divAct F (1 : Gal(Kb/k))).injective (by rw [← divAct_mul, mul_one])
  have hD1 (τ : Gal(Kb/k)) : Disjoint D.support (divAct F τ E).support := by
    simpa only [hone] using hdisj 1 τ
  have hrdiv (σ) : principal hL (r σ) = (n : ℤ) • (divAct F σ D - D) := by
    rw [hr.principal_eq, map_zsmul, smul_sub]
  have hgdiv (σ τ) : principal hL (funAct F σ (g τ)) =
      (n : ℤ) • (divAct F (σ * τ) E - divAct F σ E) := by
    rw [← divAct_principal, hg.principal_eq, map_zsmul, ← smul_sub, map_zsmul, map_sub, divAct_mul]
  have hgdiv1 (σ) : principal hL (g σ) = (n : ℤ) • (divAct F σ E - E) := by
    rw [hg.principal_eq, map_zsmul, smul_sub]
  -- all functions are units where they are evaluated
  have hrE (σ τ) : IsUnitAtSupport (divAct F τ E) (r σ) :=
    isUnitAtSupport_of_disjoint_sub (hrdiv σ) (hdisj σ τ).symm (hD1 τ).symm
  have hrE' (σ τ) : IsUnitAtSupport (divAct F (σ * τ) E) (funAct F σ (r τ)) := by
    refine isUnitAtSupport_of_disjoint_sub (hL := hL) (m := n) (A := divAct F (σ * τ) D)
      (B := divAct F σ D) ?_ (hdisj _ _).symm (hdisj _ _).symm
    rw [← divAct_principal, hrdiv, map_zsmul, map_sub, divAct_mul]
  have hgD (σ) : IsUnitAtSupport D (g σ) :=
    isUnitAtSupport_of_disjoint_sub (hgdiv1 σ) (hD1 σ) (by simpa only [hone] using hD1 1)
  have hgD' (σ τ) : IsUnitAtSupport D (funAct F σ (g τ)) :=
    isUnitAtSupport_of_disjoint_sub (hgdiv σ τ) (hD1 _) (hD1 _)
  let ρ (σ : Gal(Kb/k)) : Kbˣ := eval (divAct F σ E) (r σ)
  let γ (σ : Gal(Kb/k)) : Kbˣ := eval D (g σ)
  have hρ (σ τ) : eval (divAct F (σ * τ) E) (r σ) * unitsAct σ (ρ τ) = ρ (σ * τ) := by
    have h1 := congrArg (eval (divAct F (σ * τ) E)) (hr.mul_eq σ τ)
    rw [TauCeti.Divisor.eval_mul (hrE _ _) (hrE' _ _), eval_constL_mul (k := k) hL (hrE _ _),
      degree_divAct, hE, zpow_zero, one_mul, divAct_mul, eval_divAct_funAct F hL,
      ← divAct_mul] at h1
    exact h1
  have hγ (σ τ) : γ σ * eval D (funAct F σ (g τ)) = c (σ, τ) ^ degree D * γ (σ * τ) := by
    have h1 := congrArg (eval D) (hg.mul_eq σ τ)
    rwa [TauCeti.Divisor.eval_mul (hgD _) (hgD' _ _),
      eval_constL_mul (k := k) hL (hgD _)] at h1
  refine ⟨fun σ ↦ ρ σ * γ σ, ?_, fun σ τ ↦ ?_⟩
  · refine IsLocallyConstant.mul ?_ (hg.isLocallyConstant.comp (eval D))
    exact ((isLocallyConstant_divAct F hF hL E).prodMk hr.isLocallyConstant).comp
      fun p : TauCeti.Divisor Kb L × Lˣ ↦ eval p.1 p.2
  · have h1 : eval (divAct F σ (divAct F τ E - E)) (r σ) =
        eval (divAct F (σ * τ) E) (r σ) / ρ σ := by
      rw [map_sub, TauCeti.Divisor.eval_sub, divAct_mul]
    have h2 : eval (divAct F σ D - D) (funAct F σ (g τ)) =
        unitsAct σ (γ τ) / eval D (funAct F σ (g τ)) := by
      rw [TauCeti.Divisor.eval_sub, eval_divAct_funAct F hL]
    dsimp only
    rw [h1, h2, ← hρ, map_mul]
    have h3 := hγ σ τ
    generalize eval (divAct F (σ * τ) E) (r σ) = x at *
    generalize eval D (funAct F σ (g τ)) = y at *
    generalize γ (σ * τ) = z at *
    generalize c (σ, τ) ^ degree D = w at *
    rw [div_div_div_eq, div_mul_eq_mul_div, div_eq_iff_eq_mul, ← mul_div_assoc, eq_div_iff_mul_eq']
    calc w * (x * unitsAct σ (ρ τ) * z) * (ρ σ * unitsAct σ (γ τ))
        = (w * z) * (ρ σ * unitsAct σ (γ τ) * x * unitsAct σ (ρ τ)) := by ac_rfl
      _ = _ := by rw [← h3]; ac_rfl

end SectionConjecture.Standard
