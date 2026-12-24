import SectionConjecture.Curves.GenusComparison
import SectionConjecture.Curves.Hurwitz
import SectionConjecture.Ported.WeilCurves.Hurwitz.Tame
import TauCeti.FieldTheory.FunctionField.Divisor.Principal

/-!
# The genus of an unramified Kummer cover (§3, step D3.4)

Step D3.4 of the plan for Lemma 4.1 (#869, #897; draft §3, `metrodisks.tex` l.205–215). Let `F`
be a function field over an algebraically closed field `k` of characteristic `0`, let `f ∈ F^×`
have `div f ∈ n Div(F)`, and let `F_D = F(u)` with `u^n = f` and `[F_D : F] = n`. Then `F_D/F` is
unramified at every place, and Riemann–Hurwitz gives `2 g(F_D) − 2 = n (2 g(F) − 2)`, that is
`g(F_D) + n = n g(F) + 1` (`KummerGenus.genus_add_eq`). For `k = ℂ_p` and `n = p^N` this is the
form `genus_add_pow_eq_kummer` used by the D3 assembly (#960).

## Proof

Let `Q` be a place of `F_D` over the place `P` of `F`, and `π` a uniformizer at `P`. Since
`ord_P f = n d`, the element `α = u π^{−d}` satisfies `α^n = c` with `c = f π^{−nd}` a unit at `P`.
So `α` is integral over `O_P`, generates `F_D`, and has minimal polynomial `X^n − c`. Dedekind's
bound `d(Q|P) ≤ ord_Q (n α^{n−1}) = 0` (`WeilCurves.FunctionField.diffExp_le_ord_derivative`) and
`d(Q|P) = e(Q|P) − 1` in characteristic `0` give `e(Q|P) = 1` (`ramIndex_eq_one`). Then
`WeilCurves.FunctionField.riemannHurwitz_charZero` applies with no ramified places.

The genus and the places of TauCeti are compared with those of `WeilCurves` through
`SectionConjecture.genus_eq_tauCeti`, `SectionConjecture.genus_eq`, `Place.ofWC` and
`Place.tauCetiEquiv`.
-/

noncomputable section

open Module Polynomial
open scoped IntermediateField

namespace SectionConjecture.KummerGenus

/-! ### Kummer extensions are unramified -/

section WeilCurves

open WeilCurves.FunctionField

/-- The places of `WeilCurves`. -/
local notation "WPlace" => WeilCurves.FunctionField.Place

/-- The genus of `WeilCurves`. -/
local notation "wgenus" => WeilCurves.FunctionField.genus

variable {k F FD : Type} [Field k] [CharZero k] [Field F] [Field FD] [Algebra k F]
  [Algebra F FD] [Algebra k FD] [IsScalarTower k F FD] [PerfectField k]
  [WeilCurves.FunctionField.IsFunctionField k F] [WeilCurves.FunctionField.IsFunctionField k FD]
  [FiniteDimensional F FD] [Algebra.IsSeparable F FD]

/-- **A Kummer extension `F(f^{1/n})/F` with `div f ∈ n Div(F)` is unramified** in characteristic
`0`: every place of `F_D` has ramification index `1` over `F`. -/
theorem ramIndex_eq_one {n : ℕ} (hn : 0 < n) {u : FD} (hgen : Algebra.adjoin F {u} = ⊤)
    (hrank : finrank F FD = n) {f : F} (hf : f ≠ 0) (hu : u ^ n = algebraMap F FD f)
    (hdiv : ∀ P : WPlace k F, (n : ℤ) ∣ P.ord f) (Q : WPlace k FD) : ramIndex F Q = 1 := by
  set P := Q.restrict (K := F) with hPdef
  obtain ⟨d, hd⟩ := hdiv P
  set π := unifier P
  have hπ : P.ord π = 1 := ord_unifier P
  have hπ0 : π ≠ 0 := by
    intro h
    rw [h, P.ord_zero] at hπ
    exact zero_ne_one hπ
  set c : F := f * π ^ (-((n : ℤ) * d))
  have hc0 : c ≠ 0 := mul_ne_zero hf (zpow_ne_zero _ hπ0)
  have hcord : P.ord c = 0 := by
    rw [P.ord_mul hf (zpow_ne_zero _ hπ0), P.ord_zpow, hπ, hd]
    ring
  have hcmem : c ∈ P.1 := P.mem_of_ord_nonneg hcord.ge
  set α : FD := u * algebraMap F FD (π ^ (-d))
  have hα : α ^ n = algebraMap F FD c := by
    rw [mul_pow, hu, ← map_pow, ← map_mul, ← zpow_natCast, ← zpow_mul]
    congr 3
    ring
  have hcL : algebraMap F FD c ≠ 0 := (_root_.map_ne_zero _).mpr hc0
  have hα0 : α ≠ 0 := by
    intro h
    rw [h, zero_pow hn.ne'] at hα
    exact hcL hα.symm
  -- `α` generates `F_D`
  have hgenα : Algebra.adjoin F {α} = ⊤ := by
    refine eq_top_iff.mpr (hgen ▸ Algebra.adjoin_le (Set.singleton_subset_iff.mpr ?_))
    have : u = α * algebraMap F FD (π ^ d) := by
      rw [mul_assoc, ← map_mul, ← zpow_add₀ hπ0, neg_add_cancel, zpow_zero, map_one, mul_one]
    rw [this]
    exact Subalgebra.mul_mem _ (Algebra.self_mem_adjoin_singleton F α)
      (Subalgebra.algebraMap_mem _ _)
  -- `α` is integral over `O_P`
  have hαint : α ∈ intClo FD P := by
    refine ⟨X ^ n - C ⟨c, hcmem⟩, monic_X_pow_sub_C _ hn.ne', ?_⟩
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, algebraMap_place_apply, hα, sub_self]
  -- its minimal polynomial is `X^n - c`
  have hmin : minpoly F α = X ^ n - C c := by
    have hint : IsIntegral F α := Algebra.IsIntegral.isIntegral α
    have hdeg : (minpoly F α).natDegree = n := by
      rw [← PowerBasis.ofAdjoinEqTop_dim hint hgenα, ← PowerBasis.finrank, hrank]
    refine (Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint)
      (monic_X_pow_sub_C c hn.ne') (minpoly.dvd F α ?_) ?_).symm
    · rw [map_sub, map_pow, aeval_X, aeval_C, hα, sub_self]
    · rw [natDegree_X_pow_sub_C, hdeg]
  have hordα : Q.ord α = 0 := by
    have h := congrArg Q.ord hα
    rw [Q.ord_pow, ord_algebraMap_eq_ramIndex_mul, hcord, mul_zero] at h
    rcases mul_eq_zero.mp h with h | h
    · exact absurd (by exact_mod_cast h) hn.ne'
    · exact h
  have hder : aeval α (derivative (minpoly F α)) = (n : FD) * α ^ (n - 1) := by
    rw [hmin, derivative_sub, derivative_X_pow, derivative_C, sub_zero, map_mul, aeval_C,
      map_pow, aeval_X, map_natCast]
  have : CharZero FD := charZero_of_injective_algebraMap (algebraMap k FD).injective
  have hle := diffExp_le_ord_derivative hαint hgenα hPdef.symm
  rw [hder, Q.ord_mul (Nat.cast_ne_zero.mpr hn.ne') (pow_ne_zero _ hα0), Q.ord_natCast,
    Q.ord_pow, hordα, mul_zero, add_zero, diffExp_eq_of_charZero] at hle
  have := ramIndex_pos (K := F) Q
  omega

/-- **Riemann–Hurwitz for an unramified Kummer cover**, in the genus of `WeilCurves`:
`2 g(F_D) − 2 = n (2 g(F) − 2)`. -/
theorem two_mul_genus_sub_two_eq {n : ℕ} (hn : 0 < n) {u : FD}
    (hgen : Algebra.adjoin F {u} = ⊤) (hrank : finrank F FD = n) {f : F} (hf : f ≠ 0)
    (hu : u ^ n = algebraMap F FD f) (hdiv : ∀ P : WPlace k F, (n : ℤ) ∣ P.ord f) :
    2 * wgenus k FD - 2 = n * (2 * wgenus k F - 2) := by
  have h := riemannHurwitz_charZero (K := F) (L := FD) ∅
    (fun Q _ ↦ ramIndex_eq_one hn hgen hrank hf hu hdiv Q)
  rwa [Finset.sum_empty, add_zero, hrank] at h

end WeilCurves

/-! ### The genus of TauCeti -/

section TauCeti

variable {k F : Type} [Field k] [Field F] [Algebra k F]

/-- Over an algebraically closed field, a function field in the sense of TauCeti is a curve
function field. -/
theorem isCurveFunctionField [IsAlgClosed k] (hF : TauCeti.IsFunctionField k F) :
    IsCurveFunctionField k F where
  fg := by
    have := hF.essFiniteType
    exact IntermediateField.fg_top k F
  trdeg_eq_one := hF.trdeg_eq_one
  algClosed x hx := by
    have := IntermediateField.isAlgebraic_adjoin_simple hx.isIntegral
    have h := IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic k⟮x⟯
    have hx' : x ∈ (⊥ : IntermediateField k F) := h ▸ IntermediateField.mem_adjoin_simple_self k x
    exact IntermediateField.mem_bot.mp hx'

/-- If `div f ∈ n Div(F)` in TauCeti's divisors, then `n` divides the order of `f` at every place
of `WeilCurves`. -/
theorem dvd_ord_of_principal_eq [PerfectField k] [WeilCurves.FunctionField.IsFunctionField k F]
    (hF : TauCeti.IsFunctionField k F) {n : ℕ} {f : Fˣ}
    (hdiv : ∃ D : TauCeti.Divisor k F, TauCeti.Divisor.principal hF f = (n : ℤ) • D)
    (P : WeilCurves.FunctionField.Place k F) : (n : ℤ) ∣ P.ord f := by
  obtain ⟨D, hD⟩ := hdiv
  set P' := Place.tauCetiEquiv (AlgEquiv.refl : F ≃ₐ[k] F) (Place.ofWC P)
  have hord : P.ord f = P'.ord f := (Place.ord_tauCetiEquiv AlgEquiv.refl (Place.ofWC P) f).symm
  refine ⟨D.coeff P', ?_⟩
  rw [hord, ← TauCeti.Divisor.coeff_principal hF, hD,
    TauCeti.AlgebraicGeometry.WeilDivisor.coeff_zsmul]

/-- **D3.4: the genus of an unramified Kummer cover** (draft §3, `metrodisks.tex` l.205–215). Let
`F` be a function field over an algebraically closed field `k` of characteristic `0`, let
`f ∈ F^×` with `div f ∈ n Div(F)`, and let `F_D = F(u)` with `u^n = f` have degree `n` over `F`.
Then `g(F_D) = 1 + n (g(F) − 1)`, written without subtraction. -/
theorem genus_add_eq [IsAlgClosed k] [CharZero k] (hF : TauCeti.IsFunctionField k F) {n : ℕ}
    (f : Fˣ)
    (hdiv : ∃ D : TauCeti.Divisor k F, TauCeti.Divisor.principal hF f = (n : ℤ) • D)
    {FD : Type} [Field FD] [Algebra F FD] [Algebra k FD] [IsScalarTower k F FD]
    (pb : PowerBasis F FD) (hu : pb.gen ^ n = algebraMap F FD f) (hdim : pb.dim = n) :
    TauCeti.genus k FD + n = n * TauCeti.genus k F + 1 := by
  have : FiniteDimensional F FD := pb.finite
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  have hF' := isCurveFunctionField hF
  have hFD' := isCurveFunctionField (hF.finite_extension (E := FD))
  have := hF'.isFunctionField
  have := hFD'.isFunctionField
  have hn : 0 < n := hdim ▸ pb.dim_pos
  have h := two_mul_genus_sub_two_eq (k := k) hn pb.adjoin_gen_eq_top (pb.finrank.trans hdim)
    f.ne_zero hu (dvd_ord_of_principal_eq hF hdiv)
  rw [← genus_eq hF', ← genus_eq hFD', genus_eq_tauCeti, genus_eq_tauCeti] at h
  have h2 : (2 : ℤ) * (TauCeti.genus k FD + n) = 2 * (n * TauCeti.genus k F + 1) := by
    linear_combination h
  exact_mod_cast mul_left_cancel₀ two_ne_zero h2

end TauCeti

/-- **D3.4 in the form of the D3 assembly** (#960): for `F/ℂ_p` with `div f ∈ p^N Div(F)` and
`F_D = F(f^{1/p^N})` of degree `p^N`, `g(F_D) + p^N = p^N g(F) + 1`. -/
theorem genus_add_pow_eq_kummer (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra ℂ_[p] F]
    (hF : TauCeti.IsFunctionField ℂ_[p] F) {N : ℕ} (f : Fˣ)
    (hdiv : ∃ D : TauCeti.Divisor ℂ_[p] F, TauCeti.Divisor.principal hF f = ((p ^ N : ℕ) : ℤ) • D)
    {FD : Type} [Field FD] [Algebra F FD] [Algebra ℂ_[p] FD] [IsScalarTower ℂ_[p] F FD]
    (pb : PowerBasis F FD) (hu : pb.gen ^ (p ^ N) = algebraMap F FD f) (hdim : pb.dim = p ^ N) :
    TauCeti.genus ℂ_[p] FD + p ^ N = p ^ N * TauCeti.genus ℂ_[p] F + 1 :=
  genus_add_eq hF f hdiv pb hu hdim

end SectionConjecture.KummerGenus
