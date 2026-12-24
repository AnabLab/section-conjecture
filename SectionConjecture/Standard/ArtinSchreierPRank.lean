import SectionConjecture.Standard.ArtinSchreierGenus
import SectionConjecture.Standard.WeilPairing
import SectionConjecture.Ported.WeilCurves.Hurwitz.Tame
import SectionConjecture.Ported.WeilCurves.Hurwitz.Lift
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90

/-!
# The `p`-rank of an Artin–Schreier curve

Let `F = k(x, y)`, `y^p − y = P(x)`, be an Artin–Schreier function field over an algebraically
closed field `k` of characteristic `p`, with `deg P` prime to `p`. We show `Pic⁰(F)[p] = 0`
(#961), through the Galois group `G = ⟨σ⟩`, `σ y = y + 1`, of `F / k(x)`.

This file is work in progress: so far it has the Galois group and its action on places and
divisors.
-/

noncomputable section

open Module Polynomial IntermediateField
open scoped IntermediateField

namespace SectionConjecture.ArtinSchreierPRank

open WeilCurves.FunctionField ArtinSchreierGenus

/-- The places of `WeilCurves`. -/
local notation "WPlace" => WeilCurves.FunctionField.Place

/-- The divisors of `WeilCurves`. -/
local notation "WDivisor" => WeilCurves.FunctionField.Divisor

/-- The divisor of a function, in `WeilCurves`. -/
local notation "wdiv" => WeilCurves.FunctionField.Divisor.div

/-! ### The Galois group -/

section Galois

variable {k F : Type} [Field k] [Field F] [Algebra k F] {p : ℕ} [hp : Fact p.Prime] [CharP k p]
  {x y : F} {f : k[X]}

omit hp in
theorem charP_of_charP (p : ℕ) [CharP k p] : CharP F p :=
  charP_of_injective_algebraMap (algebraMap k F).injective p

theorem aeval_asPoly_add_natCast (hxy : y ^ p - y = aeval x f) (n : ℕ) :
    aeval (y + n) (asPoly x p f) = 0 := by
  have := charP_of_charP (k := k) (F := F) p
  have hn : (n : F) ^ p = n := by
    have := map_natCast (frobenius F p) n
    rwa [frobenius_def] at this
  have h := aeval_asPoly (x := x) (Q := f) hxy
  simp only [asPoly, map_sub, map_pow, aeval_X, aeval_C] at h ⊢
  rw [add_pow_char, hn]
  linear_combination h

/-- **The Artin–Schreier automorphism** `σ : y ↦ y + 1` of `F / k(x)`: it generates
`Gal(F / k(x))`, a group of order `p`. -/
theorem exists_generator (hgen : IntermediateField.adjoin k {x, y} = ⊤)
    (hxy : y ^ p - y = aeval x f) (hfin : finrank k⟮x⟯ F = p) :
    ∃ σ : F ≃ₐ[k⟮x⟯] F, σ y = y + 1 ∧ σ ^ p = 1 ∧ IsGalois k⟮x⟯ F ∧
      ∀ g : F ≃ₐ[k⟮x⟯] F, g ∈ Subgroup.zpowers σ := by
  have := charP_of_charP (k := k) (F := F) p
  have hint := isIntegral_of_asPoly (x := x) (Q := f) hxy
  set pb := PowerBasis.ofAdjoinEqTop hint (adjoin_eq_top_of_adjoin hgen hxy)
  have hpbgen : pb.gen = y := rfl
  have hmin := minpoly_eq hgen hxy hfin
  have hfd : FiniteDimensional k⟮x⟯ F := pb.finite
  have hroot : aeval (y + 1) (minpoly k⟮x⟯ pb.gen) = 0 := by
    rw [hpbgen, hmin]
    simpa using aeval_asPoly_add_natCast hxy 1
  set σ : F ≃ₐ[k⟮x⟯] F := (algEquivEquivAlgHom k⟮x⟯ F).symm (pb.lift (y + 1) hroot)
  have hσ : σ y = y + 1 := pb.lift_gen (y + 1) hroot
  have hpow : ∀ n : ℕ, (σ ^ n) y = y + n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, AlgEquiv.mul_apply, hσ, map_add, ih, map_one]
      push_cast; ring
  have hext : ∀ g h : F ≃ₐ[k⟮x⟯] F, g y = h y → g = h := fun g h hgh ↦
    AlgEquiv.coe_toAlgHom_injective (pb.algHom_ext hgh)
  have hσp : σ ^ p = 1 := hext _ _ (by rw [hpow, CharP.cast_eq_zero, add_zero]; rfl)
  have hinj : Function.Injective fun i : Fin p ↦ σ ^ (i : ℕ) := by
    intro i j hij
    have := congrArg (fun g : F ≃ₐ[k⟮x⟯] F ↦ g y) hij
    simp only [hpow, add_right_inj] at this
    have hmod := (CharP.natCast_eq_natCast F p).mp this
    exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt hmod i.2 j.2)
  have hcard_le : Nat.card (F ≃ₐ[k⟮x⟯] F) ≤ p := by
    rw [Nat.card_congr (algEquivEquivAlgHom k⟮x⟯ F).toEquiv, ← hfin]
    exact card_algHom_le_finrank k⟮x⟯ F F
  have hcard_ge : p ≤ Nat.card (F ≃ₐ[k⟮x⟯] F) := by
    have := Nat.card_le_card_of_injective _ hinj
    rwa [Nat.card_eq_fintype_card, Fintype.card_fin] at this
  have hcard : Nat.card (F ≃ₐ[k⟮x⟯] F) = p := le_antisymm hcard_le hcard_ge
  have hgal : IsGalois k⟮x⟯ F := IsGalois.of_card_aut_eq_finrank _ _ (by rw [hcard, hfin])
  have hσ1 : σ ≠ 1 := by
    intro h
    have := congrArg (fun g : F ≃ₐ[k⟮x⟯] F ↦ g y) h
    rw [hσ, AlgEquiv.one_apply, add_eq_left] at this
    exact one_ne_zero this
  have hord : orderOf σ = p := by
    rcases hp.out.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hσp) with h | h
    · exact absurd (orderOf_eq_one_iff.mp h) hσ1
    · exact h
  have htop : Subgroup.zpowers σ = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    rw [Nat.card_zpowers, hord, hcard]
  exact ⟨σ, hσ, hσp, hgal, fun g ↦ htop ▸ Subgroup.mem_top g⟩

end Galois

/-! ### The action on places and divisors -/

section Action

variable {k F K : Type} [Field k] [Field F] [Algebra k F] [Field K] [Algebra k K] [Algebra K F]
  [IsScalarTower k K F]

/-- The place `g Q = {z | g⁻¹ z ∈ Q}`. -/
def smulPlace (g : F ≃ₐ[K] F) (Q : WPlace k F) : WPlace k F :=
  ⟨Q.1.comap g.symm.toAlgHom.toRingHom, fun htop ↦ Q.ne_top (top_unique fun z _ ↦ by
      have : g z ∈ Q.1.comap g.symm.toAlgHom.toRingHom := by
        rw [htop]; exact ValuationSubring.mem_top _
      simpa using ValuationSubring.mem_comap.mp this),
    fun c ↦ ValuationSubring.mem_comap.mpr (by
      change g.symm (algebraMap k F c) ∈ Q.1
      rw [IsScalarTower.algebraMap_apply k K F, AlgEquiv.commutes,
        ← IsScalarTower.algebraMap_apply]
      exact Q.algebraMap_mem c)⟩

theorem mem_smulPlace {g : F ≃ₐ[K] F} {Q : WPlace k F} {z : F} :
    z ∈ (smulPlace g Q).1 ↔ g.symm z ∈ Q.1 := ValuationSubring.mem_comap

/-- `Gal(F/K)` acts on the places of `F`. -/
abbrev placeAction : MulAction (F ≃ₐ[K] F) (WPlace k F) where
  smul := smulPlace
  one_smul Q := Subtype.ext (ValuationSubring.ext _ _ fun z ↦ by
    change z ∈ (smulPlace 1 Q).1 ↔ _
    rw [mem_smulPlace]; rfl)
  mul_smul g h Q := Subtype.ext (ValuationSubring.ext _ _ fun z ↦ by
    change z ∈ (smulPlace (g * h) Q).1 ↔ z ∈ (smulPlace g (smulPlace h Q)).1
    rw [mem_smulPlace, mem_smulPlace, mem_smulPlace]; rfl)

attribute [local instance] placeAction Finsupp.comapDistribMulAction

theorem mem_smul {g : F ≃ₐ[K] F} {Q : WPlace k F} {z : F} :
    z ∈ (g • Q).1 ↔ g.symm z ∈ Q.1 :=
  show z ∈ (smulPlace g Q).1 ↔ _ from mem_smulPlace

theorem restrict_smul [Algebra.IsIntegral K F] (g : F ≃ₐ[K] F) (Q : WPlace k F) :
    (g • Q).restrict (K := K) = Q.restrict (K := K) :=
  Subtype.ext (ValuationSubring.ext _ _ fun c ↦ by
    rw [WeilCurves.FunctionField.Place.mem_restrict, WeilCurves.FunctionField.Place.mem_restrict,
      mem_smul, AlgEquiv.commutes])

variable [PerfectField k] [IsFunctionField k F]

theorem ord_smul (g : F ≃ₐ[K] F) (Q : WPlace k F) (z : F) :
    (g • Q).ord z = Q.ord (g.symm z) := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  obtain ⟨a, ha⟩ := (g • Q).exists_ord_eq_one
  have ha0 : a ≠ 0 := by rintro rfl; simp at ha
  obtain ⟨π, hπ⟩ := Q.exists_ord_eq_one
  have hπ0 : π ≠ 0 := by rintro rfl; simp at hπ
  have hne : ∀ w : F, w ≠ 0 → g.symm w ≠ 0 := fun w hw ↦ by simpa using hw
  refine ord_eq_of_nonneg_iff (f := (g • Q).ord) (g := fun w ↦ Q.ord (g.symm w))
    (fun hx hy ↦ (g • Q).ord_mul hx hy)
    (fun hx hy ↦ by simp only [map_mul]; exact Q.ord_mul (hne _ hx) (hne _ hy))
    ha0 ha (b := g π) (by simpa using hπ0) (by simpa using hπ) (fun w hw ↦ ?_) hz
  have h1 := (g • Q).mem_iff_ord_nonneg (f := w)
  have h2 := Q.mem_iff_ord_nonneg (f := g.symm w)
  rw [or_iff_right hw] at h1
  rw [or_iff_right (hne w hw)] at h2
  rw [← h1, ← h2, mem_smul]

theorem div_smul (g : F ≃ₐ[K] F) (z : F) : wdiv k (g z) = g • wdiv k z := by
  refine Finsupp.ext fun Q ↦ ?_
  rw [Finsupp.comapSMul_apply, Divisor.div_apply, Divisor.div_apply, ord_smul,
    AlgEquiv.aut_inv, AlgEquiv.symm_symm]

theorem deg_eq_one [IsAlgClosed k] (Q : WPlace k F) : Q.deg = 1 := by
  have h := IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := Q.ResidueField)
  rw [WeilCurves.FunctionField.Place.deg,
    ← (LinearEquiv.ofBijective (Algebra.linearMap k Q.ResidueField) h).finrank_eq,
    finrank_self]

theorem deg_eq_sum [IsAlgClosed k] (D : WDivisor k F) :
    D.deg = D.sum fun _ n ↦ n := by
  rw [WeilCurves.FunctionField.Divisor.deg]
  exact Finsupp.sum_congr fun Q _ ↦ by rw [deg_eq_one, Nat.cast_one, mul_one]

theorem deg_smul [IsAlgClosed k] (g : F ≃ₐ[K] F) (D : WDivisor k F) :
    (g • D).deg = D.deg := by
  rw [deg_eq_sum, deg_eq_sum, Finsupp.comapSMul_def,
    Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]

end Action

end SectionConjecture.ArtinSchreierPRank
