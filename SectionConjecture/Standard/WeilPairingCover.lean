import SectionConjecture.PartI.AbelKummer
import SectionConjecture.PartI.DivisorNorm
import SectionConjecture.Standard.PicardDivisible
import TauCeti.FieldTheory.FunctionField.Divisor.Conorm
import Mathlib.FieldTheory.KummerExtension
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Detecting nontrivial divisor classes on a Kummer cover

For the Weil pairing in §5 (splitglobal.tex, lines 152–154 and 340–342), let
div f = nD with n prime and invertible in the algebraically closed constant field.
If f is not an nth power, adjoin u with uⁿ = f. A deck transformation τ multiplies u
by a nontrivial root of unity c.

Choose Q away from div u and divide the class of τQ − Q by n on the cover.
Moving the divisor gives div w = τQ − Q − nY with Y disjoint from div u.
For E the pushforward of Y and g the inverse norm of w, div g = nE. The projection
formulas and Weil reciprocity upstairs give f(E) / g(D) = u(τQ) / u(Q) = c⁻¹.
-/

noncomputable section

namespace SectionConjecture.WeilPairing.Cover

open TauCeti TauCeti.Divisor TauCeti.AlgebraicGeometry AbelKummer WeilReciprocity

section Projection

variable {k F L : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
  [Field L] [Algebra F L] [Algebra k L] [IsScalarTower k F L]
  [FiniteDimensional F L]

/-- The action of an automorphism of the cover on a place upstairs. -/
private abbrev actPlace (τ : Gal(L/F)) (Q : TauCeti.Place k L) : TauCeti.Place k L :=
  TauCeti.Place.equivOfRingEquiv (RingEquiv.refl k) τ.toRingEquiv
    (fun c ↦ (τ.restrictScalars k).commutes c) Q

omit [IsAlgClosed k] in
/-- A deck transformation preserves the place below its translate. -/
private theorem restrict_actPlace (τ : Gal(L/F)) (Q : TauCeti.Place k L) :
    (actPlace τ Q).restrict k F = Q.restrict k F := by
  refine (TauCeti.Place.restrict_eq_iff_exists_ord_eq k F (actPlace τ Q) _).2
    ⟨TauCeti.Place.ramificationIdx F Q, TauCeti.Place.ramificationIdx_pos F Q, fun f ↦ ?_⟩
  change Q.ord (τ.symm (algebraMap F L f)) =
    (TauCeti.Place.ramificationIdx F Q : ℤ) * (Q.restrict k F).ord f
  rw [τ.symm.commutes f, TauCeti.Place.ord_algebraMap_restrict k F Q f]

omit [IsAlgClosed k] in
/-- A single place pushes to the place below with the same multiplicity. -/
private theorem push_single (Q : TauCeti.Place k L) (a : ℤ) :
    divisorNorm k F L (Finsupp.single Q a) = Finsupp.single (Q.restrict k F) a :=
  Finsupp.mapDomain_single (f := fun Q : TauCeti.Place k L ↦ Q.restrict k F)

variable (hF : TauCeti.IsFunctionField k F) (hL : TauCeti.IsFunctionField k L)

include hF hL in
/-- Pushforward preserves degree. -/
private theorem degree_push (Y : TauCeti.Divisor k L) : degree (divisorNorm k F L Y) = degree Y := by
  induction Y using Finsupp.induction_linear with
  | zero => rw [map_zero, degree_zero, degree_zero]
  | add D E hD hE => rw [map_add, degree_add, hD, hE, degree_add]
  | single Q a =>
    rw [push_single, degree_single, degree_single,
      (Q.restrict k F).degree_eq_one_of_isAlgClosed_of_isFunctionField hF,
      Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hL]

include hF hL in
/-- The projection formula for functions pulled back from the base. -/
theorem eval_push (Y : TauCeti.Divisor k L) (f : Fˣ) :
    eval (divisorNorm k F L Y) f = eval Y (mapU F L f) := by
  induction Y using Finsupp.induction_linear with
  | zero => rw [map_zero, eval_zero, eval_zero]
  | add A B hA hB => rw [map_add, eval_add, hA, hB, eval_add]
  | single P a => rw [push_single, eval_single, eval_single, normResidueOrOne_mapU hF hL]

omit [IsAlgClosed k] in
/-- Pushing forward preserves avoidance of the support of a pulled-back divisor. -/
private theorem disjoint_push (Y : TauCeti.Divisor k L) (D : TauCeti.Divisor k F)
    (h : Disjoint Y.support (conorm k L D).support) :
    Disjoint (divisorNorm k F L Y).support D.support := by
  classical
  refine Finset.disjoint_left.mpr fun P hP hD ↦ ?_
  obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support
    (f := fun Q : TauCeti.Place k L ↦ Q.restrict k F) (s := Y) hP)
  exact Finset.disjoint_left.mp h hQ ((mem_support_conorm_iff k L).mpr hD)

include hF hL in
/-- The projection formula for a norm on an arbitrary divisor. A place contributes
with multiplicity equal to its ramification index in the conorm. -/
theorem eval_normU (D : TauCeti.Divisor k F) (w : Lˣ)
    (hw : IsUnitAtSupport (conorm k L D) w) :
    eval D (normU F w) = eval (conorm k L D) w := by
  classical
  have hmaps : ∀ Q ∈ (conorm k L D).support, Q.restrict k F ∈ D.support :=
    fun Q hQ ↦ (mem_support_conorm_iff k L).mp hQ
  rw [eval_eq_finsuppProd, eval_eq_finsuppProd, Finsupp.prod, Finsupp.prod,
    ← Finset.prod_fiberwise_of_maps_to hmaps]
  refine Finset.prod_congr rfl fun P hP ↦ ?_
  have hmem (Q : TauCeti.Place k L) :
      Q ∈ (conorm k L D).support.filter (fun Q ↦ Q.restrict k F = P) ↔ Q.restrict k F = P := by
    rw [Finset.mem_filter, mem_support_conorm_iff k L]
    exact ⟨And.right, fun h ↦ ⟨h.symm ▸ hP, h⟩⟩
  have hres := normResidueOrOne_normU hF hL P hmem (g := w)
    (fun Q hQ ↦ isUnitAtSupport_iff.mp hw _ (Finset.mem_filter.mp hQ).1)
  rw [hres.2, ← Finset.prod_zpow]
  refine Finset.prod_congr rfl fun Q hQ ↦ ?_
  change (_ ^ _ : kˣ) ^ D.coeff P = _ ^ (conorm k L D).coeff Q
  rw [coeff_conorm, (hmem Q).mp hQ, zpow_mul, zpow_natCast]

end Projection

section Kummer

open Polynomial

/-- Adjoin a prime-degree root of a non-power. The resulting Galois cover has a
deck transformation acting on the generator by a nontrivial scalar in the constant field. -/
private theorem of_kummer (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
    {n : ℕ} [NeZero (n : k)] (hn : n.Prime) (f : Fˣ)
    (hf : ∀ a : F, a ^ n ≠ (f : F)) {P : Prop}
    (go : ∀ (L : Type) [Field L] [Algebra F L] [Algebra k L] [IsScalarTower k F L]
      [FiniteDimensional F L] (u : Lˣ),
      u ^ n = Units.map (algebraMap F L).toMonoidHom f →
      ∀ (τ : L ≃ₐ[F] L) (c : kˣ), c ≠ 1 →
      Units.map τ.toMonoidHom u = Units.map (algebraMap k L).toMonoidHom c * u → P) :
    P := by
  have key : ∀ (L : Type) [Field L] [Algebra F L]
      [IsSplittingField F L (X ^ n - C (f : F))], P := by
    intro L _ _ _
    let : Algebra k L := ((algebraMap F L).comp (algebraMap k F)).toAlgebra
    have : IsScalarTower k F L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have : NeZero n := ⟨hn.ne_zero⟩
    -- a primitive `n`-th root of unity in `k`, and its image in `F`
    obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root (cyclotomic n k)
      (degree_cyclotomic_pos n k hn.pos).ne'
    rw [isRoot_cyclotomic_iff] at hζ
    have hζF : IsPrimitiveRoot (algebraMap k F ζ) n :=
      hζ.map_of_injective (algebraMap k F).injective
    have hprim : (primitiveRoots n F).Nonempty :=
      ⟨_, (mem_primitiveRoots hn.pos).mpr hζF⟩
    have H : Irreducible (X ^ n - C (f : F)) :=
      X_pow_sub_C_irreducible_of_prime hn hf
    have : FiniteDimensional F L :=
      IsSplittingField.finiteDimensional L (X ^ n - C (f : F))
    -- the Kummer generator
    obtain ⟨α, hα⟩ : ∃ α : L, α ^ n = algebraMap F L (f : F) :=
      ⟨_, rootOfSplitsXPowSubC_pow (n := n) (f : F) L⟩
    have hα0 : α ≠ 0 := by
      rintro rfl
      rw [zero_pow hn.ne_zero] at hα
      exact (map_ne_zero (algebraMap F L)).mpr f.ne_zero hα.symm
    -- the automorphism `α ↦ ζ α`
    obtain ⟨τ, hτ⟩ : ∃ τ : L ≃ₐ[F] L, τ α = algebraMap k L ζ * α := by
      refine ⟨(autEquivZmod H L hζF).symm
        (Multiplicative.ofAdd ((1 : ℕ) : ZMod n)), ?_⟩
      rw [autEquivZmod_symm_apply_natCast H L hα hζF 1, pow_one, Algebra.smul_def,
        IsScalarTower.algebraMap_apply k F L]
    refine go L (Units.mk0 α hα0) ?_ τ
      (Units.mk0 ζ (hζ.ne_zero hn.ne_zero))
      (fun h ↦ hζ.ne_one hn.one_lt (congrArg Units.val h)) ?_
    · apply Units.ext
      rw [Units.val_pow_eq_pow_val, Units.coe_map]
      exact hα
    · apply Units.ext
      rw [Units.val_mul, Units.coe_map, Units.coe_map]
      exact hτ
  exact key (SplittingField (X ^ n - C (f : F)))

end Kummer

/-- An eigenfunction with nontrivial constant eigenvalue gives a divisor witness upstairs. -/
private theorem exists_deck_pairing_witness {k L : Type} [Field k] [IsAlgClosed k] [Field L]
    [Algebra k L] (hL : TauCeti.IsFunctionField k L) {n : ℕ} (hn : 0 < n) (u : Lˣ)
    (τ : L ≃ₐ[k] L) (c : kˣ) (hc : c ≠ 1)
    (hu : Units.map τ.toMonoidHom u = Units.map (algebraMap k L).toMonoidHom c * u) :
    ∃ (Q : TauCeti.Place k L) (Y : TauCeti.Divisor k L) (w : Lˣ),
      degree Y = 0 ∧ Disjoint Y.support (principal hL u).support ∧
        principal hL w =
          Finsupp.single (TauCeti.Place.equivOfRingEquiv (RingEquiv.refl k)
            τ.toRingEquiv τ.commutes Q) 1 - Finsupp.single Q 1 - (n : ℤ) • Y ∧
        IsUnitAtSupport (principal hL u) w ∧
        eval (principal hL u) w * (eval Y u) ^ n ≠ 1 := by
  let _ : Infinite (TauCeti.Place k L) := TauCeti.Place.infinite hL
  obtain ⟨Q, hQ⟩ := Infinite.exists_notMem_finset (principal hL u).support
  let B : TauCeti.Divisor k L := Finsupp.single Q 1
  let A : TauCeti.Divisor k L := transport (RingEquiv.refl k) τ.toRingEquiv τ.commutes B
  have hA_def : A =
      Finsupp.single (TauCeti.Place.equivOfRingEquiv (RingEquiv.refl k)
        τ.toRingEquiv τ.commutes Q) 1 :=
    transport_single (RingEquiv.refl k) τ.toRingEquiv τ.commutes Q 1
  have hr (P : TauCeti.Place k L) : P.degree = 1 :=
    P.degree_eq_one_of_isAlgClosed_of_isFunctionField hL
  have hBdeg : degree B = 1 := by simp [B, degree_single, hr]
  have hAdeg : degree A = 1 :=
    (degree_transport (RingEquiv.refl k) τ.toRingEquiv τ.commutes B).trans hBdeg
  have hDdeg : degree (A - B) = 0 := by rw [degree_sub, hAdeg, hBdeg, sub_self]
  obtain ⟨Y₀, hY₀, w₀, hw₀⟩ :=
    PicardDivisible.exists_principal_eq_sub_nsmul hL hn.ne' (A - B) hDdeg
  obtain ⟨Y, hmove, hdisj⟩ :=
    exists_linearlyEquivalent_disjoint_support hL Y₀ (principal hL u).support
  have hY : degree Y = 0 := (degree_eq_of_linearlyEquivalent hL hmove).symm.trans hY₀
  obtain ⟨g, hg⟩ := (linearlyEquivalent_iff hL).mp hmove
  let w := w₀ * g ^ (n : ℤ)
  have hw : principal hL w = A - B - (n : ℤ) • Y := by
    change principal hL (w₀ * g ^ (n : ℤ)) = _
    rw [principal_mul, principal_zpow, hw₀, hg, smul_sub]
    abel
  have hBu : IsUnitAtSupport B u :=
    isUnitAtSupport_single (not_ne_iff.mp
      ((mem_support_principal_iff hL).not.mp hQ)) 1
  have hAu' : IsUnitAtSupport A (Units.map τ.toMonoidHom u) :=
    isUnitAtSupport_transport (RingEquiv.refl k) τ.toRingEquiv τ.commutes hBu
  have hconst : principal hL (Units.map (algebraMap k L).toMonoidHom c) = 0 :=
    principal_eq_zero_of_isAlgebraic hL (isAlgebraic_algebraMap (c : k))
  have hAu : IsUnitAtSupport A u := by
    rw [isUnitAtSupport_iff_disjoint hL, hu, principal_mul, hconst, zero_add] at hAu'
    exact (isUnitAtSupport_iff_disjoint hL A u).mpr hAu'
  have hYu : IsUnitAtSupport Y u := (isUnitAtSupport_iff_disjoint hL Y u).mpr hdisj
  have hwu : IsUnitAtSupport (principal hL w) u :=
    hw ▸ ((hAu.sub hBu).sub (hYu.zsmul (n : ℤ)))
  have hdwu : Disjoint (principal hL u).support (principal hL w).support :=
    ((isUnitAtSupport_iff_disjoint hL _ _).mp hwu).symm
  have hcomm := WeilReciprocity.eval_principal_comm hL hdwu
  have hvalue : eval A (Units.map τ.toMonoidHom u) = eval B u :=
    eval_transport (RingEquiv.refl k) τ.toRingEquiv τ.commutes hr B u
  have hAconst : IsUnitAtSupport A (Units.map (algebraMap k L).toMonoidHom c) :=
    fun P _ ↦ P.ord_algebraMap (c : k)
  have hconstantValue : eval A (Units.map (algebraMap k L).toMonoidHom c) = c ^ degree A :=
    eval_algebraMap hr A c
  rw [hu, eval_mul hAconst hAu, hconstantValue, hAdeg, zpow_one] at hvalue
  have hquot : eval A u / eval B u = c⁻¹ := by
    rw [← hvalue, div_mul_eq_div_div_swap, div_self', one_div]
  refine ⟨Q, Y, w, hY, hdisj, by rwa [← hA_def],
    (isUnitAtSupport_iff_disjoint hL _ _).mpr hdwu, ?_⟩
  rw [hcomm, hw, eval_sub, eval_sub, eval_zsmul, zpow_natCast, div_mul_cancel, hquot]
  exact inv_ne_one.mpr hc

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]

omit [IsAlgClosed k] in
/-- If the function defining a multiple of a divisor is a power, that divisor is principal. -/
theorem principal_of_pow (hF : TauCeti.IsFunctionField k F) {n : ℕ} (hn : 0 < n)
    (D : TauCeti.Divisor k F) (f : Fˣ) (hf : principal hF f = (n : ℤ) • D)
    (a : F) (ha : a ^ n = (f : F)) : ∃ v, principal hF v = D := by
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [zero_pow hn.ne'] at ha
    exact f.ne_zero ha.symm
  let v := Units.mk0 a ha0
  have hv : v ^ (n : ℤ) = f := by
    rw [zpow_natCast]
    exact Units.ext ((Units.val_pow_eq_pow_val _ _).trans ha)
  have he : (n : ℤ) • principal hF v = (n : ℤ) • D := by
    rw [← principal_zpow, hv, hf]
  refine ⟨v, WeilDivisor.ext fun P ↦ ?_⟩
  have h := congrArg (fun E : TauCeti.Divisor k F ↦ E.coeff P) he
  simp only [WeilDivisor.coeff_zsmul] at h
  exact mul_left_cancel₀ (Int.ofNat_ne_zero.mpr hn.ne') h

/-- Detect a non-power by pairing with the pushforward of a division of a deck difference.
On the Kummer cover the chosen function becomes an nth power. Its root has divisor
the conorm of D, so the two projection formulas bring the reciprocity calculation
back down to the original curve. -/
theorem exists_test_divisor (hF : TauCeti.IsFunctionField k F) {n : ℕ} [NeZero (n : k)]
    (hn : n.Prime) (D : TauCeti.Divisor k F) (f : Fˣ)
    (hf : principal hF f = (n : ℤ) • D) (hne : ∀ a : F, a ^ n ≠ (f : F)) :
    ∃ (E : TauCeti.Divisor k F) (g : Fˣ), degree E = 0 ∧ principal hF g = (n : ℤ) • E ∧
      Disjoint D.support E.support ∧ eval E f / eval D g ≠ 1 := by
  refine of_kummer k F hn f hne ?_
  intro L _ _ _ _ _ u hu τ c hc hτ
  have hL : TauCeti.IsFunctionField k L := hF.finite_extension
  change u ^ n = mapU F L f at hu
  have hcon : principal hL u = conorm k L D := by
    have hu' : u ^ (n : ℤ) = mapU F L f := by
      rw [zpow_natCast]; exact hu
    have hk : principal hL (u ^ (n : ℤ)) = conorm k L (principal hF f) := by
      rw [hu', conorm_principal k L hF hL]
    rw [principal_zpow, hf, map_zsmul] at hk
    refine WeilDivisor.ext fun R ↦ ?_
    have h := congrArg (fun A : TauCeti.Divisor k L ↦ A.coeff R) hk
    simp only [WeilDivisor.coeff_zsmul] at h
    exact mul_left_cancel₀ (Int.ofNat_ne_zero.mpr hn.ne_zero) h
  obtain ⟨Q, Y, w, hY, hd, hw, hwD, hneq⟩ :=
    exists_deck_pairing_witness hL hn.pos u (τ.restrictScalars k) c hc hτ
  rw [hcon] at hd hwD hneq
  change principal hL w = Finsupp.single (actPlace τ Q) 1 - Finsupp.single Q 1 - (n : ℤ) • Y at hw
  refine ⟨divisorNorm k F L Y, (normU F w)⁻¹, (degree_push hF hL Y).trans hY, ?_,
    (disjoint_push Y D hd).symm, ?_⟩
  · rw [principal_inv, principal_normU hF hL, hw, map_sub, map_sub, push_single,
      push_single, restrict_actPlace, sub_self, zero_sub, neg_neg, map_zsmul]
  · rw [eval_inv, div_inv_eq_mul, eval_normU hF hL D w hwD, eval_push hF hL, ← hu,
      ← zpow_natCast, eval_zpow, zpow_natCast, mul_comm]
    exact hneq

end SectionConjecture.WeilPairing.Cover
