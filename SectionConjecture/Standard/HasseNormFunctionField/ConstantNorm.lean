import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90
import SectionConjecture.Standard.HasseNormFunctionField.ClassCharacter
import SectionConjecture.Standard.HasseNormFunctionField.ConstantResidue
import SectionConjecture.Standard.HasseNormFunctionField.DivisorNorm
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Basic

/-!
# The norm theorem for constant extensions

Let `F = K k'` be a constant extension of a function field `K` over a finite field `k`. If the
residue degree `f(P)` divides `ord_{P ∩ K} a` for all places `P` of `F`, then `a ∈ Kˣ` is a norm
from `F`.

This is the case of an unramified cyclic extension by constants of the Hasse norm theorem
(J. Tate, *Global class field theory*, §9.6, in Cassels and Fröhlich, *Algebraic Number Theory*).
The proof is direct: write the divisor of `a` as the norm of a divisor `D` of degree zero on `F`.
The norm maps `Cl⁰(F)` onto `Cl⁰(K)`, by the comparison of class characters. The invariant classes
in `Cl⁰(F)` come from `Cl⁰(K)`, by Hilbert 90 and because `F/K` is unramified. A count in the
finite group `Cl⁰(F)` then shows that a class of norm zero has the form `σ c - c`. So `a` differs
from a norm by a constant, and constants are norms from `k'`.
-/

set_option autoImplicit false

namespace SectionConjecture.Standard.HasseNorm

open TauCeti TauCeti.AlgebraicGeometry Finset
open scoped TauCeti.AlgebraicGeometry.WeilDivisor
open ClassCharacter (Cl cl)

/-- If `N` is onto, `N ∘ s = 0`, and the kernel of `s` is contained in the image of a map from the
target of `N`, then the kernel of `N` is the image of `s`. All groups are finite. -/
theorem ker_le_range_of_card {C B : Type*} [AddCommGroup C] [AddCommGroup B] [Finite C] [Finite B]
    (s : C →+ C) (N : C →+ B) (j : B → C) (hN : Function.Surjective N) (hNs : ∀ c, N (s c) = 0)
    (hs : ∀ c, s c = 0 → ∃ b, j b = c) : N.ker ≤ s.range := by
  have hle : s.range ≤ N.ker := by
    rintro _ ⟨c, rfl⟩
    exact hNs c
  have h1 : Nat.card s.ker * Nat.card s.range = Nat.card C := by
    rw [← AddSubgroup.index_ker, AddSubgroup.card_mul_index]
  have h2 : Nat.card N.ker * Nat.card B = Nat.card C := by
    rw [← AddSubgroup.card_mul_index N.ker, AddSubgroup.index_ker,
      AddMonoidHom.range_eq_top.mpr hN, AddSubgroup.card_top]
  have h3 : Nat.card s.ker ≤ Nat.card B := by
    choose g hg using fun c : s.ker => hs c c.2
    exact Nat.card_le_card_of_injective g fun c d h => Subtype.ext (by rw [← hg c, ← hg d, h])
  have h4 : Nat.card N.ker ≤ Nat.card s.range := by
    have hB : 0 < Nat.card B := Nat.card_pos
    by_contra! hlt
    have : Nat.card s.ker * Nat.card s.range ≤ Nat.card B * Nat.card s.range :=
      Nat.mul_le_mul_right _ h3
    nlinarith
  exact (AddSubgroup.eq_of_le_of_card_ge hle h4).ge

variable {k K F k' : Type} [Field k] [Field K] [Field F] [Field k'] [Algebra k K] [Algebra k F]
  [Algebra K F] [IsScalarTower k K F] [Algebra k k'] [Algebra k' F] [IsScalarTower k k' F]
  [FiniteDimensional k k']

section

variable [Finite k]

/-- A constant extension by `k'` has degree `[k' : k]`. -/
theorem finrank_eq_of_constantCompositum (hex : IsIntegrallyClosedIn k K)
    (hcomp : constantCompositum K k' F = ⊤) : Module.finrank K F = Module.finrank k k' := by
  rw [← finrank_constantCompositum_eq_finrank_of_isSeparable K k' F hex, hcomp,
    IntermediateField.finrank_top']

variable [FiniteDimensional K F] [IsGalois K F]

/-- The norm of a constant in a constant extension is the norm of the constants. -/
theorem norm_constant (hex : IsIntegrallyClosedIn k K) (hcomp : constantCompositum K k' F = ⊤)
    (c : k') : Algebra.norm K (algebraMap k' F c) = algebraMap k K (Algebra.norm k c) := by
  have : Finite k' := Module.finite_of_finite k
  let ρ : Gal(F/K) →* Gal(k'/k) :=
    (AlgEquiv.restrictNormalHom k').comp (AlgEquiv.restrictScalarsHom k)
  have hρ : ∀ (σ : Gal(F/K)) (x : k'), algebraMap k' F (ρ σ x) = σ (algebraMap k' F x) :=
    fun σ x => AlgEquiv.restrictNormal_commutes (σ.restrictScalars k) k' x
  have hinj : Function.Injective ρ := by
    rw [injective_iff_map_eq_one]
    intro σ hσ
    exact eq_one_of_constants hcomp σ fun x => by rw [← hρ, hσ, AlgEquiv.one_apply]
  have hbij : Function.Bijective ρ := by
    rw [Nat.bijective_iff_injective_and_card]
    exact ⟨hinj, by rw [IsGalois.card_aut_eq_finrank, IsGalois.card_aut_eq_finrank,
      finrank_eq_of_constantCompositum hex hcomp]⟩
  apply (algebraMap K F).injective
  rw [Algebra.norm_eq_prod_automorphisms, ← IsScalarTower.algebraMap_apply k K F,
    IsScalarTower.algebraMap_apply k k' F, Algebra.norm_eq_prod_automorphisms, map_prod]
  exact Fintype.prod_bijective ρ hbij _ _ fun σ => (hρ σ c).symm

/-- Constants are norms of constants. -/
theorem exists_norm_constant (hex : IsIntegrallyClosedIn k K)
    (hcomp : constantCompositum K k' F = ⊤) (c : k) :
    ∃ x : k', Algebra.norm K (algebraMap k' F x) = algebraMap k K c := by
  have : Finite k' := Module.finite_of_finite k
  obtain ⟨x, hx⟩ := FiniteField.norm_surjective k k' c
  exact ⟨x, by rw [norm_constant hex hcomp, hx]⟩

/-- In a constant extension a divisor invariant under the Galois group is a conorm. -/
theorem exists_conorm_eq (hF : IsFunctionField k F) (hcomp : constantCompositum K k' F = ⊤)
    {D : Divisor k F} (hD : ∀ σ : Gal(F/K), σ • D = D) :
    ∃ E : Divisor k K, Divisor.conorm k F E = D := by
  classical
  obtain ⟨r, hr⟩ := (Place.restrict_surjective (k := k) (F := K) hF).hasRightInverse
  have hr' : ∀ P : Place k F, D (r (P.restrict k K)) = D P := fun P => by
    obtain ⟨σ, hσ⟩ := Place.exists_smul_eq_of_restrict_eq (k := k) (F := K)
      (hr (P.restrict k K) : (r (P.restrict k K)).restrict k K = P.restrict k K)
    have h := congrArg (fun E => WeilDivisor.coeff E P) (hD σ)
    rw [WeilDivisor.coeff_smul, inv_smul_eq_iff.mpr hσ.symm] at h
    exact h
  refine ⟨Finsupp.ofSupportFinite (fun Q => D (r Q))
    ((D.hasFiniteSupport.preimage hr.injective.injOn)), WeilDivisor.ext fun P => ?_⟩
  rw [Divisor.coeff_conorm, ramificationIdx_eq_one hcomp, Nat.cast_one, one_mul]
  exact hr' P

end

variable [FiniteDimensional K F]

omit [Algebra k k'] [Algebra k' F] [IsScalarTower k k' F] [FiniteDimensional k k'] in
/-- The degree of a conorm in a Galois extension, over the same constants. -/
theorem degree_conorm_eq (hK : IsFunctionField k K) (E : Divisor k K) :
    Divisor.degree (Divisor.conorm k F E) = Module.finrank K F * Divisor.degree E := by
  have h := Divisor.finrank_mul_degree_conorm (k' := k) (F' := F) hK E
  rwa [Module.finrank_self, Nat.cast_one, one_mul] at h

section Classes

variable [IsGalois K F] (hK : IsFunctionField k K) (hF : IsFunctionField k F)

/-- The norm on divisor classes. -/
noncomputable def classNorm : Cl hF →+ Cl hK :=
  WeilDivisor.OrderSystem.ClassGroup.lift (Place.orderSystem hF)
    ((cl hK).comp (divisorNorm k K F)) fun z => by
      rw [Divisor.principalDivisor_eq, AddMonoidHom.comp_apply, divisorNorm_principal hK hF]
      exact (Divisor.divisorClass_eq_zero_iff hK).mpr ⟨_, rfl⟩

/-- The norm of the class of a divisor. -/
theorem classNorm_cl (D : Divisor k F) :
    classNorm hK hF (cl hF D) = cl hK (divisorNorm k K F D) :=
  WeilDivisor.OrderSystem.ClassGroup.lift_divisorClass ..

/-- The map `σ - 1` on divisor classes. -/
noncomputable def classDiff (σ : Gal(F/K)) : Cl hF →+ Cl hF :=
  WeilDivisor.OrderSystem.ClassGroup.lift (Place.orderSystem hF)
    ((cl hF).comp (DistribSMul.toAddMonoidHom (Divisor k F) σ - AddMonoidHom.id _)) fun z => by
      rw [Divisor.principalDivisor_eq, AddMonoidHom.comp_apply, AddMonoidHom.sub_apply, map_sub]
      change cl hF (σ • _) - cl hF _ = 0
      rw [smul_principal hF, (Divisor.divisorClass_eq_zero_iff hF).mpr ⟨_, rfl⟩,
        zero_sub, neg_eq_zero]
      exact (Divisor.divisorClass_eq_zero_iff hF).mpr ⟨_, rfl⟩

omit [FiniteDimensional K F] [IsGalois K F] in
/-- The value of `σ - 1` on the class of a divisor. -/
theorem classDiff_cl (σ : Gal(F/K)) (D : Divisor k F) :
    classDiff hF σ (cl hF D) = cl hF (σ • D - D) :=
  WeilDivisor.OrderSystem.ClassGroup.lift_divisorClass ..

/-- The norm of classes preserves the degree. -/
theorem degreeClass_classNorm (c : Cl hF) :
    Divisor.degreeClass hK (classNorm hK hF c) = Divisor.degreeClass hF c := by
  obtain ⟨D, rfl⟩ := (Place.orderSystem hF).divisorClass_surjective c
  rw [classNorm_cl, Divisor.degreeClass_divisorClass, Divisor.degreeClass_divisorClass,
    degree_divisorNorm]

omit [IsGalois K F] in
/-- The classes `σ c - c` have degree zero. -/
theorem degreeClass_classDiff (σ : Gal(F/K)) (c : Cl hF) :
    Divisor.degreeClass hF (classDiff hF σ c) = 0 := by
  obtain ⟨D, rfl⟩ := (Place.orderSystem hF).divisorClass_surjective c
  rw [classDiff_cl, Divisor.degreeClass_divisorClass, Divisor.degree_sub, degree_smul, sub_self]

/-- The classes `σ c - c` have norm zero. -/
theorem classNorm_classDiff (σ : Gal(F/K)) (c : Cl hF) :
    classNorm hK hF (classDiff hF σ c) = 0 := by
  obtain ⟨D, rfl⟩ := (Place.orderSystem hF).divisorClass_surjective c
  rw [classDiff_cl, classNorm_cl, map_sub, divisorNorm_smul, sub_self, map_zero]

variable [Finite k]

/-- In a constant extension every class of degree zero of `K` is the norm of a class of degree
zero. -/
theorem exists_classNorm_eq (hex : IsIntegrallyClosedIn k K)
    (hcomp : constantCompositum K k' F = ⊤) (c : (Divisor.degreeClass hK).ker) :
    ∃ d : (Divisor.degreeClass hF).ker, classNorm hK hF d = c := by
  have h : (Divisor.degreeClass hK).ker ≤ (classNorm hK hF).range := by
    refine ClassCharacter.ker_degreeClass_le hK hex (n := Module.finrank k k')
      Module.finrank_pos _ fun P t ht => ?_
    obtain ⟨Q, rfl⟩ := Place.restrict_surjective (k := k) (F := K) hF P
    obtain ⟨s, rfl⟩ := relativeDegree_dvd Q hK hcomp ht
    refine ⟨s • cl hF (WeilDivisor.ofPoint Q), ?_⟩
    rw [map_nsmul, classNorm_cl, divisorNorm_ofPoint, map_nsmul, ← mul_nsmul]
  obtain ⟨d, hd⟩ := h c.2
  refine ⟨⟨d, ?_⟩, hd⟩
  rw [AddMonoidHom.mem_ker, ← degreeClass_classNorm hK hF, hd]
  exact c.2

include hK in
/-- In a cyclic constant extension an invariant class of degree zero is a conorm. -/
theorem exists_conorm_of_classDiff_eq_zero (hex : IsIntegrallyClosedIn k K)
    (hcomp : constantCompositum K k' F = ⊤) {σ : Gal(F/K)} (hσ : ∀ τ, τ ∈ Subgroup.zpowers σ)
    {D : Divisor k F} (hD : Divisor.degree D = 0) (h : classDiff hF σ (cl hF D) = 0) :
    ∃ E : Divisor k K, Divisor.degree E = 0 ∧ cl hF (Divisor.conorm k F E) = cl hF D := by
  have : IsCyclic Gal(F/K) := ⟨σ, hσ⟩
  rw [classDiff_cl] at h
  obtain ⟨u, hu⟩ := (Divisor.divisorClass_eq_zero_iff hF).mp h
  -- the norm of `u` is a constant
  have h0 : Divisor.principal hK (Units.map (Algebra.norm K) u) = 0 := by
    rw [← divisorNorm_principal hK hF, hu, map_sub, divisorNorm_smul, sub_self]
  obtain ⟨c, hc⟩ := (Divisor.principal_eq_zero_iff hK hex _).mp h0
  replace hc : algebraMap k K c = Algebra.norm K (u : F) := hc
  obtain ⟨x, hx⟩ := exists_norm_constant (F := F) hex hcomp c
  have hx0 : algebraMap k' F x ≠ 0 := by
    intro h
    rw [h, Algebra.norm_zero, hc, eq_comm, Algebra.norm_eq_zero_iff] at hx
    exact u.ne_zero hx
  let x' : Fˣ := Units.mk0 _ hx0
  have hx' : Divisor.principal hF x' = 0 := Divisor.principal_eq_zero_of_isAlgebraic hF
    (Algebra.IsAlgebraic.isAlgebraic (R := k) x).algebraMap
  -- so `u` can be scaled to have norm one
  obtain ⟨y, hy⟩ := groupCohomology.exists_div_of_norm_eq_one (g := σ) hσ
    (x := (u : F) / algebraMap k' F x) (by
      rw [div_eq_mul_inv, map_mul, Algebra.norm_inv, hx, hc, mul_inv_cancel₀]
      rw [Ne, Algebra.norm_eq_zero_iff]
      exact u.ne_zero)
  have hy' : u = y / Units.map (σ : F →* F) y * x' := Units.ext (by
    rw [Units.val_mul, Units.val_div_eq_div_val]
    change _ = (y : F) / σ y * algebraMap k' F x
    rw [hy, div_mul_cancel₀ _ hx0])
  -- and `D + div y` is invariant
  have hinv : σ • (D + Divisor.principal hF y) = D + Divisor.principal hF y := by
    rw [hy', Divisor.principal_mul, hx', add_zero, Divisor.principal_div, ← smul_principal hF] at hu
    rw [smul_add, add_comm D]
    exact sub_eq_sub_iff_add_eq_add.mp hu.symm
  obtain ⟨E, hE⟩ := exists_conorm_eq (K := K) hF hcomp (D := D + Divisor.principal hF y) fun τ => by
    have hle : Subgroup.zpowers σ ≤ MulAction.stabilizer Gal(F/K) (D + Divisor.principal hF y) := by
      rw [Subgroup.zpowers_le]
      exact hinv
    exact hle (hσ τ)
  refine ⟨E, ?_, ?_⟩
  · have hdeg := degree_conorm_eq (F := F) hK E
    rw [hE, Divisor.degree_add, hD, Divisor.degree_principal, add_zero, eq_comm] at hdeg
    exact (mul_eq_zero.mp hdeg).resolve_left (Nat.cast_ne_zero.mpr Module.finrank_pos.ne')
  · rw [hE, map_add, (Divisor.divisorClass_eq_zero_iff hF).mpr ⟨y, rfl⟩, add_zero]

/-- In a cyclic constant extension a divisor of degree zero whose norm is principal is linearly
equivalent to `σ E - E` for some divisor `E`. -/
theorem exists_classDiff_eq (hex : IsIntegrallyClosedIn k K)
    (hcomp : constantCompositum K k' F = ⊤) {σ : Gal(F/K)} (hσ : ∀ τ, τ ∈ Subgroup.zpowers σ)
    {D : Divisor k F} (hD : Divisor.degree D = 0) (h : cl hK (divisorNorm k K F D) = 0) :
    ∃ E : Divisor k F, cl hF (σ • E - E) = cl hF D := by
  have := Divisor.finite_ker_degreeClass hK
  have := Divisor.finite_ker_degreeClass hF
  let N : (Divisor.degreeClass hF).ker →+ (Divisor.degreeClass hK).ker :=
    ((classNorm hK hF).comp (AddSubgroup.subtype _)).codRestrict _ fun c => by
      rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, degreeClass_classNorm]
      exact c.2
  let s : (Divisor.degreeClass hF).ker →+ (Divisor.degreeClass hF).ker :=
    ((classDiff hF σ).comp (AddSubgroup.subtype _)).codRestrict _ fun c =>
      degreeClass_classDiff hF σ c
  let j : (Divisor.degreeClass hK).ker → (Divisor.degreeClass hF).ker := fun c =>
    ⟨Divisor.conormClassGroup k F hK hF c, by
      obtain ⟨c, hc⟩ := c
      obtain ⟨E, rfl⟩ := (Place.orderSystem hK).divisorClass_surjective c
      rw [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass] at hc
      rw [AddMonoidHom.mem_ker, Divisor.conormClassGroup_divisorClass,
        Divisor.degreeClass_divisorClass, degree_conorm_eq hK, hc, mul_zero]⟩
  have hker := ker_le_range_of_card s N j
    (fun c => by
      obtain ⟨d, hd⟩ := exists_classNorm_eq hK hF hex hcomp c
      exact ⟨d, Subtype.ext hd⟩)
    (fun c => Subtype.ext (classNorm_classDiff hK hF σ c))
    (fun c hc => by
      obtain ⟨c, hc0⟩ := c
      obtain ⟨E, rfl⟩ := (Place.orderSystem hF).divisorClass_surjective c
      rw [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass] at hc0
      obtain ⟨E', hE', he⟩ := exists_conorm_of_classDiff_eq_zero hK hF hex hcomp hσ hc0
        (congrArg Subtype.val hc)
      refine ⟨⟨cl hK E', ?_⟩, Subtype.ext ?_⟩
      · rw [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass, hE']
      · exact (Divisor.conormClassGroup_divisorClass k F hK hF E').trans he)
  have hmem : (⟨cl hF D, by rw [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass, hD]⟩ :
      (Divisor.degreeClass hF).ker) ∈ N.ker := by
    rw [AddMonoidHom.mem_ker]
    exact Subtype.ext ((classNorm_cl hK hF D).trans h)
  obtain ⟨⟨e, _⟩, he⟩ := hker hmem
  obtain ⟨E, rfl⟩ := (Place.orderSystem hF).divisorClass_surjective e
  exact ⟨E, (classDiff_cl hF σ E).symm.trans (congrArg Subtype.val he)⟩

end Classes

/-- **The norm theorem for constant extensions.** Let `F = K k'` be a cyclic constant extension of
a function field `K` with exact finite field of constants `k`. If `a ∈ Kˣ` has order divisible by
the residue degree `f(P)` at `P ∩ K` for every place `P` of `F`, then `a` is a norm from `F`. -/
theorem exists_norm_eq_of_relativeDegree_dvd [IsGalois K F] [IsCyclic Gal(F/K)] [Finite k]
    (hK : IsFunctionField k K) (hex : IsIntegrallyClosedIn k K)
    (hcomp : constantCompositum K k' F = ⊤) (a : Kˣ)
    (h : ∀ P : Place k F,
      (Place.relativeDegree k K P : ℤ) ∣ (P.restrict k K).ord (a : K)) :
    ∃ z : F, Algebra.norm K z = a := by
  classical
  have hF : IsFunctionField k F := hK.finite_extension
  obtain ⟨σ, hσ⟩ := IsCyclic.exists_generator (α := Gal(F/K))
  obtain ⟨r, hr⟩ := (Place.restrict_surjective (k := k) (F := K) hF).hasRightInverse
  -- the divisor of `a` is the norm of a divisor `D` of degree zero
  let D : Divisor k F := ∑ Q ∈ (Divisor.principal hK a).support,
    (Q.ord (a : K) / Place.relativeDegree k K (r Q)) • WeilDivisor.ofPoint (r Q)
  have hN : divisorNorm k K F D = Divisor.principal hK a := by
    rw [map_sum]
    conv_rhs => rw [← Finsupp.sum_single (Divisor.principal hK a)]
    refine sum_congr rfl fun Q _ => ?_
    have hrQ : (r Q).restrict k K = Q := hr Q
    have hd := h (r Q)
    rw [hrQ] at hd
    rw [map_zsmul, divisorNorm_ofPoint, hrQ, WeilDivisor.single_eq_zsmul_ofPoint,
      ← natCast_zsmul, ← mul_zsmul, Int.ediv_mul_cancel hd]
    exact congrArg (· • WeilDivisor.ofPoint Q) (Divisor.coeff_principal hK a Q).symm
  have hD : Divisor.degree D = 0 := by
    rw [← degree_divisorNorm (K := K), hN, Divisor.degree_principal]
  obtain ⟨E, hE⟩ := exists_classDiff_eq hK hF hex hcomp hσ hD
    ((congrArg (cl hK) hN).trans ((Divisor.divisorClass_eq_zero_iff hK).mpr ⟨a, rfl⟩))
  obtain ⟨z, hz⟩ := (Divisor.divisorClass_eq_zero_iff hF (D := D - (σ • E - E))).mp (by
    rw [map_sub]
    exact sub_eq_zero.mpr hE.symm)
  have ha : Divisor.principal hK a = Divisor.principal hK (Units.map (Algebra.norm K) z) := by
    rw [← divisorNorm_principal hK hF, hz, map_sub, map_sub, divisorNorm_smul, sub_self, sub_zero,
      hN]
  obtain ⟨c, hc⟩ := Divisor.exists_units_algebraMap_mul_of_principal_eq hK hex ha
  obtain ⟨x, hx⟩ := exists_norm_constant (F := F) hex hcomp (c : k)
  exact ⟨algebraMap k' F x * z, by rw [map_mul, hx, hc]; rfl⟩

end SectionConjecture.Standard.HasseNorm
