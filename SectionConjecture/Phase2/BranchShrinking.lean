import SectionConjecture.Phase2.BranchContraction
import SectionConjecture.Phase2.BranchDisks
import SectionConjecture.Phase2.DecompositionDensity
import SectionConjecture.Phase2.HorizontalValues
import SectionConjecture.Phase2.Patching.SupCompletion
import SectionConjecture.Phase2.SpectralCollar
import SectionConjecture.Standard.ValuationUltralimit

/-!
# Shrinking a disk around a single geometric zero

For §3, `lem:local-normal-form` of *The p-adic section conjecture*, first shrink
simultaneously around all zeros by a valuation argument. The selector then lets
us use this bound at just one zero. The same depth works for all the seminorms
of a closed collar, including those with a kernel.
-/

set_option autoImplicit false

namespace SectionConjecture.Phase2

open Filter Polynomial

open Standard.DecompositionFieldLimit in

/-- The uniform disk shrinking in §3 (`lem:local-normal-form`) of *The p-adic section
conjecture*. A function small at every horizontal zero of the parameter becomes uniformly
small at every specified finite depth after shrinking the disk. -/
theorem exists_deep_valuation_bound {k F : Type} [Field k] [Field F] [Algebra k F]
    [CharZero k] (hF : IsCurveFunctionField k F) {p : ℕ} {W : ValuationSubring (Ω F)}
    (hp : (p : Ω F)⁻¹ ∉ W) (hr : IsCoatom W) {t : F} (ht : t ≠ 0) (y : Ω F)
    (hy : ∀ (P : Place k F) (V : ValuationSubring (Ω F)), LiesOver k F V P →
      V.valuation (algebraMap F (Ω F) t) < 1 → V.valuation y < 1) (n : ℕ) :
    ∃ M : ℕ, ∀ V : ValuationSubring (Ω F),
      (∀ c : Kbar k F, (c : Ω F) ∈ V ↔ (c : Ω F) ∈ W) →
      V.valuation (algebraMap F (Ω F) t) ≤ V.valuation (p : Ω F) ^ M →
      V.valuation y ≤ V.valuation (p : Ω F) ^ n := by
  by_contra! hbad
  choose Z hZ htZ hyZ using hbad
  let q : Ω F := p
  let s := algebraMap F (Ω F) t
  have hq0 : q ≠ 0 := by
    intro h
    apply hp
    change q⁻¹ ∈ W
    rw [h, inv_zero]
    exact W.zero_mem
  have hs0 : s ≠ 0 := (_root_.map_ne_zero _).mpr ht
  have hy0 : y ≠ 0 := by
    rintro rfl
    have h := hyZ 0
    rw [map_zero] at h
    exact (not_lt_of_ge zero_le) h
  have hpZ (i : ℕ) : (Z i).valuation q < 1 := by
    by_contra! hle
    apply hp ((hZ i ((p : Kbar k F)⁻¹)).mp ?_)
    change q⁻¹ ∈ Z i
    rw [← (Z i).valuation_le_one_iff, map_inv₀]
    exact inv_le_one_of_one_le₀ hle
  let l := Ultrafilter.of (atTop : Filter ℕ)
  let V := ultralimit l Z
  have hconst (c : Kbar k F) (hc : (c : Ω F) ∈ W) : (c : Ω F) ∈ V :=
    mem_ultralimit.mpr (Eventually.of_forall fun i => (hZ i c).mpr hc)
  have hnot (m : ℕ) : q ^ m * s⁻¹ ∉ V := by
    intro hm
    have hm' := mem_ultralimit.mp (show q ^ m * s⁻¹ ∈ ultralimit l Z from hm)
    have hlarge : ∀ᶠ i in l, m < i := (eventually_gt_atTop m).filter_mono (Ultrafilter.of_le _)
    obtain ⟨i, hi, hmi⟩ := (hm'.and hlarge).exists
    have hle := valuation_le_of_mul_inv_mem hs0 hi
    rw [map_pow] at hle
    have hlt : (Z i).valuation s < (Z i).valuation q ^ m :=
      (htZ i).trans_lt (pow_lt_pow_right_of_lt_one₀ ((Z i).valuation.pos_iff.mpr hq0) (hpZ i) hmi)
    exact hlt.not_ge hle
  have hyV : q ^ n * y⁻¹ ∈ V := mem_ultralimit.mpr (Eventually.of_forall fun i => by
    apply mul_inv_mem_of_valuation_le
    rw [map_pow]
    exact (hyZ i).le)
  let qV : V := ⟨q, natCast_mem V.toSubring p⟩
  have hqV : qV ≠ 0 := fun h => hq0 (congrArg Subtype.val h)
  let A := Localization.subalgebra.ofField (Ω F) (Submonoid.powers qV)
    (powers_le_nonZeroDivisors_of_noZeroDivisors hqV)
  let U := V.ofLE A.toSubring fun x hx =>
    Subalgebra.mem_toSubring.mpr (Subalgebra.algebraMap_mem A (⟨x, hx⟩ : V))
  have hU (x : Ω F) : x ∈ U ↔ ∃ m : ℕ, q ^ m * x ∈ V := by
    change (∃ (a b : V) (_ : b ∈ Submonoid.powers qV), x = (a : Ω F) * (b : Ω F)⁻¹) ↔ _
    constructor
    · rintro ⟨a, _, ⟨m, rfl⟩, rfl⟩
      refine ⟨m, ?_⟩
      change q ^ m * ((a : Ω F) * (q ^ m)⁻¹) ∈ V
      rw [mul_left_comm, mul_inv_cancel₀ (pow_ne_zero _ hq0), mul_one]
      exact a.property
    · rintro ⟨m, hm⟩
      refine ⟨⟨q ^ m * x, hm⟩, qV ^ m, ⟨m, rfl⟩, ?_⟩
      change x = (q ^ m * x) * (q ^ m)⁻¹
      rw [mul_comm (q ^ m) x, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hq0), mul_one]
  have hcU (c : Kbar k F) : (c : Ω F) ∈ U := by
    obtain ⟨m, hm⟩ := exists_mul_pow_mem_of_isCoatom hr hp (c : Ω F)
    exact (hU _).mpr ⟨m, hconst ((p : Kbar k F) ^ m * c) hm⟩
  have hsU : s⁻¹ ∉ U := fun h => by
    obtain ⟨m, hm⟩ := (hU _).mp h
    exact hnot m hm
  have hproper : U.comap (algebraMap F (Ω F)) ≠ ⊤ := by
    intro h
    apply hsU
    have hinv : t⁻¹ ∈ U.comap (algebraMap F (Ω F)) := h ▸ trivial
    change algebraMap F (Ω F) t⁻¹ ∈ U at hinv
    rwa [map_inv₀] at hinv
  have : WeilCurves.FunctionField.IsFunctionField k F := hF.isFunctionField
  let Q : WeilCurves.FunctionField.Place k F :=
    ⟨U.comap (algebraMap F (Ω F)), hproper, fun z => by
      change algebraMap F (Ω F) (algebraMap k F z) ∈ U
      rw [← IsScalarTower.algebraMap_apply]
      exact hcU (algebraMap k (Kbar k F) z)⟩
  have hslt : U.valuation s < 1 := by
    rw [← U.valuation_le_one_iff, map_inv₀, inv_le_one₀ (U.valuation.pos_iff.mpr hs0), not_le] at hsU
    exact hsU
  have hylt := hy (Place.ofWC Q) U (fun _ => Q.mem_iff_ord_nonneg) hslt
  have hyle := (U.valuation_le_one_iff y⁻¹).mpr ((hU _).mpr ⟨n, hyV⟩)
  rw [map_inv₀, inv_le_one₀ (U.valuation.pos_iff.mpr hy0)] at hyle
  exact hylt.not_ge hyle

open _root_.ValuationSubring

variable {k F : Type} [Field k] [Field F] [Algebra k F]

local notation "K₀" => IntermediateField.adjoin F (Kbar k F : Set (Ω F))
local notation "B₀" => (⊥ : IntermediateField K₀ (Ω F))

attribute [local instance] constantsAlgebra isScalarTower_constants in
/-- In §3 of *The p-adic section conjecture* (6 October 2026), `lem:local-normal-form`,
a function vanishing at the chosen zero becomes small at every horizontal zero of
the parameter after multiplication by a sufficiently high power of `1 - u`. Only
the finitely many restrictions to the geometric function field enter the bound. -/
theorem exists_branch_product [CharZero k] (hF : IsCurveFunctionField k F)
    {P : Place k F} {t : F} (ht : P.ord t = 1) {V : ValuationSubring (Ω F)}
    (u : collarRing B₀ (algebraMap F K₀ t)) (hu : V.valuation (u : Ω F) < 1)
    (hsep : ∀ (P' : Place k F) (V' : ValuationSubring (Ω F)), LiesOver k F V' P' →
      V'.valuation ((algebraMap F K₀ t : K₀) : Ω F) < 1 →
      V'.comap (algebraMap K₀ (Ω F)) ≠ V.comap (algebraMap K₀ (Ω F)) →
      V'.valuation ((u : Ω F) - 1) < 1)
    (x : collarRing B₀ (algebraMap F K₀ t)) (hx : V.valuation (x : Ω F) < 1) :
    ∃ m : ℕ, ∀ (P' : Place k F) (V' : ValuationSubring (Ω F)), LiesOver k F V' P' →
      V'.valuation ((algebraMap F K₀ t : K₀) : Ω F) < 1 →
      V'.valuation ((x : Ω F) * (1 - (u : Ω F)) ^ m) < 1 := by
  classical
  by_cases hx0 : (x : Ω F) = 0
  · exact ⟨0, fun _ _ _ _ => by simp [hx0]⟩
  let T := algebraMap F K₀ t
  let g := algebraMap K₀ (Ω F)
  have := (isCurveFunctionField_adjoin hF).isFunctionField
  have hT0 : T ≠ 0 := by
    apply (_root_.map_ne_zero _).mpr
    rintro rfl
    rw [P.ord_zero] at ht
    exact zero_ne_one ht
  have hnonunit (W : ValuationSubring (Ω F)) (a : K₀) :
      a ∈ (W.comap g).nonunits ↔ W.valuation (g a) < 1 := by
    rw [ValuationSubring.mem_nonunits_iff_or, ← W.mem_nonunits_iff,
      ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_comap, ← map_inv₀,
      map_eq_zero_iff g g.injective]
  obtain ⟨a, ha⟩ : ∃ a : K₀, g a = (x : Ω F) := IntermediateField.mem_bot.mp x.property.1
  obtain ⟨b, hb⟩ : ∃ b : K₀, g b = (u : Ω F) := IntermediateField.mem_bot.mp u.property.1
  have hprod (m : ℕ) : g (a * (1 - b) ^ m) = (x : Ω F) * (1 - (u : Ω F)) ^ m := by
    rw [map_mul, map_pow, map_sub, map_one, ha, hb]
  have hsame (W : ValuationSubring (Ω F)) (h : W.comap g = V.comap g) :
      W.valuation (1 - (u : Ω F)) = 1 := by
    apply W.valuation.map_one_sub_of_lt
    rw [← hb, ← hnonunit, h, hnonunit, hb]
    exact hu
  have hlocal (P' : Place k F) (W : ValuationSubring (Ω F)) (hW : LiesOver k F W P')
      (hT : W.valuation (g T) < 1) :
      ∃ m : ℕ, W.valuation ((x : Ω F) * (1 - (u : Ω F)) ^ m) < 1 := by
    by_cases h : W.comap g = V.comap g
    · refine ⟨0, ?_⟩
      rw [pow_zero, mul_one, ← ha, ← hnonunit, h, hnonunit, ha]
      exact hx
    · have hlt : W.valuation (1 - (u : Ω F)) < 1 := by
        rw [W.valuation.map_sub_swap]
        exact hsep P' W hW hT h
      obtain ⟨m, hm⟩ := exists_pow_lt_valuation_of_isCoatom (isCoatom_of_liesOver hF hW)
        hlt (inv_ne_zero hx0)
      rw [map_inv₀] at hm
      refine ⟨m, ?_⟩
      rw [map_mul, map_pow, ← inv_inv (W.valuation (x : Ω F))]
      exact (inv_mul_lt_one₀ (inv_pos.mpr (W.valuation.pos_iff.mpr hx0))).mpr hm
  let Z := {Q : WeilCurves.FunctionField.Place (Kbar k F) K₀ // T ∈ Q.val.nonunits}
  have : Finite Z :=
    (WeilCurves.FunctionField.Place.finite_setOf_ord_pos (k := Kbar k F) T).subset
      (fun Q hQ => Q.ord_pos_iff.mpr ⟨hT0, hQ⟩)
  have hbound (Q : Z) : ∃ m : ℕ, ∀ (P' : Place k F) (W : ValuationSubring (Ω F)),
      LiesOver k F W P' → W.valuation (g T) < 1 → W.comap g = Q.val.val →
      W.valuation ((x : Ω F) * (1 - (u : Ω F)) ^ m) < 1 := by
    by_cases h : ∃ (P' : Place k F) (W : ValuationSubring (Ω F)),
        LiesOver k F W P' ∧ W.valuation (g T) < 1 ∧ W.comap g = Q.val.val
    · obtain ⟨P₁, W₁, hW₁, hT₁, hQ₁⟩ := h
      obtain ⟨m, hm⟩ := hlocal P₁ W₁ hW₁ hT₁
      refine ⟨m, fun _ W _ _ hQ => ?_⟩
      rw [← hprod, ← hnonunit, hQ, ← hQ₁, hnonunit, hprod]
      exact hm
    · exact ⟨0, fun P' W hW hT hQ => (h ⟨P', W, hW, hT, hQ⟩).elim⟩
  choose m hm using hbound
  obtain ⟨M, hM⟩ := Finite.exists_le m
  refine ⟨M, fun P' W hW hT => ?_⟩
  obtain ⟨Q, hQ⟩ := exists_place_of_liesOver (L := K₀) hW
  let z : Z := ⟨Q, hQ ▸ (hnonunit W T).mpr hT⟩
  have hsmall := hm z P' W hW hT hQ
  have hle : W.valuation (1 - (u : Ω F)) ≤ 1 := by
    by_cases h : W.comap g = V.comap g
    · exact (hsame W h).le
    · rw [W.valuation.map_sub_swap]
      exact (hsep P' W hW hT h).le
  rw [map_mul, map_pow] at hsmall ⊢
  exact (mul_le_mul_right (pow_le_pow_right_of_le_one' hle (hM z)) _).trans_lt hsmall

/-- A function vanishing at the selected geometric point becomes uniformly small on
its deep collars (§3, `lem:local-normal-form` of *The p-adic section conjecture*).
A power of `1 - u` removes the other branches from the valuation test and has
absolute value one on the selected collar. -/
theorem eventually_small_on_branch [CharZero k] (hF : IsCurveFunctionField k F)
    {p : ℕ} [Fact p.Prime] {W : ValuationSubring (Ω F)} (hp : (p : Ω F)⁻¹ ∉ W)
    (hr : IsCoatom W)
    {P : Place k F} {t : F} (ht : P.ord t = 1)
    {V : ValuationSubring (Ω F)}
    (u : collarRing B₀ (algebraMap F K₀ t)) (hu : V.valuation (u : Ω F) < 1)
    (hsep : ∀ (P' : Place k F) (V' : ValuationSubring (Ω F)), LiesOver k F V' P' →
      V'.valuation ((algebraMap F K₀ t : K₀) : Ω F) < 1 →
      V'.comap (algebraMap K₀ (Ω F)) ≠ V.comap (algebraMap K₀ (Ω F)) →
      V'.valuation ((u : Ω F) - 1) < 1)
    (x : collarRing B₀ (algebraMap F K₀ t)) (hx : V.valuation (x : Ω F) < 1)
    {δ : ℝ} (hδ : 0 < δ) :
    let T := algebraMap F K₀ t
    ∀ᶠ M : ℕ in atTop, ∀ (hT : T ≠ 0) (r a b : ℕ), 0 < r → r * M ≤ a →
      ∀ φ : MulRingSeminorm (collarRing B₀ T), IsCollarPoint p W B₀ T hT r a b φ →
        φ u ≤ 1 / (p : ℝ) → φ x ≤ δ := by
  let T := algebraMap F K₀ t
  have htK : (T : Ω F) ∉ Kbar k F := algebraMap_notMem_Kbar_of_ord_eq_one hF ht
  have ht0 : t ≠ 0 := by
    rintro rfl
    exact htK (by simp [T])
  have hp1 : 1 / (p : ℝ) < 1 := by
    rw [one_div]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hδ hp1
  obtain ⟨m, hm⟩ := exists_branch_product hF ht u hu hsep x hx
  let y := x * (1 - u) ^ m
  obtain ⟨N, hN⟩ := exists_deep_valuation_bound hF hp hr ht0 (y : Ω F) hm n
  filter_upwards [eventually_ge_atTop N] with M hM hT r a b hr0 ha φ hφ huφ
  have hy : φ y ≤ (1 / (p : ℝ)) ^ n := by
    refine collarPoint_le_of_valuation_bounds hF hp hr hT htK hr0 y n ?_ φ hφ
    intro Z _ hc _ hz
    refine hN Z hc ?_
    apply le_of_pow_le_pow_left₀ hr0.ne' zero_le
    rw [← pow_mul, mul_comm N]
    exact hz.trans (pow_le_pow_of_le_one zero_le
      ((Z.valuation_le_one_iff _).mpr (natCast_mem Z.toSubring p))
      ((Nat.mul_le_mul_left r hM).trans ha))
  have hunit : φ (1 - u) = 1 := by
    rw [sub_eq_add_neg, hφ.1.add_eq_left_of_lt (map_neg_eq_map φ) (by
      rw [map_one, map_neg_eq_map]
      exact huφ.trans_lt hp1), map_one]
  unfold y at hy
  rw [map_mul, map_pow, hunit, one_pow, mul_one] at hy
  exact hy.trans hn.le

/-- Lift the chosen simple root on a single branch disk (§3, `lem:local-normal-form`
of *The p-adic section conjecture*). The polynomial `D` records a further open
neighbourhood of the root. All the coefficients that must be small come from
one finite list, independent of the collar and its completion. -/
theorem exists_simple_root_on_branch [CharZero k] (hF : IsCurveFunctionField k F)
    {p : ℕ} [Fact p.Prime] {W : ValuationSubring (Ω F)} (hp : (p : Ω F)⁻¹ ∉ W)
    (hr : IsCoatom W)
    {P : Place k F} {t : F} (ht : P.ord t = 1)
    {V : ValuationSubring (Ω F)}
    (u : collarRing B₀ (algebraMap F K₀ t)) (hu : V.valuation (u : Ω F) < 1)
    (hsep : ∀ (P' : Place k F) (V' : ValuationSubring (Ω F)), LiesOver k F V' P' →
      V'.valuation ((algebraMap F K₀ t : K₀) : Ω F) < 1 →
      V'.comap (algebraMap K₀ (Ω F)) ≠ V.comap (algebraMap K₀ (Ω F)) →
      V'.valuation ((u : Ω F) - 1) < 1)
    {S K : Type} [CommRing S] [CommRing K]
    (j : S →+* collarRing B₀ (algebraMap F K₀ t)) (g : S →+* K)
    (hg : ∀ x : S, g x = 0 → V.valuation (j x : Ω F) < 1)
    (G D : S[X]) (h₀ : g (G.coeff 0) = 0) (h₁ : g (G.coeff 1) = 1)
    (hD : g (D.coeff 0) = 1) :
    let T := algebraMap F K₀ t
    ∃ M : ℕ, ∀ (hT : T ≠ 0) (r a b : ℕ), 0 < r → r * M ≤ a →
      ∀ (A : Type) [NormedCommRing A] [CompleteSpace A] (f : collarRing B₀ T →+* A),
        Standard.IsSupCompletion {φ | IsCollarPoint p W B₀ T hT r a b φ ∧
          φ u ≤ 1 / (p : ℝ)} f →
        ∃ w : A, G.eval₂ (f.comp j) w = 0 ∧ IsUnit (D.eval₂ (f.comp j) w) := by
  obtain ⟨U, Q, hU, hQ, hroot⟩ := exists_simple_root_contraction g G D h₀ h₁ hD
  obtain ⟨δ, hδ, hfix⟩ := exists_fixed_root U Q
  let T := algebraMap F K₀ t
  have small (L : S[X]) (hL : L.map g = 0) :
      ∀ᶠ M : ℕ in atTop, ∀ i ∈ L.support, ∀ (hT : T ≠ 0) (r a b : ℕ), 0 < r → r * M ≤ a →
        ∀ φ : MulRingSeminorm (collarRing B₀ T), IsCollarPoint p W B₀ T hT r a b φ →
          φ u ≤ 1 / (p : ℝ) → φ (j (L.coeff i)) ≤ δ := by
    refine (eventually_all_finset L.support).mpr fun i _ ↦
      eventually_small_on_branch hF hp hr ht u hu hsep _ (hg _ ?_) hδ
    rw [← coeff_map, hL, coeff_zero]
  obtain ⟨M, hM, hM'⟩ := ((small U hU).and (small Q hQ)).exists
  refine ⟨M, fun hT r a b hr0 ha A _ _ f hf ↦ ?_⟩
  obtain ⟨z, hz, hz'⟩ := hfix (f.comp j)
    (fun i hi ↦ hf.norm_le hδ.le fun φ hφ ↦ hM i hi hT r a b hr0 ha φ hφ.1 hφ.2)
    (fun i hi ↦ hf.norm_le hδ.le fun φ hφ ↦ hM' i hi hT r a b hr0 ha φ hφ.1 hφ.2)
  exact hroot _ z hz hz'

end SectionConjecture.Phase2
