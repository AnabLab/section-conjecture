import SectionConjecture.Phase2.HorizontalValues
import SectionConjecture.Phase2.NodeAnnulusDivisor
import SectionConjecture.Standard.ValuationUltralimit

/-!
# A uniform bound from horizontal regularity

For the annular unit calculation in §5 of *The p-adic section conjecture*, a
failure of boundedness would give a sequence of valuations. Coarsening their
ultralimit by inverting `α` gives a horizontal pole on the chosen branch.
-/

set_option autoImplicit false

namespace SectionConjecture.Phase2

open Filter Standard.DecompositionFieldLimit

/-- A proper valuation ring containing the constant field restricts to a
place of the curve. Properness is preserved since `Ω F` is integral over `F`. -/
theorem exists_place_of_ne_top {k F : Type} [Field k] [Field F] [Algebra k F] [CharZero k]
    (hF : IsCurveFunctionField k F) {U : ValuationSubring (Ω F)} (hne : U ≠ ⊤)
    (hcU : ∀ c : Kbar k F, (c : Ω F) ∈ U) : ∃ P : Place k F, LiesOver k F U P := by
  have hproper : U.comap (algebraMap F (Ω F)) ≠ ⊤ := by
    intro h
    have hall (a : F) : algebraMap F (Ω F) a ∈ U :=
      show a ∈ U.comap (algebraMap F (Ω F)) from h ▸ trivial
    let j := (algebraMap F (Ω F)).codRestrict U.toSubring hall
    apply hne
    refine top_unique fun G _ ↦ ?_
    exact (LocalSubring.mem_of_isMax_of_isIntegral U.isMax_toLocalSubring
      (IsIntegral.map_of_comp_eq j (RingHom.id _) (RingHom.ext fun _ ↦ rfl)
        (Algebra.IsIntegral.isIntegral (R := F) G)))
  have : WeilCurves.FunctionField.IsFunctionField k F := hF.isFunctionField
  let Q : WeilCurves.FunctionField.Place k F :=
    ⟨U.comap (algebraMap F (Ω F)), hproper, fun c ↦ by
      change algebraMap F (Ω F) (algebraMap k F c) ∈ U
      rw [← IsScalarTower.algebraMap_apply]
      exact hcU (algebraMap k (Kbar k F) c)⟩
  exact ⟨Place.ofWC Q, fun _ ↦ Q.mem_iff_ord_nonneg⟩

/-- A function of value one at every horizontal point of the branch is uniformly bounded
on its open node annulus. This gives the bound used before Laurent approximation in §5
of *The p-adic section conjecture* (6 October 2026), proof of `prop:arbitrary-roots`. -/
theorem bdd_of_branch_regular {k F : Type} [Field k] [Field F] [Algebra k F] [CharZero k]
    (hF : IsCurveFunctionField k F) {W : ValuationSubring (Ω F)} {t z : Ω F}
    {α η : Kbar k F} {ℓ : ℕ} (D : NodeAnnulus.IsCyclicCover W t z α η ℓ) {G : Ω F}
    (hG : ∀ β ζ V, NodeAnnulus.OnBranch W t z α η β ζ V → V.valuation G = 1) :
    NodeAnnulus.Bdd (Kbar k F) (NodeAnnulus.annulus W t z α η) G := by
  let q : Ω F := α
  have hq0 : q ≠ 0 := fun h ↦ D.ne_zero (Subtype.ext h)
  by_contra hn
  have hbad (i : ℕ) : ∃ V ∈ NodeAnnulus.annulus W t z α η,
      1 < V.valuation (q ^ i * G) := by
    have h : ¬ ∀ V ∈ NodeAnnulus.annulus W t z α η,
        V.valuation G ≤ V.valuation (algebraMap (Kbar k F) (Ω F) ((α ^ i)⁻¹)) :=
      fun hb ↦ hn ⟨_, inv_ne_zero (pow_ne_zero _ D.ne_zero), hb⟩
    push Not at h
    obtain ⟨V, hV, hlt⟩ := h
    refine ⟨V, hV, ?_⟩
    change V.valuation ((q ^ i)⁻¹) < V.valuation G at hlt
    rw [map_inv₀] at hlt
    have hp := V.valuation.pos_iff.mpr (pow_ne_zero i hq0)
    simpa only [map_mul, mul_inv_cancel₀ hp.ne'] using mul_lt_mul_of_pos_left hlt hp
  choose Z hZ hgZ using hbad
  have hq_lt (i : ℕ) : (Z i).valuation q < 1 := (hZ i).2.2.1.trans (hZ i).2.2.2.1
  let l := Ultrafilter.of (atTop : Filter ℕ)
  let V := ultralimit l Z
  have hconst (c : Kbar k F) (hc : (c : Ω F) ∈ W) : (c : Ω F) ∈ V :=
    mem_ultralimit.mpr (Eventually.of_forall fun i ↦ ((hZ i).2.1 c).mpr hc)
  have hnot (m : ℕ) : q ^ m * G ∉ V := by
    intro hm
    have hm' := mem_ultralimit.mp (show q ^ m * G ∈ ultralimit l Z from hm)
    have hlarge : ∀ᶠ i in l, m ≤ i := (eventually_ge_atTop m).filter_mono (Ultrafilter.of_le _)
    obtain ⟨i, hi, hmi⟩ := (hm'.and hlarge).exists
    have hle := ((Z i).valuation_le_one_iff _).mpr hi
    have hgt := hgZ i
    rw [map_mul, map_pow] at hle hgt
    exact hgt.not_ge ((mul_le_mul_of_nonneg_right
      (pow_le_pow_right_of_le_one' (hq_lt i).le hmi) zero_le).trans hle)
  let qV : V := ⟨q, hconst α ((W.valuation_le_one_iff _).mp D.lt_one.le)⟩
  have hqV : qV ≠ 0 := fun h ↦ hq0 (congrArg Subtype.val h)
  let A := Localization.subalgebra.ofField (Ω F) (Submonoid.powers qV)
    (powers_le_nonZeroDivisors_of_noZeroDivisors hqV)
  let U := V.ofLE A.toSubring fun x hx ↦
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
  have hVU : V ≤ U := fun x hx ↦ (hU x).mpr ⟨0, by rwa [pow_zero, one_mul]⟩
  have hqInv : q⁻¹ ∉ W := by
    rw [← W.valuation_le_one_iff, map_inv₀, inv_le_one₀ (W.valuation.pos_iff.mpr hq0), not_le]
    exact D.lt_one
  have hcU (c : Kbar k F) : (c : Ω F) ∈ U := by
    obtain ⟨m, hm⟩ := exists_mul_pow_mem_of_isCoatom D.isCoatom hqInv (c : Ω F)
    exact (hU _).mpr ⟨m, hconst (α ^ m * c) hm⟩
  have hnotU : G ∉ U := fun h ↦ by
    obtain ⟨m, hm⟩ := (hU _).mp h
    exact hnot m hm
  have hne : U ≠ ⊤ := by rintro h; exact hnotU (h ▸ trivial)
  obtain ⟨P, hUP⟩ := exists_place_of_ne_top hF hne hcU
  have htU : t ∈ U := hVU (mem_ultralimit.mpr (Eventually.of_forall fun i ↦
    ((Z i).valuation_le_one_iff _).mp (hZ i).2.2.2.1.le))
  have hzU : z ∈ U := hVU (mem_ultralimit.mpr (Eventually.of_forall fun i ↦ by
    have hη := ((Z i).valuation_le_one_iff _).mp (D.valuation_root (Z i) D.root).le
    have hdiff := ((Z i).valuation_le_one_iff _).mp (hZ i).2.2.2.2.le
    simpa only [sub_add_cancel] using add_mem hdiff hη))
  obtain ⟨β, hbU, hresT⟩ := exists_residue_eq_of_liesOver_curve hF hUP ⟨t, htU⟩
  obtain ⟨ζ, hζU, hresZ⟩ := exists_residue_eq_of_liesOver_curve hF hUP ⟨z, hzU⟩
  have htb : U.valuation (t - β) < 1 :=
    (U.valuation_lt_one_iff (⟨t, htU⟩ - ⟨β, hbU⟩)).mp (Ideal.Quotient.eq.mp hresT)
  have hzz : U.valuation (z - ζ) < 1 :=
    (U.valuation_lt_one_iff (⟨z, hzU⟩ - ⟨ζ, hζU⟩)).mp (Ideal.Quotient.eq.mp hresZ)
  have eventually_small (x : Ω F) (hx : U.valuation x < 1) :
      ∀ᶠ i in l, (Z i).valuation x < (Z i).valuation q := by
    rcases eq_or_ne x 0 with rfl | hx0
    · exact Eventually.of_forall fun i ↦ by
        rw [map_zero]
        exact (Z i).valuation.pos_iff.mpr hq0
    have hxUinv : x⁻¹ ∉ U := by
      rw [← U.valuation_le_one_iff, map_inv₀, inv_le_one₀ (U.valuation.pos_iff.mpr hx0), not_le]
      exact hx
    have hxVinv : q * x⁻¹ ∉ V := fun hxV ↦
      hxUinv ((hU _).mpr ⟨1, by simpa only [pow_one] using hxV⟩)
    have hev : ∀ᶠ i in l, q * x⁻¹ ∉ Z i :=
      Ultrafilter.eventually_not.mpr fun h ↦ hxVinv (mem_ultralimit.mpr h)
    exact hev.mono fun i hi ↦ lt_of_not_ge fun h ↦ hi (mul_inv_mem_of_valuation_le h)
  obtain ⟨i, hcloseT, hcloseZ⟩ :=
    ((eventually_small (t - β) htb).and (eventually_small (z - ζ) hzz)).exists
  have htv : (Z i).valuation (β : Ω F) = (Z i).valuation t :=
    (Z i).valuation.map_eq_of_sub_lt (by
      rw [(Z i).valuation.map_sub_swap]
      exact hcloseT.trans (hZ i).2.2.1)
  have hαβ : W.valuation (α : Ω F) < W.valuation (β : Ω F) :=
    ((hZ i).2.1.isEquiv.lt_iff_lt (x := α) (y := β)).mp
      (htv ▸ (hZ i).2.2.1)
  have hβ : W.valuation (β : Ω F) < 1 := by
    rw [← W.valuation.map_one]
    apply ((hZ i).2.1.isEquiv.lt_iff_lt (x := β) (y := (1 : Kbar k F))).mp
    change (Z i).valuation (β : Ω F) < (Z i).valuation 1
    rw [htv, map_one]
    exact (hZ i).2.2.2.1
  have hζη : W.valuation ((ζ : Ω F) - η) < 1 := by
    rw [← W.valuation.map_one]
    apply ((hZ i).2.1.isEquiv.lt_iff_lt (x := ζ - η) (y := (1 : Kbar k F))).mp
    change (Z i).valuation ((ζ : Ω F) - η) < (Z i).valuation 1
    rw [map_one, show (ζ : Ω F) - η = (z - η) - (z - ζ) by ring]
    exact (Z i).valuation.map_sub_lt (hZ i).2.2.2.2 (hcloseZ.trans (hq_lt i))
  exact hnotU ((U.valuation_le_one_iff G).mp
    (hG β ζ U ⟨isCoatom_of_liesOver hF hUP, hcU, htb, hzz, hαβ, hβ, hζη⟩).le)

end SectionConjecture.Phase2
