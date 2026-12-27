import SectionConjecture.Foundations.FundamentalInequality
import TauCeti.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.Adjoin.FG
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.DiscreteValuationRing.TFAE

/-!
# The Gauss valuation, and valuation rings over a discrete valuation ring

**Valuation rings over a discrete valuation ring.** Let `L / F` be a finite extension, `V` a
discrete valuation ring of `F` and `w` a valuation subring of `L` lying over `V`. Then `w` is a
discrete valuation ring (`FundamentalInequality.isDiscreteValuationRing_of_comap_eq`). This goes
through Krull–Akizuki: the integral closure `B` of `V` in `L` is a Dedekind domain
(`TauCeti.integralClosure.isDedekindDomain`, with no separability), and `w` is the localization of
`B` at the maximal ideal `𝔪_w ∩ B`, since every element of `w` is a quotient of elements of `B` by
a unit of `w` (`FundamentalInequality.exists_mul_eq`).

**The Gauss valuation.** Let `O` be a valuation subring of a field `K`, `F / K` a field extension,
`v` a valuation subring of `F` lying over `O` (`v ∩ K = O`), and `f ∈ v` an element whose residue
`f̄ ∈ κ(v)` is transcendental over `κ(O)`.

* `GaussValuation.valuation_aeval_eq_one`: for `g ∈ O[X]` with nonzero reduction, `g(f)` is a unit
  of `v`. So on `K[f]`, `v` is the Gauss valuation `v(Σ aᵢ fⁱ) = max v(aᵢ)`.
* `GaussValuation.transcendental_of_transcendental_residue`: `f` is transcendental over `K`.
* `GaussValuation.isLocalization_adjoinMap`: `v ∩ K(f)` is the localization of `O[f]` at the prime
  `𝔪_v ∩ O[f]`.
* `GaussValuation.isDiscreteValuationRing_comap_adjoin`: if `O` is a discrete valuation ring, so is
  `v ∩ K(f)`.
* `GaussValuation.mem_of_isIntegral_adjoin`, `GaussValuation.exists_mul_eq_of_mem`: let `A` be the
  integral closure of `O[f]` in `F`. Then `A ⊆ v`, and if `F / K(f)` is algebraic, every `x ∈ v`
  is `a / s` with `a, s ∈ A` and `s` a unit of `v`.
* `GaussValuation.isDiscreteValuationRing_of_transcendental_residue`: if `O` is a discrete
  valuation ring and `F / K(f)` is finite, then `v` is a discrete valuation ring.

References: A. J. Engler, A. Prestel, *Valued Fields*, Springer, 2005, Corollary 2.2.2 (the Gauss
valuation); H. Matsumura, *Commutative Ring Theory*, Cambridge, 1986, Theorem 11.7
(Krull–Akizuki); J.-P. Serre, *Local Fields*, Springer GTM 67, 1979, I, §4.

Searched Mathlib, TauCeti and openai/math: none has the Gauss valuation of `K(f)` in this form, or
the discreteness of the extension of a discrete valuation ring to a finite extension for arbitrary
valuation subrings. Mathlib's `Polynomial.gaussNorm` and TauCeti's Gauss points of the disc are
norms on polynomial and restricted power series rings, not valuation subrings of a field.
-/

noncomputable section

open Polynomial IsLocalRing IntermediateField

namespace SectionConjecture

/-! ### Valuation rings over a discrete valuation ring -/

namespace FundamentalInequality

variable {F L : Type*} [Field F] [Field L] [Algebra F L]

/-- An element `c` of `w ∩ F` lies in the maximal ideal of `w ∩ F` exactly when `w(c) < 1`. -/
theorem mem_maximalIdeal_comap_iff {w : ValuationSubring L} (c : w.comap (algebraMap F L)) :
    c ∈ maximalIdeal (w.comap (algebraMap F L)) ↔ w.valuation (algebraMap F L c) < 1 := by
  rw [← ValuationSubring.coe_mem_nonunits_iff, mem_nonunits_comap,
    ValuationSubring.mem_nonunits_iff]

/-- **A valuation ring lying over a discrete valuation ring, in a finite extension, is a discrete
valuation ring.** Let `V` be a discrete valuation ring of `F`, `L / F` finite and `w` a valuation
subring of `L` over `V`. The integral closure `B` of `V` in `L` is a Dedekind domain by
Krull–Akizuki (H. Matsumura, *Commutative Ring Theory*, Cambridge, 1986, Theorem 11.7), with no
separability (`TauCeti.integralClosure.isDedekindDomain`). And `w` is its localization at the
nonzero prime `𝔪_w ∩ B`, since every element of `w` is a quotient of elements of `B` by a unit of
`w` (`exists_mul_eq`). -/
theorem isDiscreteValuationRing_of_comap_eq [FiniteDimensional F L] {V : ValuationSubring F}
    [IsDiscreteValuationRing V] {w : ValuationSubring L} (hw : w.comap (algebraMap F L) = V) :
    IsDiscreteValuationRing w := by
  let : Algebra V L := ((algebraMap F L).comp (algebraMap V F)).toAlgebra
  have : IsScalarTower V F L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.IsAlgebraic F L := Algebra.IsAlgebraic.of_finite F L
  have : IsDedekindDomain (integralClosure V L) := TauCeti.integralClosure.isDedekindDomain V F L
  let : Algebra (integralClosure V L) w := (closureMap hw).toAlgebra
  have : (closureIdeal hw).IsPrime := (isMaximal_closureIdeal hw).isPrime
  have : IsLocalization.AtPrime w (closureIdeal hw) := by
    refine (isLocalization_iff _ _).mpr ⟨fun m ↦ notMem_maximalIdeal.mp m.2, fun x ↦ ?_,
      fun {x y} h ↦ ⟨1, ?_⟩⟩
    · obtain ⟨s, b, hs, hb, hvs, hxs⟩ := exists_mul_eq hw x.2
      have hs' : (⟨s, hs⟩ : integralClosure V L) ∉ closureIdeal hw := by
        rw [mem_closureIdeal, ValuationSubring.mem_nonunits_iff, hvs]
        exact lt_irrefl _
      exact ⟨⟨⟨b, hb⟩, ⟨⟨s, hs⟩, hs'⟩⟩, Subtype.ext hxs⟩
    · have hxy : x = y := Subtype.ext (congrArg (fun z : w ↦ (z : L)) h)
      rw [hxy]
  -- `𝔪_w ∩ B` contains the image of a uniformizer of `V`
  refine IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (integralClosure V L)
    (P := closureIdeal hw) (fun hbot ↦ ?_) w
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible V
  have hmem : algebraMap V (integralClosure V L) π ∈ closureIdeal hw := by
    rw [mem_closureIdeal]
    exact algebraMap_mem_nonunits hw ((mem_maximalIdeal π).mpr hπ.not_isUnit)
  rw [hbot, Ideal.mem_bot] at hmem
  have h0 := congrArg (fun z : integralClosure V L ↦ (z : L)) hmem
  simp only [ZeroMemClass.coe_zero] at h0
  change algebraMap F L (π : F) = 0 at h0
  rw [map_eq_zero_iff _ (algebraMap F L).injective] at h0
  exact hπ.ne_zero (Subtype.ext h0)

end FundamentalInequality

namespace GaussValuation

open FundamentalInequality

variable {K F : Type*} [Field K] [Field F] [Algebra K F] {O : ValuationSubring K}
  {v : ValuationSubring F}

/-! ### The Gauss valuation -/

section Gauss

/-- A polynomial over a local ring with a coefficient `1` has nonzero reduction. -/
theorem map_residue_ne_zero {g : O[X]} {i : ℕ} (hi : g.coeff i = 1) : g.map (residue O) ≠ 0 :=
  fun h0 ↦ by
    have h1 := congrArg (coeff · i) h0
    simp only [coeff_map, hi, map_one, coeff_zero] at h1
    exact one_ne_zero h1

variable [Algebra O F] [IsScalarTower O K F]

/-- **The Gauss valuation.** Let `v` lie over `O`, and let `f ∈ v` have residue transcendental
over `κ(O)`. For `g ∈ O[X]` with nonzero reduction, `g(f)` is a unit of `v`: its residue is
`ḡ(f̄) ≠ 0`. -/
theorem valuation_aeval_eq_one (hv : v.comap (algebraMap K F) = O) {f : F} (hfv : f ∈ v)
    (hf : letI := residueAlgebra hv
      Transcendental (ResidueField O) (residue v ⟨f, hfv⟩))
    {g : O[X]} (hg : g.map (residue O) ≠ 0) : v.valuation (aeval f g) = 1 := by
  let := residueAlgebra hv
  have hcoe : aeval f g = ((g.eval₂ (toMap hv) ⟨f, hfv⟩ : v) : F) := by
    have h := hom_eval₂ g (toMap hv) v.subtype ⟨f, hfv⟩
    rw [ValuationSubring.coe_subtype] at h
    rw [h, aeval_def, IsScalarTower.algebraMap_eq O K F]
    rfl
  have hu : IsUnit (g.eval₂ (toMap hv) ⟨f, hfv⟩) := by
    by_contra h
    have h0 : residue v (g.eval₂ (toMap hv) ⟨f, hfv⟩) = 0 :=
      (residue_eq_zero_iff _).mpr ((mem_maximalIdeal _).mpr h)
    have hcomp : (residue v).comp (toMap hv) =
        (algebraMap (ResidueField O) (ResidueField v)).comp (residue O) :=
      RingHom.ext fun a ↦ (residueAlgebra_algebraMap_residue hv a).symm
    rw [hom_eval₂, hcomp, ← eval₂_map, ← aeval_def] at h0
    exact hf ⟨_, hg, h0⟩
  rw [hcoe]
  exact (v.valuation_eq_one_iff _).mp hu

/-- **`f` is transcendental over `K`.** Scale an algebraic relation so that its coefficients lie
in `O`, one of them `1` (`exists_normalize`); by `valuation_aeval_eq_one` its value at `f` is a unit
of `v`, not `0`. -/
theorem transcendental_of_transcendental_residue (hv : v.comap (algebraMap K F) = O) {f : F}
    (hfv : f ∈ v)
    (hf : letI := residueAlgebra hv
      Transcendental (ResidueField O) (residue v ⟨f, hfv⟩)) :
    Transcendental K f := by
  rintro ⟨p, hp, hpf⟩
  obtain ⟨c, hc, g, ⟨i, hi⟩, rfl⟩ := exists_normalize (V := O) hp
  have h1 := valuation_aeval_eq_one hv hfv hf (map_residue_ne_zero hi)
  rw [map_mul, aeval_C, aeval_map_algebraMap] at hpf
  rw [(mul_eq_zero.mp hpf).resolve_left ((_root_.map_ne_zero _).mpr hc), map_zero] at h1
  exact zero_ne_one h1

/-- **Elements of `v ∩ K(f)` are fractions** `p(f) / q(f)` with `p, q ∈ O[X]` and `q` of nonzero
reduction, so that `q(f)` is a unit of `v` (`valuation_aeval_eq_one`). Write the element as
`a r(f) / (b s(f))` with `a, b ∈ K` and `r, s ∈ O[X]` having a coefficient `1`; then
`v(a / b) ≤ 1`, so `a / b ∈ O`. -/
theorem exists_mul_aeval_eq (hv : v.comap (algebraMap K F) = O) {f : F} (hfv : f ∈ v)
    (hf : letI := residueAlgebra hv
      Transcendental (ResidueField O) (residue v ⟨f, hfv⟩))
    {c : F} (hc : c ∈ K⟮f⟯) (hcv : c ∈ v) :
    ∃ p q : O[X], q.map (residue O) ≠ 0 ∧ c * aeval f q = aeval f p := by
  have h1 : (1 : O[X]).map (residue O) ≠ 0 := by
    rw [Polynomial.map_one]
    exact one_ne_zero
  obtain ⟨r, s, rfl⟩ := (mem_adjoin_simple_iff K c).mp hc
  by_cases hr : r = 0
  · exact ⟨0, 1, h1, by simp [hr]⟩
  by_cases hs : aeval f s = 0
  · exact ⟨0, 1, h1, by simp [hs]⟩
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact hs (map_zero _)
  obtain ⟨a, -, r', ⟨i, hi⟩, rfl⟩ := exists_normalize (V := O) hr
  obtain ⟨b, -, s', ⟨j, hj⟩, rfl⟩ := exists_normalize (V := O) hs0
  have hr' := valuation_aeval_eq_one hv hfv hf (map_residue_ne_zero hi)
  have hs' := valuation_aeval_eq_one hv hfv hf (map_residue_ne_zero hj)
  simp only [map_mul, aeval_C, aeval_map_algebraMap] at hcv hs ⊢
  have hs'0 : aeval f s' ≠ 0 := right_ne_zero_of_mul hs
  have hb0 : algebraMap K F b ≠ 0 := left_ne_zero_of_mul hs
  have hab : a / b ∈ O := by
    rw [← hv, ValuationSubring.mem_comap, ← v.valuation_le_one_iff]
    have h := (v.valuation_le_one_iff _).mpr hcv
    rw [map_div₀, map_mul, map_mul, hr', hs', mul_one, mul_one, ← map_div₀] at h
    rwa [map_div₀]
  refine ⟨C ⟨a / b, hab⟩ * r', s', map_residue_ne_zero hj, ?_⟩
  rw [map_mul, aeval_C, IsScalarTower.algebraMap_apply O K F]
  change _ = algebraMap K F (a / b) * _
  rw [map_div₀]
  field_simp

end Gauss

/-! ### `v ∩ K(f)` is a localization of `O[f]` -/

section Localization

variable [Algebra O F] [IsScalarTower O K F]

/-- `O[f]` lies in `K(f)`. -/
theorem mem_adjoin_simple_of_mem_adjoin {f r : F} (hr : r ∈ Algebra.adjoin O {f}) : r ∈ K⟮f⟯ := by
  have hle : Algebra.adjoin O {f} ≤ (K⟮f⟯.toSubalgebra.restrictScalars O) :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr (mem_adjoin_simple_self K f))
  exact hle hr

/-- `O[f]` lies in `v`, for `f ∈ v` and `v` lying over `O`. -/
theorem mem_of_mem_adjoin (hv : v.comap (algebraMap K F) = O) {f r : F} (hfv : f ∈ v)
    (hr : r ∈ Algebra.adjoin O {f}) : r ∈ v := by
  induction hr using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff.mp hx]
    exact hfv
  | algebraMap a => exact algebraMap_V_mem hv a
  | add x y _ _ hx hy => exact v.add_mem _ _ hx hy
  | mul x y _ _ hx hy => exact v.mul_mem _ _ hx hy

/-- The inclusion `O[f] → v ∩ K(f)`. -/
def adjoinMap (hv : v.comap (algebraMap K F) = O) {f : F} (hfv : f ∈ v) :
    Algebra.adjoin O {f} →+* v.comap (algebraMap K⟮f⟯ F) where
  toFun r := ⟨⟨r, mem_adjoin_simple_of_mem_adjoin r.2⟩, mem_of_mem_adjoin hv hfv r.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- `adjoinMap` is the inclusion. -/
@[simp]
theorem coe_adjoinMap (hv : v.comap (algebraMap K F) = O) {f : F} (hfv : f ∈ v)
    (r : Algebra.adjoin O {f}) : ((adjoinMap hv hfv r : K⟮f⟯) : F) = r :=
  rfl

/-- `adjoinMap` is injective. -/
theorem adjoinMap_injective (hv : v.comap (algebraMap K F) = O) {f : F} (hfv : f ∈ v) :
    Function.Injective (adjoinMap hv hfv) := fun x y h ↦
  Subtype.ext (by simpa using congrArg (fun z : v.comap (algebraMap K⟮f⟯ F) ↦ ((z : K⟮f⟯) : F)) h)

/-- **`v ∩ K(f)` is the localization of `O[f]` at the prime `𝔪_v ∩ O[f]`.** An element of
`O[f]` outside this prime is a unit of `v`, and every element of `v ∩ K(f)` is a quotient
`p(f) / q(f)` with `q(f) ∉ 𝔪_v` (`exists_mul_aeval_eq`). -/
theorem isLocalization_adjoinMap (hv : v.comap (algebraMap K F) = O) {f : F} (hfv : f ∈ v)
    (hf : letI := residueAlgebra hv
      Transcendental (ResidueField O) (residue v ⟨f, hfv⟩)) :
    letI := (adjoinMap hv hfv).toAlgebra
    IsLocalization.AtPrime (v.comap (algebraMap K⟮f⟯ F))
      ((maximalIdeal (v.comap (algebraMap K⟮f⟯ F))).comap (adjoinMap hv hfv)) := by
  let := (adjoinMap hv hfv).toAlgebra
  refine (isLocalization_iff _ _).mpr ⟨fun m ↦ notMem_maximalIdeal.mp m.2, fun c ↦ ?_,
    fun {x y} h ↦ ⟨1, ?_⟩⟩
  · obtain ⟨p, q, hq, hpq⟩ := exists_mul_aeval_eq hv hfv hf (c : K⟮f⟯).2 c.2
    have hp : aeval f p ∈ Algebra.adjoin O {f} := aeval_mem_adjoin_singleton O f
    have hq' : aeval f q ∈ Algebra.adjoin O {f} := aeval_mem_adjoin_singleton O f
    refine ⟨⟨⟨_, hp⟩, ⟨⟨_, hq'⟩, ?_⟩⟩, Subtype.ext (Subtype.ext hpq)⟩
    change adjoinMap hv hfv ⟨_, hq'⟩ ∉ maximalIdeal _
    rw [mem_maximalIdeal_comap_iff]
    change ¬ v.valuation (aeval f q) < 1
    rw [valuation_aeval_eq_one hv hfv hf hq]
    exact lt_irrefl 1
  · rw [adjoinMap_injective hv hfv h]

/-- **The Gauss valuation is discrete**: if `O` is a discrete valuation ring, so is `v ∩ K(f)`.
It is a localization of the noetherian ring `O[f]` (`isLocalization_adjoinMap`), hence a
noetherian valuation ring, and not a field, since a uniformizer of `O` is not a unit of `v`. -/
theorem isDiscreteValuationRing_comap_adjoin [IsDiscreteValuationRing O]
    (hv : v.comap (algebraMap K F) = O) {f : F} (hfv : f ∈ v)
    (hf : letI := residueAlgebra hv
      Transcendental (ResidueField O) (residue v ⟨f, hfv⟩)) :
    IsDiscreteValuationRing (v.comap (algebraMap K⟮f⟯ F)) := by
  let := (adjoinMap hv hfv).toAlgebra
  have := isLocalization_adjoinMap hv hfv hf
  have : IsNoetherianRing (Algebra.adjoin O {f}) :=
    isNoetherianRing_of_fg ⟨{f}, by rw [Finset.coe_singleton]⟩
  have : IsNoetherianRing (v.comap (algebraMap K⟮f⟯ F)) := IsLocalization.isNoetherianRing
    ((maximalIdeal (v.comap (algebraMap K⟮f⟯ F))).comap (adjoinMap hv hfv)).primeCompl _
    inferInstance
  -- a uniformizer of `O` is a nonzero nonunit of `v ∩ K(f)`
  have hnf : ¬ IsField (v.comap (algebraMap K⟮f⟯ F)) := by
    intro hfield
    obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
    have hπv : algebraMap K F (π : K) ∈ v.nonunits :=
      algebraMap_mem_nonunits hv ((mem_maximalIdeal π).mpr hπ.not_isUnit)
    have hπv' : algebraMap K F (π : K) ∈ v := ValuationSubring.nonunits_subset hπv
    have hπ0 : algebraMap K F (π : K) ≠ 0 := by
      rw [_root_.map_ne_zero]
      exact fun h ↦ hπ.ne_zero (Subtype.ext h)
    let c : v.comap (algebraMap K⟮f⟯ F) := ⟨algebraMap K K⟮f⟯ π, hπv'⟩
    have hc0 : c ≠ 0 := fun h0 ↦ hπ0 (congrArg (fun z : v.comap (algebraMap K⟮f⟯ F) ↦
      ((z : K⟮f⟯) : F)) h0)
    have hcm : c ∈ maximalIdeal _ := by
      rw [mem_maximalIdeal_comap_iff, ← ValuationSubring.mem_nonunits_iff]
      exact hπv
    obtain ⟨d, hd⟩ := hfield.mul_inv_cancel hc0
    exact (mem_maximalIdeal c).mp hcm (.of_mul_eq_one d hd)
  exact ((IsDiscreteValuationRing.TFAE (v.comap (algebraMap K⟮f⟯ F)) hnf).out 1 2).mpr
    (inferInstance : ValuationRing (v.comap (algebraMap K⟮f⟯ F)))

end Localization

/-! ### Integral closures -/

section IntegralClosure

variable [Algebra O F] [IsScalarTower O K F]

/-- **The integral closure of `O[f]` lies in `v`**, as valuation rings are integrally closed. -/
theorem mem_of_isIntegral_adjoin (hv : v.comap (algebraMap K F) = O) {f a : F} (hfv : f ∈ v)
    (ha : IsIntegral (Algebra.adjoin O {f}) a) : a ∈ v := by
  let φ : Algebra.adjoin O {f} →+* v :=
    (Algebra.adjoin O {f}).val.toRingHom.codRestrict v.toSubring fun r ↦
      mem_of_mem_adjoin hv hfv r.2
  obtain ⟨y, hy : (y : F) = a⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    (ha.map_of_comp_eq φ (.id F) (RingHom.ext fun _ ↦ rfl))
  exact hy ▸ y.2

/-- **Every element of `v` is a quotient of elements of the integral closure `A` of `O[f]`**, by a
unit of `v`, if `F` is algebraic over `K(f)`. Over `V = v ∩ K(f)`, every `x ∈ v` is `b / s` with
`b, s` integral over `V` and `s` a unit of `v` (`FundamentalInequality.exists_mul_eq`). As `V` is
a localization of `O[f]` (`isLocalization_adjoinMap`), multiples of `b` and `s` by elements of
`O[f]` that are units of `v` are integral over `O[f]`. -/
theorem exists_mul_eq_of_mem (hv : v.comap (algebraMap K F) = O) {f : F} (hfv : f ∈ v)
    (hf : letI := residueAlgebra hv
      Transcendental (ResidueField O) (residue v ⟨f, hfv⟩))
    [Algebra.IsAlgebraic K⟮f⟯ F] {x : F} (hx : x ∈ v) :
    ∃ a ∈ integralClosure (Algebra.adjoin O {f}) F,
      ∃ s ∈ integralClosure (Algebra.adjoin O {f}) F, v.valuation s = 1 ∧ x * s = a := by
  set V := v.comap (algebraMap K⟮f⟯ F)
  let : Algebra V F := ((algebraMap K⟮f⟯ F).comp (algebraMap V K⟮f⟯)).toAlgebra
  have : IsScalarTower V K⟮f⟯ F := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨s, b, hs, hb, hvs, hxs⟩ := exists_mul_eq (V := V) rfl hx
  let := (adjoinMap hv hfv).toAlgebra
  have := isLocalization_adjoinMap hv hfv hf
  have : IsScalarTower (Algebra.adjoin O {f}) V F := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  set M := ((maximalIdeal V).comap (adjoinMap hv hfv)).primeCompl
  obtain ⟨m, hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization M s hs
  obtain ⟨m', hm'⟩ := IsIntegral.exists_multiple_integral_of_isLocalization M b hb
  -- the elements `m, m'` of `O[f]` are units of `v`
  have hunit : ∀ n : M, v.valuation ((n : Algebra.adjoin O {f}) : F) = 1 := fun n ↦ by
    have hn : adjoinMap hv hfv n ∉ maximalIdeal V := n.2
    rw [mem_maximalIdeal_comap_iff, not_lt] at hn
    exact le_antisymm ((v.valuation_le_one_iff _).mpr
      (mem_of_mem_adjoin hv hfv (n : Algebra.adjoin O {f}).2)) hn
  rw [Submonoid.smul_def, Algebra.smul_def] at hm hm'
  refine ⟨algebraMap _ F (m' : Algebra.adjoin O {f}) * b * (m : Algebra.adjoin O {f}),
    (hm'.mul (isIntegral_algebraMap (x := (m : Algebra.adjoin O {f})))),
    algebraMap _ F (m : Algebra.adjoin O {f}) * s * (m' : Algebra.adjoin O {f}),
    (hm.mul (isIntegral_algebraMap (x := (m' : Algebra.adjoin O {f})))), ?_, ?_⟩
  · change v.valuation (((m : Algebra.adjoin O {f}) : F) * s * (m' : Algebra.adjoin O {f})) = 1
    rw [map_mul, map_mul, hunit, hunit, hvs, one_mul, one_mul]
  · change x * (((m : Algebra.adjoin O {f}) : F) * s * (m' : Algebra.adjoin O {f})) =
      ((m' : Algebra.adjoin O {f}) : F) * b * (m : Algebra.adjoin O {f})
    rw [← hxs]
    ring

end IntegralClosure

/-! ### `v` is a discrete valuation ring -/

section Discrete

/-- **`v` is a discrete valuation ring** if `O` is one and `F / K(f)` is finite: `v ∩ K(f)` is a
discrete valuation ring (`isDiscreteValuationRing_comap_adjoin`), and `v` lies over it in a finite
extension (`isDiscreteValuationRing_of_comap_eq`). -/
theorem isDiscreteValuationRing_of_transcendental_residue [Algebra O F] [IsScalarTower O K F]
    [IsDiscreteValuationRing O] (hv : v.comap (algebraMap K F) = O) {f : F} (hfv : f ∈ v)
    (hf : letI := residueAlgebra hv
      Transcendental (ResidueField O) (residue v ⟨f, hfv⟩))
    [FiniteDimensional K⟮f⟯ F] : IsDiscreteValuationRing v :=
  have := isDiscreteValuationRing_comap_adjoin hv hfv hf
  isDiscreteValuationRing_of_comap_eq (V := v.comap (algebraMap K⟮f⟯ F)) rfl

end Discrete

end GaussValuation

end SectionConjecture
