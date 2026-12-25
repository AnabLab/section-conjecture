import SectionConjecture.Standard.NeutralSection
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.EulerBasic
import OAI.NumberTheory.Transcendence.Geo.QC.SectionsBC
import OAI.NumberTheory.Transcendence.Geo.QC.LineDuality
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-!
# Line bundles over a discrete valuation ring that are trivial on the generic fibre (#2306)

Let `V` be a discrete valuation ring with uniformizer `π`, `Y` proper and flat over `V`, and `N` a
line bundle on `Y` that is trivial on the generic fibre. If a nonzero section of `N` on the
geometric special fibre vanishes nowhere, then `N` is trivial (`pic_eq_zero_of_genericFibre`).

By flat base change, a multiple `aσ`, `a ≠ 0`, of a generator `σ` of `N` on the generic fibre
extends to a section of `N` on `Y`. Divide it by the largest possible power of `π`: this gives a
section `τ` of `N` that generates `N` at the points of the generic fibre and is not divisible by
`π`. The restriction of `τ` to the geometric special fibre is not zero: otherwise `τ` is divisible
by `π` over every affine open, and the quotients glue, as `π` is a non-zero-divisor on `Y`. So `τ`
generates `N` at the points of the special fibre, too.
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry OAI.NumberTheory.Transcendence Topology
open IsLocalRing TensorProduct

namespace SectionConjecture.PicSeparated

section Algebra

variable {V : Type} [CommRing V]

/-- Clearing denominators in a base change to the fraction field. -/
theorem exists_eq_smul_of_isBC [IsDomain V] {M N : Type} [AddCommGroup M] [Module V M]
    [AddCommGroup N] [Module (FractionRing V) N] {f : M → N}
    (h : IsBC (algebraMap V (FractionRing V)) f) (y : N) :
    ∃ (a : V) (m : M), a ≠ 0 ∧ f m = algebraMap V (FractionRing V) a • y := by
  induction y using h.induction with
  | smul s x =>
    obtain ⟨n, d, hd, rfl⟩ := IsFractionRing.div_surjective (A := V) s
    refine ⟨d, n • x, nonZeroDivisors.ne_zero hd, ?_⟩
    rw [h.map_smul, smul_smul, mul_div_cancel₀]
    exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hd
  | add x y hx hy =>
    obtain ⟨a, m, ha, hm⟩ := hx
    obtain ⟨b, n, hb, hn⟩ := hy
    refine ⟨a * b, b • m + a • n, mul_ne_zero ha hb, ?_⟩
    rw [h.map_add, h.map_smul, h.map_smul, hm, hn, smul_smul, smul_smul, ← map_mul, ← map_mul,
      mul_comm b a, smul_add]

/-- The kernel of a base change from a discrete valuation ring to a field over the residue field
consists of the multiples of the uniformizer. -/
theorem exists_eq_smul_of_isBC_eq_zero [IsDomain V] [IsDiscreteValuationRing V] {π : V}
    (hπ : Irreducible π) {k : Type} [Field k] {φ : V →+* k} (hφ : RingHom.ker φ = maximalIdeal V)
    {M N : Type} [AddCommGroup M] [Module V M] [AddCommGroup N] [Module k N] {f : M → N}
    (h : IsBC φ f) {m : M} (hm : f m = 0) : ∃ t : M, m = π • t := by
  let := φ.toAlgebra
  have : IsLocalHom φ := ⟨fun a ha ↦ by
    by_contra h0
    have h1 : a ∈ maximalIdeal V := h0
    rw [← hφ] at h1
    exact ha.ne_zero h1⟩
  let : Algebra (ResidueField V) k := (ResidueField.lift φ).toAlgebra
  have : IsScalarTower V (ResidueField V) k := .of_algebraMap_eq fun _ ↦ rfl
  have h' : IsBC (algebraMap V k) f := h
  have h₁ : (1 : k) ⊗ₜ[V] m = 0 := by rw [← h'.equiv_symm_apply, hm, map_zero]
  have h₂ : (1 : k) ⊗ₜ[ResidueField V] ((1 : ResidueField V) ⊗ₜ[V] m) = 0 := by
    apply (AlgebraTensorModule.cancelBaseChange V (ResidueField V) (ResidueField V) k M).injective
    rw [AlgebraTensorModule.cancelBaseChange_tmul, one_smul, h₁, map_zero]
  have h₃ : (1 : ResidueField V) ⊗ₜ[V] m = 0 :=
    Module.FaithfullyFlat.tensorProduct_mk_injective (A := ResidueField V) (B := k) _
      (h₂.trans (tmul_zero ..).symm)
  have h₄ : m ∈ maximalIdeal V • (⊤ : Submodule V M) := by
    have h₃' : (Ideal.Quotient.mk (maximalIdeal V) 1) ⊗ₜ[V] m = 0 := h₃
    have e := quotTensorEquivQuotSMul_mk_tmul (maximalIdeal V) 1 m
    rw [h₃', LinearEquiv.map_zero, one_smul] at e
    exact (Submodule.Quotient.mk_eq_zero _).mp e.symm
  rw [hπ.maximalIdeal_eq, Submodule.ideal_span_singleton_smul] at h₄
  obtain ⟨t, -, ht⟩ := h₄
  exact ⟨t, ht.symm⟩

/-- A nonzero element of a finitely generated module over a discrete valuation ring is divisible by
a largest power of the uniformizer. -/
theorem exists_eq_pow_smul [IsDomain V] [IsDiscreteValuationRing V] {π : V} (hπ : Irreducible π)
    {M : Type} [AddCommGroup M] [Module V M] [Module.Finite V M] {x : M} (hx : x ≠ 0) :
    ∃ (n : ℕ) (t : M), x = π ^ n • t ∧ ∀ u, t ≠ π • u := by
  by_contra! hcon
  have key (n : ℕ) : ∃ t, x = π ^ n • t := by
    induction n with
    | zero => exact ⟨x, by simp⟩
    | succ n ih =>
      obtain ⟨t, ht⟩ := ih
      obtain ⟨u, rfl⟩ := hcon n t ht
      exact ⟨u, by rw [ht, pow_succ, mul_smul]⟩
  refine hx ((Submodule.mem_bot V).mp ?_)
  rw [← Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (M := M) (maximalIdeal V)
    (Ideal.IsPrime.ne_top inferInstance), Submodule.mem_iInf]
  intro n
  obtain ⟨t, rfl⟩ := key n
  exact Submodule.smul_mem_smul (Ideal.pow_mem_pow
    (hπ.maximalIdeal_eq ▸ Ideal.mem_span_singleton_self π) n) trivial

end Algebra

section Scheme

variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] {π : V}
  (hπ : Irreducible π) {Y : Scheme.{0}} (g : Y ⟶ Sp V) [Flat g] {N : Y.Line}

include hπ in
/-- A section of a line bundle on a flat scheme `Y` over a discrete valuation ring that vanishes on
the fibre over an extension `k` of the residue field is divisible by the uniformizer. -/
theorem exists_eq_mul_of_rawMap_eq_zero {k : Type} [Field k] {φ : V →+* k}
    (hφ : RingHom.ker φ = maximalIdeal V) {Z : Scheme.{0}} {p : Z ⟶ Y} {r : Z ⟶ Sp k}
    (sq : IsPullback p r g (Sp.map φ)) {s : Y.Raw} (hs : N.Reg s) (h0 : p.rawMap s = 0) :
    ∃ t : Y.Raw, N.Reg t ∧ s = g.spCoord π * t := by
  have hreg (y : Y) : IsLeftRegular (g.spCoord π y) := by
    let ψ : V →+* Y.Os y := g.spStalk y
    let := ψ.toAlgebra
    have : Module.Flat V (Y.Os y) := g.flat_spStalk y
    intro a b hab
    exact Module.Flat.isSMulRegular_of_nonZeroDivisors (M := Y.Os y)
      (mem_nonZeroDivisors_of_ne_zero hπ.ne_zero) (show π • a = π • b by
        rw [Algebra.smul_def, Algebra.smul_def]; exact hab)
  have key (y : Y) : ∃ (U : Y.Opens) (t : Y.Raw), y ∈ U ∧ N.RegOn U t ∧
      ∀ z ∈ U, s z = g.spCoord π z * t z := by
    obtain ⟨_, ⟨U, hU, rfl⟩, hy, -⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ y) isOpen_univ
    let := Module.compHom (N.toMod.Sec U) (g.spSec U)
    let := Module.compHom ((p.map𝒪.lineMap N).toMod.Sec (p ⁻¹ᵁ U)) (r.spSec (p ⁻¹ᵁ U))
    have hbc := ModSh.Map.isBC_app_affine sq (p.map𝒪.mapLine N) hU (fun x _ ↦ N.qc x)
      (fun z _ ↦ p.map𝒪.isBC_mapLine N z)
    let σ : N.toMod.Sec U := N.toMod.sheets.mkSec (fun x _ ↦ s x) (N.toMod_regOn.mpr
      (hs.regOn U)).good
    obtain ⟨t, ht⟩ := exists_eq_smul_of_isBC_eq_zero hπ hφ hbc (m := σ) (by
      ext z hz
      exact congrFun h0 z)
    refine ⟨U, t.extend, hy, t.regOn_extend, fun z hz ↦ ?_⟩
    have := congrArg (fun a : N.toMod.Sec U ↦ a z ⟨hz⟩) ht
    rw [t.extend_of_mem hz]
    exact this
  choose U t hyU ht hst using key
  refine ⟨fun y ↦ t y y, fun y ↦ ?_, funext fun y ↦ hst y y (hyU y)⟩
  refine (ht y (hyU y)).congr ?_
  filter_upwards [(U y).isOpen.mem_nhds (hyU y)] with z hz
  exact hreg z ((hst y z hz).symm.trans (hst z z (hyU z)))

/-- The points of a base change are the points over the image of the new base. -/
theorem exists_apply_eq {S T Z : Scheme.{0}} {g : Y ⟶ S} {p : Z ⟶ Y} {r : Z ⟶ T} {i : T ⟶ S}
    (sq : IsPullback p r g i) (y : Y) (t : T) (h : g y = i t) : ∃ z, p z = y := by
  have : y ∈ Set.range (pullback.fst g i) := by
    rw [Scheme.Pullback.range_fst]
    exact ⟨t, h.symm⟩
  obtain ⟨z, rfl⟩ := this
  exact ⟨sq.isoPullback.inv z, by rw [← Scheme.Hom.comp_apply, sq.isoPullback_inv_fst]⟩

variable (V) in
/-- A discrete valuation ring has two prime ideals. -/
theorem eq_bot_or_eq_maximalIdeal (P : Ideal V) [hP : P.IsPrime] : P = ⊥ ∨ P = maximalIdeal V := by
  by_cases h : P = ⊥
  · exact .inl h
  · exact .inr (IsLocalRing.eq_maximalIdeal (hP.isMaximal h))

/-- **A line bundle over a discrete valuation ring that is trivial on the generic fibre** `Y_η` is
trivial if the nonzero sections of its restriction to the fibre `Z` over some extension of the
residue field vanish nowhere. -/
theorem pic_eq_zero_of_genericFibre [IsProper g] {Yη : Scheme.{0}} [Nonempty Yη] {j : Yη ⟶ Y}
    {rη : Yη ⟶ Sp (FractionRing V)}
    (sqη : IsPullback j rη g (Sp.map (algebraMap V (FractionRing V))))
    (hη : j.picMap (Y.pic N) = 0) {k : Type} [Field k] {φ : V →+* k}
    (hφ : RingHom.ker φ = maximalIdeal V) {Z : Scheme.{0}} {p : Z ⟶ Y} {r : Z ⟶ Sp k}
    (sq : IsPullback p r g (Sp.map φ))
    (hZ : ∀ s : Z.Raw, (p.lineMap N).Reg s → s ≠ 0 → ∀ z, IsUnit (s z)) : Y.pic N = 0 := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible V
  have : CompactSpace Y := (quasiCompact_iff_compactSpace (f := g)).mp inferInstance
  have : QuasiSeparatedSpace Y := (quasiSeparated_iff_quasiSeparatedSpace (f := g)).mp inferInstance
  -- a generator over the generic fibre
  rw [Scheme.Hom.picMap_pic, Scheme.pic_eq_zero] at hη
  obtain ⟨u, hu⟩ : ∃ u : Yη.Rawˣ, (j.lineMap N).Reg u.val := by
    obtain ⟨u, hu⟩ := hη
    have h : (Yη.principalLine u * j.lineMap N).Reg (u.val * u⁻¹.val) := by
      rw [hu, Units.mul_inv]
      exact LineBundle.regAt_one _
    exact ⟨u⁻¹, LineBundle.reg_principalLine_mul.mp h⟩
  let := Module.compHom N.toMod.Sections g.spSections
  let := Module.compHom (j.map𝒪.lineMap N).toMod.Sections rη.spSections
  have : Module.Finite V N.toMod.Sections := N.fp.finite_sections g
  have hbc := ModSh.Map.isBC_sections_flat sqη (j.map𝒪.mapLine N)
    (RingHom.flat_algebraMap_iff.mpr inferInstance) N.qc (fun y ↦ j.map𝒪.isBC_mapLine N y)
  obtain ⟨a, m, ha, hm⟩ := exists_eq_smul_of_isBC hbc ((j.lineMap N).sectionOfReg u.val hu)
  have hm' (y : Yη) : j.rawMap (fun x ↦ m x ()) y =
      rη.spCoord (algebraMap V (FractionRing V) a) y * u.val y :=
    congrArg (fun s : (j.lineMap N).toMod.Sections ↦ s y ()) hm
  have hunit (y : Yη) : IsUnit (j.rawMap (fun x ↦ m x ()) y) := by
    rw [hm']
    exact (((IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero ha)).isUnit.map rη.spCoord).map
        (Pi.evalRingHom Yη.Os y)).mul (u.isUnit.map (Pi.evalRingHom Yη.Os y))
  have hm0 : m ≠ 0 := by
    rintro rfl
    obtain ⟨y⟩ := ‹Nonempty Yη›
    refine not_isUnit_zero (M₀ := Yη.Os y) ?_
    have := hunit y
    rwa [show (fun x ↦ (0 : N.toMod.Sections) x ()) = (0 : Y.Raw) from rfl, map_zero] at this
  -- divide by the uniformizer
  obtain ⟨n, t, rfl, ht⟩ := exists_eq_pow_smul hπ hm0
  let τ : Y.Raw := fun x ↦ t x ()
  have hτ : N.Reg τ := N.reg_sections t
  have hgen (y : Yη) : IsUnit (τ (j y)) := by
    have h₁ := (j.isUnit_rawMap _ _).mp (hunit y)
    exact isUnit_of_mul_isUnit_right (x := g.spCoord (π ^ n) (j y)) h₁
  have hsp (z : Z) : IsUnit (τ (p z)) := by
    refine (p.isUnit_rawMap _ _).mp (hZ _ (hτ.pull p) (fun h0 ↦ ?_) z)
    obtain ⟨v, hv, e⟩ := exists_eq_mul_of_rawMap_eq_zero hπ g hφ sq hτ h0
    refine ht (N.sectionOfReg v hv) ?_
    ext x
    exact congrFun e x
  have hall : IsUnit τ := Pi.isUnit_iff.mpr fun y ↦ by
    let P : PrimeSpectrum V := g y
    obtain h | h := eq_bot_or_eq_maximalIdeal V P.asIdeal
    · obtain ⟨z, rfl⟩ := exists_apply_eq sqη y (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum _)
        (PrimeSpectrum.ext (h.trans
          (Ideal.comap_bot_of_injective _ (IsFractionRing.injective V (FractionRing V))).symm))
      exact hgen z
    · obtain ⟨z, rfl⟩ := exists_apply_eq sq y (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum _)
        (PrimeSpectrum.ext (h.trans hφ.symm))
      exact hsp z
  obtain ⟨w, hw⟩ := hall
  have hr : N.Reg w.val := hw ▸ hτ
  rw [hr.eq_principalLine, Scheme.pic_principalLine]

end Scheme

end SectionConjecture.PicSeparated
