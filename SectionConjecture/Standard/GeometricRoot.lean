import SectionConjecture.Standard.GeometricKernel
import SectionConjecture.PartI.InertiaLift
import SectionConjecture.Curves.LineInertia
import Mathlib.RingTheory.RootsOfUnity.Basic

/-!
# Kummer roots in the geometric tower

Draft §5, equation `eq:metrogeo`. A root of a unit up to a power of a base
uniformizer is fixed by inertia. The Kummer character on the tower kernel
then detects whether this root already belongs to the geometric pro-p cover.
-/

noncomputable section

open IntermediateField ValuationSubring
open Polynomial

namespace SectionConjecture.Standard.GeometricTower

variable {K F : Type} [Field K] [Field F] [Algebra K F]

private theorem root_mem_constants {N : ℕ} (hN : N ≠ 0) {a : Ω F} (ha : a ^ N = 1) :
    a ∈ Kbar K F := by
  refine mem_algebraicClosure_iff.mpr ⟨X ^ N - C 1, X_pow_sub_C_ne_zero (Nat.pos_of_ne_zero hN) 1, ?_⟩
  simp [ha]

private theorem ratio_pow_eq_one {N : ℕ} {x z : Ω F} (hx : x ≠ 0) (hz : z ^ N = x)
    (τ : Gal(Ω F / F)) (hτ : τ x = x) : (τ z / z) ^ N = 1 := by
  rw [div_pow, ← map_pow, hz, hτ, div_self hx]

private theorem inertial_root_fixed {N : ℕ} (hN : N ≠ 0)
    {x z : Ω F} (hx : x ≠ 0) (hz : z ^ N = x)
    (V : ValuationSubring (Ω F)) {P : Place K F} (hV : LiesOver K F V P)
    (τ : decompositionSubgroup F V) (hτ : τ ∈ inertiaSubgroup F V) (hτx : τ.val x = x)
    (u : Fˣ) (hu : V.valuation (x / (algebraMap F (Ω F) (u : F)) ^ N) = 1) :
    τ.val z = z := by
  let a := algebraMap F (Ω F) (u : F)
  let w := z / a
  have hz0 : z ≠ 0 := by
    rintro rfl
    exact hx (hz.symm.trans (zero_pow hN))
  have ha0 : a ≠ 0 := (_root_.map_ne_zero (algebraMap F (Ω F))).mpr u.ne_zero
  have hw0 : w ≠ 0 := div_ne_zero hz0 ha0
  have hv : V.valuation w = 1 := by
    apply (pow_eq_one_iff_of_nonneg (show 0 ≤ V.valuation w from zero_le) hN).mp
    rw [← map_pow, show w ^ N = x / a ^ N by rw [div_pow, hz]]
    exact hu
  have hw : w ∈ V := (V.valuation_le_one_iff w).mp hv.le
  have hsub : τ.val w - w ∈ V.nonunits :=
    (mem_inertiaSubgroup_iff_sub_mem_nonunits τ).mp hτ ⟨w, hw⟩
  have hratio : τ.val w / w = τ.val z / z := by
    change τ.val (z / a) / (z / a) = _
    rw [map_div₀, show τ.val a = a from τ.val.commutes _]
    field_simp
  have hζ : τ.val z / z ∈ Kbar K F :=
    root_mem_constants hN (ratio_pow_eq_one hx hz τ.val hτx)
  have hlt : τ.val z / z - 1 ∈ V.nonunits := by
    rw [← hratio, V.mem_nonunits_iff, div_sub_one hw0, map_div₀, hv, div_one]
    exact V.mem_nonunits_iff.mp hsub
  rcases V.mem_nonunits_iff_or.mp hlt with ht | ht
  · exact (div_eq_one_iff_eq hz0).mp (sub_eq_zero.mp ht)
  · exact False.elim (ht (coe_mem_of_liesOver hV ⟨_, inv_mem (sub_mem hζ (Kbar K F).one_mem)⟩))

variable [CharZero F]

/-- A power in the geometric tower with orders divisible in the base valuation group
has its root in the tower. -/
theorem exists_pow_eq_of_valuation_units (p : ℕ) [Fact p.Prime] (m : ℕ)
    (x : cover K F p) (hx : x ≠ 0)
    (hunit : ∀ (V : ValuationSubring (Ω F)) (P : Place K F), LiesOver K F V P →
      ∃ u : Fˣ, V.valuation ((x : Ω F) / (algebraMap F (Ω F) (u : F)) ^ (p ^ m)) = 1) :
    ∃ z : cover K F p, z ^ (p ^ m) = x := by
  let G := towerKernel K F p
  let N := p ^ m
  have hN : 0 < N := pow_pos (Fact.out : p.Prime).pos m
  have hx0 : (x : Ω F) ≠ 0 := fun h => hx (Subtype.ext h)
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (x : Ω F) hN
  have hz0 : z ≠ 0 := by
    rintro rfl
    exact hx0 (hz.symm.trans (zero_pow hN.ne'))
  have hxfix (τ : Gal(Ω F / F)) (hτ : τ ∈ G) : τ x = (x : Ω F) :=
    (mem_fixedField_iff _ _).mp x.2 τ hτ
  have hrat (τ : Gal(Ω F / F)) (hτ : τ ∈ G) : (τ z / z) ^ N = 1 :=
    ratio_pow_eq_one hx0 hz τ (hxfix τ hτ)
  have hzI (τ : Gal(Ω F / F)) (hτ : τ ∈ inertiaKernel K F) : τ z = z := by
    let S := MulAction.stabilizer Gal(Ω F / F) z
    have hc : IsClosed (S : Set Gal(Ω F / F)) := (isLocallyConstant_apply z).isClosed_fiber z
    have hle : inertiaKernel K F ≤ S := by
      refine Subgroup.topologicalClosure_minimal _ ?_ hc
      rw [Subgroup.normalClosure, Subgroup.closure_le]
      intro γ hγ
      obtain ⟨ρ, hρ, hconj⟩ := Group.mem_conjugatesOfSet_iff.mp hγ
      obtain ⟨a, rfl⟩ := isConj_iff.mp hconj
      have h' := inertiaSet_conj_mem a hρ
      have hI : a * ρ * a⁻¹ ∈ inertiaKernel K F :=
        Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure h')
      obtain ⟨V, P, hV, ρ', hρ', he⟩ := h'
      obtain ⟨u, hu⟩ := hunit V P hV
      exact MulAction.mem_stabilizer_iff.mpr (he ▸
        inertial_root_fixed hN.ne' hx0 hz V hV ρ' hρ'
          (hxfix ρ'.val (inertia_le_towerKernel p (he.symm ▸ hI))) u hu)
    exact MulAction.mem_stabilizer_iff.mp (hle hτ)
  let : NeZero N := ⟨hN.ne'⟩
  let R := rootsOfUnity N (Ω F)
  let : TopologicalSpace R := ⊥
  let : DiscreteTopology R := ⟨rfl⟩
  have hR : IsPGroup p R := fun u => ⟨m, Subtype.ext ((mem_rootsOfUnity N _).mp u.2)⟩
  let val (b : R) : Ω F := ((b : (Ω F)ˣ) : Ω F)
  have hval : Function.Injective val := fun _ _ h => Subtype.ext (Units.ext h)
  let χ : G →* R :=
    { toFun := fun g => rootsOfUnity.mkOfPowEq _ (hrat g.val g.2)
      map_one' := hval (div_self hz0)
      map_mul' := fun g t => hval (by
        have hmem : t.val z / z ∈ Kbar K F := root_mem_constants hN.ne' (hrat t.val t.2)
        let c : Kbar K F := ⟨_, hmem⟩
        have hgc : g.val c = (c : Ω F) := by
          have hg : g.val ∈ (res K F).ker := by
            obtain ⟨s, _, hs⟩ := g.2
            exact hs ▸ s.2
          rw [← res_apply_coe K F, MonoidHom.mem_ker.mp hg]
          rfl
        change g.val (t.val z) / z = g.val z / z * (t.val z / z)
        calc
          _ = (g.val z / z) * g.val (t.val z / z) := by
            rw [map_div₀]
            field_simp [(_root_.map_ne_zero g.val).mpr hz0]
          _ = _ := congrArg (fun u => g.val z / z * u) hgc) }
  have hc : Continuous χ := by
    refine (IsLocallyConstant.iff_continuous _).mp (IsLocallyConstant.desc χ val ?_ hval)
    exact ((isLocallyConstant_apply z).comp_continuous continuous_subtype_val).comp (fun u => u / z)
  have hkill (g : G) (hg : g.val ∈ inertiaKernel K F) : χ g = 1 :=
    hval (show g.val z / z = 1 by rw [hzI _ hg, div_self hz0])
  have hχ := towerKernel_character_eq_one K F p hR χ hc hkill
  refine ⟨⟨z, (mem_fixedField_iff _ _).mpr ?_⟩, Subtype.ext hz⟩
  intro g hg
  have he := congrArg val (DFunLike.congr_fun hχ (⟨g, hg⟩ : G))
  exact (div_eq_one_iff_eq hz0).mp he

end SectionConjecture.Standard.GeometricTower
