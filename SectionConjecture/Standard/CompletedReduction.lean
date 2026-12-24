import Mathlib.NumberTheory.Padics.ProperSpace
import SectionConjecture.PartI.IntegralMeasure
import TauCeti.NumberTheory.Padics.RingHoms

/-!
# Reduction modulo p of a completed group algebra

The reduction used in draft §5, Lemma 5.2 (`lem:approx`), is compatible with every finite-level
projection. Its surjectivity follows from compactness and density of the span of group elements.
-/

namespace SectionConjecture.Standard

open TauCeti
open TauCeti.completedGroupAlgebra (of proj)

variable (p : ℕ) [Fact p.Prime] (P : Type*) [Group P] [TopologicalSpace P]

local notation "A" => completedGroupAlgebra ℤ_[p] P
local notation "B" => completedGroupAlgebra (ZMod p) P

/-- Coefficientwise reduction modulo `p` on the completed group algebra. -/
noncomputable def completedGroupAlgebraModP : A →+* B := by
  let f (a : A) : B := completedGroupAlgebra.mk (ZMod p) P
    (fun U ↦ MonoidAlgebra.mapRingHom (P ⧸ U.toSubgroup) PadicInt.toZMod (proj ℤ_[p] P U a))
    (by
      intro U V hUV
      let g := QuotientGroup.mapOfLE hUV
      have h := DFunLike.congr_fun
        (MonoidAlgebra.mapRingHom_comp_mapDomainRingHom (PadicInt.toZMod (p := p)) g)
        (proj ℤ_[p] P U a)
      change MonoidAlgebra.mapRingHom (P ⧸ V.toSubgroup) PadicInt.toZMod
          (MonoidAlgebra.mapDomain g (proj ℤ_[p] P U a)) = _ at h
      rw [show g = QuotientGroup.mapOfLE hUV from rfl,
        completedGroupAlgebra.mapDomain_mapOfLE_proj] at h
      exact h.symm)
  exact
    { toFun := f
      map_zero' := completedGroupAlgebra.ext fun U ↦ by simp [f]
      map_one' := completedGroupAlgebra.ext fun U ↦ by simp [f]
      map_add' := fun a b ↦ completedGroupAlgebra.ext fun U ↦ by simp [f]
      map_mul' := fun a b ↦ completedGroupAlgebra.ext fun U ↦ by simp [f] }

/-- The reduction acts on each projection by the reduction of its coefficients. -/
@[simp]
theorem proj_completedGroupAlgebraModP (U : OpenNormalSubgroup P) (a : A) :
    proj (ZMod p) P U (completedGroupAlgebraModP p P a) =
      MonoidAlgebra.mapRingHom (P ⧸ U.toSubgroup) PadicInt.toZMod (proj ℤ_[p] P U a) := rfl

/-- Reduction preserves the point masses indexed by group elements. -/
@[simp]
theorem completedGroupAlgebraModP_of (g : P) :
    completedGroupAlgebraModP p P (of ℤ_[p] P g) = of (ZMod p) P g := by
  apply completedGroupAlgebra.ext
  intro U
  simp

private theorem completedGroupAlgebraModP_smul (r : ℤ_[p]) (a : A) :
    completedGroupAlgebraModP p P (r • a) = PadicInt.toZMod r • completedGroupAlgebraModP p P a := by
  apply completedGroupAlgebra.ext
  intro U
  apply MonoidAlgebra.coeff_injective
  refine Finsupp.ext fun g ↦ ?_
  simp only [proj_completedGroupAlgebraModP, map_smul, MonoidAlgebra.coeff_mapRingHom,
    MonoidAlgebra.coeff_smul_apply, smul_eq_mul, map_mul]

/-- Reduction modulo `p` is continuous for the inverse-limit topologies. -/
theorem continuous_completedGroupAlgebraModP : Continuous (completedGroupAlgebraModP p P) := by
  refine completedGroupAlgebra.continuous_iff.mpr fun U g ↦ ?_
  simp only [proj_completedGroupAlgebraModP, MonoidAlgebra.coeff_mapRingHom]
  exact PadicInt.continuous_toZMod.comp (completedGroupAlgebra.continuous_coeff_proj ℤ_[p] P U g)

/-- For a compact topological group, reduction onto the mod-`p` completed group algebra is
surjective. Its closed range contains the dense span of point masses. -/
theorem completedGroupAlgebraModP_surjective [CompactSpace P] [IsTopologicalGroup P] :
    Function.Surjective (completedGroupAlgebraModP p P) := by
  let ρ := completedGroupAlgebraModP p P
  let V : Submodule (ZMod p) B :=
    { ρ.range.toAddSubmonoid with
      smul_mem' := fun r _ h ↦ by
        obtain ⟨a, rfl⟩ := h
        refine ⟨(r.val : ℤ_[p]) • a, ?_⟩
        rw [completedGroupAlgebraModP_smul, map_natCast, ZMod.natCast_zmod_val] }
  have hspan : Submodule.span (ZMod p) (Set.range (of (ZMod p) P)) ≤ V := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨g, rfl⟩
    exact ⟨of ℤ_[p] P g, completedGroupAlgebraModP_of p P g⟩
  have hd : Dense (Set.range ρ) := (completedGroupAlgebra.dense_span_range_of (ZMod p) P).mono hspan
  have hclosed : IsClosed (Set.range ρ) :=
    (isCompact_range (continuous_completedGroupAlgebraModP p P)).isClosed
  exact Set.range_eq_univ.mp (hclosed.closure_eq.symm.trans hd.closure_eq)

private theorem cast_smul_eq_mul (n : ℕ) (a : A) : (n : ℤ_[p]) • a = (n : A) * a := by
  rw [Algebra.smul_def, map_natCast]

/-- Reduction modulo `p` has kernel given by the multiples of `p`. -/
theorem completedGroupAlgebraModP_eq_zero_iff (a : A) :
    completedGroupAlgebraModP p P a = 0 ↔ ∃ b : A, a = (p : A) * b := by
  constructor
  · intro h
    have hdiv (U : OpenNormalSubgroup P) (g : P ⧸ U.toSubgroup) :
        (p : ℤ_[p]) ∣ (proj ℤ_[p] P U a).coeff g := by
      rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p,
        ← PadicInt.ker_toZMod, RingHom.mem_ker]
      simpa only [proj_completedGroupAlgebraModP, MonoidAlgebra.coeff_mapRingHom, map_zero,
        MonoidAlgebra.coeff_zero, Finsupp.zero_apply] using
        congrArg (fun b ↦ (proj (ZMod p) P U b).coeff g) h
    obtain ⟨b, hb⟩ :=
      (PartI.IntegralMeasure.exists_smul_iff_dvd_coeff a (NeZero.ne (p : ℤ_[p]))).mpr hdiv
    exact ⟨b, hb.symm.trans (cast_smul_eq_mul p P p b)⟩
  · rintro ⟨b, rfl⟩
    have hp : (p : B) = 0 := by
      rw [← map_natCast (algebraMap (ZMod p) B), ZMod.natCast_self, map_zero]
    rw [map_mul, map_natCast, hp, zero_mul]

/-- Left multiplication by `p` on the integral completed group algebra is injective. -/
theorem completedGroupAlgebra_mul_p_injective : Function.Injective (fun a : A ↦ (p : A) * a) := by
  intro a b h
  apply completedGroupAlgebra.ext
  intro U
  apply MonoidAlgebra.coeff_injective
  refine Finsupp.ext fun g ↦ ?_
  have he := congrArg (fun c ↦ (proj ℤ_[p] P U c).coeff g) h
  simp only [← cast_smul_eq_mul p P, map_smul, MonoidAlgebra.coeff_smul_apply, smul_eq_mul] at he
  exact mul_left_cancel₀ (NeZero.ne (p : ℤ_[p])) he

/-- The powers of `p` separate the integral completed group algebra. -/
theorem completedGroupAlgebra_eq_zero_of_forall_pow_dvd (a : A)
    (h : ∀ n : ℕ, ∃ b : A, a = (p : A) ^ n * b) : a = 0 := by
  by_contra ha
  obtain ⟨m, _, _, hm, _⟩ := PartI.IntegralMeasure.exists_padicOrder a ha
  obtain ⟨b, hb⟩ := h (m + 1)
  exact (Nat.not_succ_le_self m) (hm (m + 1) ⟨b, by
    simpa only [Algebra.smul_def, map_pow, map_natCast] using hb.symm⟩)

end SectionConjecture.Standard
