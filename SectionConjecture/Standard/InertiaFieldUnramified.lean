import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.RingTheory.Invariant.Basic

/-!
# The inertia field is unramified
-/

namespace SectionConjecture.Standard.InertiaFieldUnramified

open Ideal
open scoped Pointwise

section Counting

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C] [IsDomain A] [IsDomain B]
  [IsDomain C] [Algebra A B] [Algebra A C] [Algebra C B] [IsScalarTower A C B]
  [Module.Finite A B] [Module.Flat A B] [Module.Flat C B]
  (G : Type*) [Group G] [Finite G] [MulSemiringAction G B] [IsGaloisGroup G A B]
  (p : Ideal A) [p.IsMaximal] (P : Ideal B) [P.IsPrime] [P.LiesOver p]
  [IsGaloisGroup (P.inertia G) C B]

include p G in
theorem ramificationIdx_under_eq_one : (P.under C).ramificationIdx A = 1 := by
  classical
  set I := P.inertia G
  set PE := P.under C
  have : Algebra.IsIntegral A B := Algebra.IsInvariant.isIntegral A B G
  have : P.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal P p
  have : Module.Finite C B := Module.Finite.of_restrictScalars_finite A C B
  have : PE.IsMaximal := Ideal.IsMaximal.under C P
  have : PE.LiesOver p := ⟨by rw [Ideal.under_under, ← P.over_def p]⟩
  -- the fundamental identity and the orbit of `P`
  have hgef := ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn p B G
  rw [ramificationIdxIn_eq_ramificationIdx p P G, inertiaDegIn_eq_inertiaDeg p P G] at hgef
  have horb : (p.primesOver B).ncard * Nat.card (MulAction.stabilizer G P) = Nat.card G := by
    rw [← Algebra.IsInvariant.orbit_eq_primesOver A B G p P]
    simpa using Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup G P)
  have hD : Nat.card (MulAction.stabilizer G P) =
      Nat.card I * Nat.card ((B ⧸ P) ≃ₐ[A ⧸ p] (B ⧸ P)) := by
    have h := Nat.card_congr (Ideal.Quotient.stabilizerQuotientInertiaEquiv G p P).toEquiv
    rw [← h, ← ((P.inertia G).subgroupOf (MulAction.stabilizer G P)).card_mul_index,
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe (inertia_le_stabilizer (M := G) P)).toEquiv,
      AddSubgroup.subgroupOf_inertia]
    rfl
  -- the extension `C ⊆ B`, with group `I`, has `P` as its only prime over `PE`
  have hI := ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn PE B I
  rw [ramificationIdxIn_eq_ramificationIdx PE P I, inertiaDegIn_eq_inertiaDeg PE P I] at hI
  have hone : PE.primesOver B = {P} := by
    rw [← Algebra.IsInvariant.orbit_eq_primesOver C B I PE P]
    ext Q
    simp only [MulAction.mem_orbit_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨g, rfl⟩
      exact inertia_le_stabilizer (M := G) P g.2
    · rintro rfl
      exact ⟨1, one_smul _ _⟩
  rw [hone, Set.ncard_singleton, one_mul] at hI
  -- `I` acts trivially on `B / P`, and is onto `Aut((B / P) / (C / PE))`
  have htriv : ∀ χ : (B ⧸ P) ≃ₐ[C ⧸ PE] (B ⧸ P), χ = 1 := by
    intro χ
    obtain ⟨g, rfl⟩ := Ideal.Quotient.stabilizerHom_surjective I PE P χ
    have hg : g ∈ (Ideal.Quotient.stabilizerHom P PE I).ker := by
      rw [Ideal.Quotient.ker_stabilizerHom]
      exact fun x ↦ g.1.2 x
    exact MonoidHom.mem_ker.mp hg
  -- so `Aut((B / P) / (A / p))` embeds into `Hom_{A / p}(C / PE, B / P)`
  let := Ideal.Quotient.field p
  let := Ideal.Quotient.field P
  let := Ideal.Quotient.field PE
  have : IsScalarTower (A ⧸ p) (C ⧸ PE) (B ⧸ P) := IsScalarTower.of_algebraMap_eq <| by
    rintro ⟨x⟩
    simp [Submodule.Quotient.quot_mk_eq_mk, IsScalarTower.algebraMap_apply A (C ⧸ PE) (B ⧸ P)]
  have : Module.Finite (A ⧸ p) (C ⧸ PE) :=
    Module.Finite.of_injective (IsScalarTower.toAlgHom (A ⧸ p) (C ⧸ PE) (B ⧸ P)).toLinearMap
      (RingHom.injective _)
  have hs : Nat.card ((B ⧸ P) ≃ₐ[A ⧸ p] (B ⧸ P)) ≤ PE.inertiaDeg A := by
    rw [inertiaDeg_eq_of_isMaximal p PE]
    refine le_trans (Nat.card_le_card_of_injective (fun χ : (B ⧸ P) ≃ₐ[A ⧸ p] (B ⧸ P) ↦
      (χ : (B ⧸ P) →ₐ[A ⧸ p] (B ⧸ P)).comp (IsScalarTower.toAlgHom (A ⧸ p) (C ⧸ PE) (B ⧸ P)))
      fun χ₁ χ₂ h ↦ ?_) (card_algHom_le_finrank _ _ _)
    have hc (c : C ⧸ PE) : χ₁ (algebraMap _ _ c) = χ₂ (algebraMap _ _ c) := by
      simpa using DFunLike.congr_fun h c
    have key := htriv (AlgEquiv.ofRingEquiv (f := (χ₁.trans χ₂.symm).toRingEquiv) fun c ↦ by
      change χ₂.symm (χ₁ (algebraMap _ _ c)) = _
      rw [hc, AlgEquiv.symm_apply_apply])
    ext y
    have hy := AlgEquiv.congr_fun key y
    change χ₂.symm (χ₁ y) = y at hy
    exact (AlgEquiv.symm_apply_eq χ₂).mp hy
  -- the towers, and the count
  have he := ramificationIdx_tower (R := A) PE P
  have hf := inertiaDeg_tower (R := A) PE P
  have hGpos : 0 < Nat.card G := Nat.card_pos
  have hg0 : (p.primesOver B).ncard ≠ 0 := by
    intro h
    rw [h, zero_mul] at hgef
    omega
  have hef : P.ramificationIdx A * P.inertiaDeg A =
      P.ramificationIdx C * P.inertiaDeg C * Nat.card ((B ⧸ P) ≃ₐ[A ⧸ p] (B ⧸ P)) := by
    rw [hI, ← hD]
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hg0) (hgef.trans horb.symm)
  have hef0 : P.ramificationIdx A * P.inertiaDeg A ≠ 0 := by
    intro h
    rw [h, mul_zero] at hgef
    omega
  rw [he, hf] at hef hef0
  have hX : 0 < P.ramificationIdx C * P.inertiaDeg C * PE.inertiaDeg A := by
    refine Nat.pos_of_ne_zero fun h ↦ hef0 ?_
    rw [show PE.ramificationIdx A * P.ramificationIdx C * (PE.inertiaDeg A * P.inertiaDeg C) =
      PE.ramificationIdx A * (P.ramificationIdx C * P.inertiaDeg C * PE.inertiaDeg A) by ring,
      h, mul_zero]
  have h1 : PE.ramificationIdx A * (P.ramificationIdx C * P.inertiaDeg C * PE.inertiaDeg A) ≤
      1 * (P.ramificationIdx C * P.inertiaDeg C * PE.inertiaDeg A) := by
    calc _ = P.ramificationIdx C * P.inertiaDeg C * Nat.card ((B ⧸ P) ≃ₐ[A ⧸ p] (B ⧸ P)) := by
          rw [← hef]
          ring
      _ ≤ _ := by
          rw [one_mul]
          exact Nat.mul_le_mul_left _ hs
  have h2 := Nat.le_of_mul_le_mul_right h1 hX
  have h3 : PE.ramificationIdx A ≠ 0 := fun h ↦ hef0 (by rw [h]; ring)
  omega

end Counting

end SectionConjecture.Standard.InertiaFieldUnramified
