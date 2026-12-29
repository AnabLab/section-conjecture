/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
public import SectionConjecture.Ported.TauCeti.Analysis.AbsoluteValue.Equivalence
public import SectionConjecture.Ported.TauCeti.Padics.AlgebraicClosure
import TauCeti.NumberTheory.NumberField.Global.Approximation.Weak

/-!
# Approximation at Galois p-adic embeddings

Ported from the TauCetiProject/TauCeti repository at
`e4721ea70b3301070d39323ed3a4791b423c9e3b`, file
`TauCeti/NumberTheory/NumberField/Global/Approximation/Weak.lean`.
Only the approximation theorem for a number field inside an algebraic closure of ℚₚ.
-/

public section

open Filter IsDedekindDomain NumberField NumberField.InfinitePlace Set Topology
open scoped NNReal Topology WithZero

namespace TauCeti.GlobalNumberFields

/-- **Approximation at Galois `p`-adic embeddings.** Let
`K ⊆ AlgebraicClosure ℚ_[p]` be a number field Galois over `ℚ`, let `y₀ ∈ K`, and let `L` be a
finite set of primes other than `p`. Some `Y ∈ K` is close to `y₀`, while every embedding of
`K` into `AlgebraicClosure ℚ_[p]` not induced by `G_{ℚ_p}`, every embedding into
`AlgebraicClosure ℚ_[ℓ]` for `ℓ ∈ L`, and every infinite place send `Y` close to `1`. -/
theorem exists_galois_padic_approximation (p : ℕ) [Fact p.Prime]
    (K : IntermediateField ℚ (AlgebraicClosure ℚ_[p])) [NumberField K] [IsGalois ℚ K]
    {L : Finset ℕ} (hL : ∀ ℓ ∈ L, ℓ.Prime) (hpL : p ∉ L) (y₀ : K) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ Y : K, ‖(Y : AlgebraicClosure ℚ_[p]) - y₀‖ < ρ ∧
      (∀ φ : K →ₐ[ℚ] AlgebraicClosure ℚ_[p],
        (∃ h : AlgebraicClosure ℚ_[p] ≃ₐ[ℚ_[p]] AlgebraicClosure ℚ_[p], ∀ x : K, φ x = h x) ∨
          ‖φ Y - 1‖ < ρ) ∧
      (∀ ℓ (hℓ : ℓ ∈ L), haveI : Fact ℓ.Prime := ⟨hL ℓ hℓ⟩
        ∀ φ : K →ₐ[ℚ] AlgebraicClosure ℚ_[ℓ], ‖φ Y - 1‖ < ρ) ∧
      ∀ w : InfinitePlace K, w (Y - 1) < ρ := by
  classical
  let Sp : Finset (AbsoluteValue K ℝ) :=
    Finset.univ.image fun φ : K →ₐ[ℚ] AlgebraicClosure ℚ_[p] ↦ place φ.toRingHom
  let SL : Finset (AbsoluteValue K ℝ) := L.attach.biUnion fun ℓ ↦
    haveI : Fact ℓ.1.Prime := ⟨hL ℓ.1 ℓ.2⟩
    Finset.univ.image fun φ : K →ₐ[ℚ] AlgebraicClosure ℚ_[ℓ.1] ↦ place φ.toRingHom
  let Si : Finset (AbsoluteValue K ℝ) := Finset.univ.image fun w : InfinitePlace K ↦ w.1
  let S := Sp ∪ SL ∪ Si
  -- An infinite place restricts on `ℚ` to the real absolute value.
  have hreal (w : InfinitePlace K) (r : ℚ) : w (r : K) = Rat.AbsoluteValue.real r := by
    rw [InfinitePlace.map_ratCast, Rat.AbsoluteValue.real_eq_abs, Rat.cast_abs,
      ← Real.norm_eq_abs, Rat.norm_cast_real]
  -- Every absolute value of `S` restricts on `ℚ` to a standard one.
  have hstd : ∀ v ∈ S, ∃ a, Rat.AbsoluteValue.IsStandard a ∧ ∀ r : ℚ, v r = a r := by
    intro v hv
    simp only [S, Sp, SL, Si, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_biUnion, Finset.mem_attach] at hv
    rcases hv with (⟨φ, rfl⟩ | ⟨ℓ, φ, rfl⟩) | ⟨w, rfl⟩
    · exact ⟨_, .padic p, place_ratCast_padicAlgCl p φ⟩
    · have : Fact ℓ.1.Prime := ⟨hL ℓ.1 ℓ.2⟩
      exact ⟨_, .padic ℓ.1, place_ratCast_padicAlgCl ℓ.1 φ⟩
    · exact ⟨_, .real, hreal w⟩
  let v₀ : AbsoluteValue K ℝ := place (K.val : K →ₐ[ℚ] AlgebraicClosure ℚ_[p]).toRingHom
  have hv₀ : v₀ ∈ S := by
    simp only [S, Sp, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inl (Or.inl ⟨K.val, rfl⟩)
  -- Only `v₀` restricts to the `p`-adic absolute value at `p` among the other places.
  have hv₀p : v₀ (p : ℚ) = Rat.AbsoluteValue.padic p p := place_ratCast_padicAlgCl p K.val p
  obtain ⟨Y, hY⟩ := exists_forall_apply_sub_lt S
    (fun v hv ↦ by
      obtain ⟨a, ha, hva⟩ := hstd v hv
      exact AbsoluteValue.isNontrivial_of_forall_natCast_eq ha.isNontrivial
        (fun n ↦ by simpa using hva (n : ℚ)))
    (fun v hv w hw h ↦ by
      obtain ⟨a, ha, hva⟩ := hstd v hv
      obtain ⟨b, hb, hwb⟩ := hstd w hw
      exact h.eq_of_isStandard ha hb (fun n ↦ by simpa using hva (n : ℚ))
        (fun n ↦ by simpa using hwb (n : ℚ)))
    (fun v ↦ if v = v₀ then y₀ else 1) hρ
  have hv₀pne : v₀ (p : ℚ) ≠ 1 := by
    rw [hv₀p, Rat.AbsoluteValue.padic_eq_padicNorm, padicNorm.padicNorm_p_of_prime]
    have : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    push_cast
    exact (inv_lt_one_of_one_lt₀ this).ne
  have hone : ∀ v ∈ S, v (p : ℚ) = 1 → v (Y - 1) < ρ := fun v hv hvp ↦ by
    have h := hY v hv
    rwa [ite_eq_right (by rintro rfl; exact hv₀pne hvp)] at h
  refine ⟨Y, ?_, fun φ ↦ ?_, fun ℓ hℓ φ ↦ ?_, fun w ↦ ?_⟩
  · have h := hY v₀ hv₀
    rw [ite_eq_left rfl] at h
    simpa [v₀] using h
  · have hφS : place φ.toRingHom ∈ S := by
      simp only [S, Sp, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      exact Or.inl (Or.inl ⟨φ, rfl⟩)
    by_cases hφ : place φ.toRingHom = v₀
    · left
      obtain ⟨h, hh⟩ := exists_algEquiv_apply_eq_of_norm_apply_eq p K φ fun x ↦ by
        simpa [v₀] using congr($hφ x)
      exact ⟨h, fun x ↦ (hh x).symm⟩
    · right
      have h := hY _ hφS
      rw [ite_eq_right hφ] at h
      simpa using h
  · have : Fact ℓ.Prime := ⟨hL ℓ hℓ⟩
    have hφS : place φ.toRingHom ∈ S := by
      simp only [S, SL, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_biUnion, Finset.mem_attach]
      exact Or.inl (Or.inr ⟨⟨ℓ, hℓ⟩, φ, rfl⟩)
    have h := hone _ hφS (by
      rw [place_ratCast_padicAlgCl ℓ φ, Rat.AbsoluteValue.padic_eq_padicNorm]
      rw [padicNorm.padicNorm_of_prime_of_ne (fun h : ℓ = p ↦ hpL (h ▸ hℓ)), Rat.cast_one])
    simpa using h
  · have hwS : w.1 ∈ S := by
      simp only [S, Si, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      exact Or.inr ⟨w, rfl⟩
    refine (hY _ hwS).trans_eq' (congrArg _ ?_)
    rw [ite_eq_right]
    intro hw
    have := congr($hw (p : ℚ))
    have hwp : w.1 (p : ℚ) = Rat.AbsoluteValue.real p := hreal w p
    rw [hwp, Rat.AbsoluteValue.real_eq_abs, hv₀p,
      Rat.AbsoluteValue.padic_eq_padicNorm, padicNorm.padicNorm_p_of_prime] at this
    have h1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    have h2 : ((p : ℚ)⁻¹ : ℝ) < 1 := by push_cast; exact inv_lt_one_of_one_lt₀ h1
    rw [abs_of_pos (by exact_mod_cast (Fact.out : p.Prime).pos)] at this
    push_cast at this h2
    linarith

end TauCeti.GlobalNumberFields
