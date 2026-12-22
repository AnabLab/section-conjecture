import SectionConjecture.LogBound.Kummer.Stability

/-!
# Lifting from the two-adic endomorphism order, Proposition 11.1

A weighted operator of trace 2^c is realized modulo any prescribed
power by an integral endomorphism. Approximating at least one digit
beyond the trace valuation ensures that dividing out the common power
of two costs at most c. This remains valid at the small levels.
-/

open Module

namespace SectionConjecture.LogBound.Kummer.Two

noncomputable section

lemma integral_residue (a : ℤ_[2]) (l : ℕ) :
    ∃ m : ℕ, ∃ z : ℤ_[2], a = m + (2 ^ l : ℕ) • z := by
  let m := (PadicInt.toZModPow l a).val
  have h : a - (m : ℤ_[2]) ∈ RingHom.ker (PadicInt.toZModPow l) := by
    simp [m, RingHom.mem_ker]
  rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at h
  obtain ⟨z, hz⟩ := h
  exact ⟨m, z, by rw [add_comm, ← sub_eq_iff_eq_add, hz, nsmul_eq_mul, Nat.cast_pow]⟩

variable {M Γ : Type} [AddCommGroup M] [Group Γ] {ρ : Γ →* AddMonoid.End M}

abbrev imageOrder (L : AddSubgroup (AddMonoid.End M)) :
    Set (Module.End ℤ_[2] (T M)) := act '' (L : Set _)

theorem realize {L : AddSubgroup (AddMonoid.End M)}
    {X : Module.End ℤ_[2] (T M)} (hx : X ∈ Submodule.span ℤ_[2] (imageOrder L))
    (l : ℕ) :
    ∃ φ ∈ L, ∃ Y, X = act φ + (2 ^ l : ℕ) • Y := by
  induction hx using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨φ, hφ, rfl⟩ := h
    exact ⟨φ, hφ, 0, by simp⟩
  | zero => exact ⟨0, L.zero_mem, 0, by simp⟩
  | add X Y _ _ hx hy =>
    obtain ⟨φ, hφ, W, rfl⟩ := hx
    obtain ⟨ψ, hψ, Z, rfl⟩ := hy
    exact ⟨φ + ψ, L.add_mem hφ hψ, W + Z, by rw [map_add, smul_add]; abel⟩
  | smul a X _ h =>
    obtain ⟨φ, hφ, W, rfl⟩ := h
    obtain ⟨m, z, he⟩ := integral_residue a l
    refine ⟨m • φ, L.nsmul_mem hφ _, z • act φ + a • W, ?_⟩
    rw [map_nsmul, smul_add, smul_comm a, smul_add, ← add_assoc]
    congr 1
    conv_lhs => rw [he, add_smul, Nat.cast_smul_eq_nsmul, smul_assoc]

/-- A trace of exact two-adic valuation c prevents divisibility of the
operator by 2^(c+1). -/
lemma obstruction {V : Type} [AddCommGroup V] [Module ℤ_[2] V]
    {X : Module.End ℤ_[2] V} {c : ℕ}
    (h : LinearMap.trace ℤ_[2] V X = 2 ^ c)
    (Y : Module.End ℤ_[2] V) : X ≠ (2 ^ (c+1) : ℕ) • Y := by
  intro he
  rw [he, map_nsmul, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at h
  have hd : (2 : ℤ_[2]) ^ (c+1) ∣ 2 ^ c := ⟨_, h.symm⟩
  have hn : ¬IsUnit (2 : ℤ_[2]) := by
    rw [PadicInt.not_isUnit_iff]
    simpa using (PadicInt.norm_lt_one_iff_dvd (2 : ℤ_[2])).mpr (by simp)
  exact Nat.not_succ_le_self _ ((pow_dvd_pow_iff (by norm_num : (2 : ℤ_[2]) ≠ 0) hn).mp hd)

lemma act_nsmul (k : ℕ) (ψ : M →+ M) : act (k • ψ) = k • act ψ :=
  map_nsmul (act (M := M)) k (show AddMonoid.End M from ψ)

lemma primitive_factor {E : Order ρ} {φ : M →+ M} (hφ : φ ∈ E.lattice)
    {c : ℕ} (h : ∀ Z, act φ ≠ (2 ^ (c+1) : ℕ) • Z) :
    ∃ j ≤ c, ∃ ψ, E.Primitive ψ ∧ φ = (2 ^ j : ℕ) • ψ := by
  induction c generalizing φ with
  | zero =>
    refine ⟨0, le_rfl, φ, ⟨hφ, ?_⟩, by simp⟩
    rintro ⟨ψ, _, rfl⟩
    exact h (act ψ) (by rw [act_nsmul]; rfl)
  | succ c ih =>
    by_cases hp : E.Primitive φ
    · exact ⟨0, Nat.zero_le _, φ, hp, by simp⟩
    obtain ⟨ψ, hψ, rfl⟩ := not_not.mp (fun he => hp ⟨hφ, he⟩)
    obtain ⟨j, hj, θ, ht, he⟩ := ih hψ (by
      intro Z hz
      exact h Z (by rw [act_nsmul, hz, ← mul_smul, ← pow_succ']))
    exact ⟨j + 1, Nat.succ_le_succ hj, θ, ht, by rw [he, ← mul_smul, ← pow_succ']⟩

end
end SectionConjecture.LogBound.Kummer.Two
