import SectionConjecture.LogBound.Kummer.Constants
import SectionConjecture.LogBound.Kummer.Action
import SectionConjecture.LogBound.Kummer.Restriction

/-!
# The index of the arithmetic graph, Proposition 11.1 (`prop:kummer2`)

After adjoining the independent parameters, two of the first d+1
powers of any automorphism have the same restriction to the degree-d
graph. Their difference gives the power needed for both estimates in
(11.4). We can work over the full graph field from the start.
-/

open SAV TauCeti IntermediateField

namespace SectionConjecture.LogBound.Kummer

open Two

noncomputable section

variable {F K : Type} [Field F] [Field K] [Algebra F K] [IsAlgClosed K]

theorem power_fix (L : IntermediateField F K)
    [FiniteDimensional F L] [Algebra.IsSeparable F L] (u : K ≃ₐ[F] K) :
    ∃ m : ℕ, 0 < m ∧ m ≤ Module.finrank F L ∧ ∀ z ∈ L, (u ^ m) z = z := by
  let r : Fin (Module.finrank F L + 1) → L →ₐ[F] K :=
    fun i => (u ^ (i : ℕ)).toAlgHom.comp L.val
  obtain ⟨i, j, hne, he⟩ := Fintype.exists_ne_map_eq_of_card_lt r (by
    rw [AlgHom.card, Fintype.card_fin]
    exact Nat.lt_succ_self _)
  obtain ⟨a, b, hab, h⟩ : ∃ a b, a < b ∧ r a = r b := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨i, j, h, he⟩
    · exact ⟨j, i, h, he.symm⟩
  refine ⟨b.val - a.val, Nat.sub_pos_of_lt hab, by omega, ?_⟩
  intro z hz
  have h' : (u ^ a.val) z = (u ^ b.val) z := DFunLike.congr_fun h ⟨z, hz⟩
  apply (u ^ a.val).injective
  rw [← AlgEquiv.mul_apply, ← pow_add, Nat.add_sub_of_le hab.le, h']

variable [CharZero F] (A : AbVar F)

theorem graph_index {ι : Type} [Finite ι] {a : ι → K}
    (ha : AlgebraicIndependent F a)
    (L : IntermediateField (adjoin F (Set.range a)) K)
    [FiniteDimensional (adjoin F (Set.range a)) L]
    {t : ℕ} (ht : Module.finrank (adjoin F (Set.range a)) L ≤ 2 ^ t) :
    PowerIndex (rep (absolute (K := K) A)) (rep (action A (L.restrictScalars F))) t := by
  intro g
  obtain ⟨u, hu⟩ := fixed_parameters A ha g
  obtain ⟨m, hm, hm', he⟩ := power_fix L u
  let v := (AlgEquiv.restrictScalarsHom F) (u ^ m)
  have hv : v ∈ (L.restrictScalars F).fixingSubgroup :=
    ((L.restrictScalars F).mem_fixingSubgroup_iff _).mpr he
  refine ⟨m, hm, hm'.trans ht, ⟨v, hv⟩, ?_⟩
  change rep (absolute A) (AlgEquiv.restrictScalarsHom F (u ^ m)) = _
  rw [map_pow, map_pow]
  exact congrArg (· ^ m) hu

/-- Adjoining a fixed field of coefficients changes the exponent by
a constant. The original subgroup need not be normal. -/
theorem PowerIndex.withConstants {L : IntermediateField F K} {t : ℕ}
    (h : PowerIndex (rep (absolute A)) (rep (action A L)) t)
    (B : IntermediateField F K) [FiniteDimensional F B] :
    PowerIndex (rep (absolute A)) (rep (action A (B ⊔ L)))
      (t + (Module.finrank F B).log2 + 1) := by
  intro g
  obtain ⟨m, hm, hm', u, hu⟩ := h g
  obtain ⟨n, hn, hn', hv⟩ := power_fix B u.val
  have he : u.val ^ n ∈ (B ⊔ L).fixingSubgroup := by
    rw [fixingSubgroup_sup]
    exact ⟨(B.mem_fixingSubgroup_iff _).mpr hv, L.fixingSubgroup.pow_mem u.property n⟩
  refine ⟨m * n, Nat.mul_pos hm hn, ?_, ⟨u.val ^ n, he⟩, ?_⟩
  · rw [Nat.add_assoc, pow_add]
    exact Nat.mul_le_mul hm' (hn'.trans (Nat.lt_log2_self (n := Module.finrank F B)).le)
  · change rep (action A L) (u ^ n) = _
    rw [map_pow, hu, pow_mul]

end
end SectionConjecture.LogBound.Kummer
