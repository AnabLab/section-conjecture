import SectionConjecture.AbelianVarieties.PointTraceTower
import SectionConjecture.PartI.TraceFibers
import SectionConjecture.PartI.UniformTrace

/-!
# Descent of division over a fixed extension

In Lemma 4.1 (`splitlocal.tex`, lines 193–202), the field of good reduction is fixed.
After summing the orbits of Lemma 2.2 (`intnorms.tex`, lines 200–217), divisibility
by `p ^ (m + t)` over `E` gives divisibility by `p ^ m` over `k` up to `p ^ t`-torsion,
where `t = v_p([E : k])` is independent of the abelian variety.
The open input to `uniform_trace_of_good_reduction` is `uniform_good_trace` over
the field of good reduction.
-/

namespace SectionConjecture.PartI

open CpExt

/-- Bézout step for Lemma 4.1 (`splitlocal.tex`, lines 193–202). Removing a factor
coprime to `r` gives divisibility by `r` up to an error killed by `j`. -/
theorem exists_nsmul_sub_eq_zero_of_coprime {G : Type*} [AddCommGroup G] {j n r : ℕ}
    {T V : G} (hn : n.Coprime r) (h : n • (j • T) = r • (j • V)) :
    ∃ Q : G, j • (T - r • Q) = 0 := by
  obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.mpr hn
  refine ⟨a • V + b • T, ?_⟩
  rw [smul_sub, sub_eq_zero, smul_comm j r, nsmul_add, smul_comm j a, smul_comm j b,
    nsmul_add, smul_comm r a, smul_comm r b, ← h]
  simpa only [add_zsmul, mul_zsmul, natCast_zsmul, one_zsmul] using
    congrArg (fun z : ℤ ↦ z • (j • T)) hab.symm

variable (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [Algebra ℚ_[p] k] [Algebra k ℂ_[p]]

/-- In the descent of Lemma 4.1 (`splitlocal.tex`, lines 199–202), the trace of a
point extended from `k` is multiplication by the degree, since every embedding fixes `k`. -/
theorem pointTrace_map_ofId (B : SAV.AbVar k) (E : IntermediateField k ℂ_[p])
    [FiniteDimensional k E] (T : B.Point k) :
    pointTrace p B E (B.map (Algebra.ofId k E) T) =
      Module.finrank k E • B.map (Algebra.ofId k ℂ_[p]) T := by
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  have hcomp (σ : E →ₐ[k] ℂ_[p]) :
      σ.comp (Algebra.ofId k E) = Algebra.ofId k ℂ_[p] := Subsingleton.elim _ _
  rw [pointTrace, finsum_eq_sum_of_fintype, AddMonoidHom.finsetSum_apply]
  simp only [← B.map_comp, hcomp, Finset.sum_const, Finset.card_univ, AlgHom.card]

/-- Fixed-field descent for Lemma 4.1 (`splitlocal.tex`, lines 193–202). Taking
`t = v_p([E : k])` gives a uniform bound `p ^ t` on the order of the torsion error. -/
theorem exists_division_descent_pow (E : IntermediateField k ℂ_[p]) [FiniteDimensional k E] :
    ∃ t : ℕ, ∀ (B : SAV.AbVar k) (m : ℕ) (T : B.Point k) (U : B.Point E),
      B.map (Algebra.ofId k ℂ_[p]) T = B.map E.val ((p ^ (m + t)) • U) →
        ∃ Q : B.Point k, (p ^ t) • (T - (p ^ m) • Q) = 0 := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨t, n, hn, hd⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (Module.finrank_pos (R := k) (M := E)).ne' p hp.ne_one
  refine ⟨t, fun B m T U h ↦ ?_⟩
  have hE : B.map (Algebra.ofId k E) T = (p ^ (m + t)) • U := by
    apply B.map_injective E.val
    rw [← B.map_comp, Subsingleton.elim (E.val.comp (Algebra.ofId k E)) (Algebra.ofId k ℂ_[p])]
    exact h
  obtain ⟨V, hV⟩ := exists_pointTrace_eq_map p B E U
  have hk : Module.finrank k E • T = (p ^ (m + t)) • V := by
    apply B.map_injective (Algebra.ofId k ℂ_[p])
    rw [map_nsmul, ← pointTrace_map_ofId p B E, hE, map_nsmul, hV, map_nsmul]
  rw [hd, pow_add, mul_nsmul, mul_nsmul'] at hk
  exact exists_nsmul_sub_eq_zero_of_coprime (hp.coprime_pow_of_not_dvd hn) hk

/-- Descent in the group formulation of `eq:splittrace` (`splitlocal.tex`, lines 87–98
and 193–202). The extra exponent depends only on the fixed extension `E/k`. -/
theorem exists_division_descent [FiniteDimensional ℚ_[p] k] [IsScalarTower ℚ_[p] k ℂ_[p]]
    (E : IntermediateField k ℂ_[p]) [FiniteDimensional k E] :
    ∃ t : ℕ, ∀ (B : SAV.AbVar k) (m : ℕ) (T : B.Point k) (U : B.Point E),
      B.map (Algebra.ofId k ℂ_[p]) T = B.map E.val ((p ^ (m + t)) • U) →
        ∃ Q : B.Point k, ∃ j : ℕ, 0 < j ∧ j • (T - (p ^ m) • Q) = 0 := by
  obtain ⟨t, ht⟩ := exists_division_descent_pow p E
  refine ⟨t, fun B m T U h ↦ ?_⟩
  obtain ⟨Q, hQ⟩ := ht B m T U h
  exact ⟨Q, p ^ t, pow_pos (Fact.out : p.Prime).pos t, hQ⟩

/-- The group form of `eq:splittrace` in Lemma 4.1 (`splitlocal.tex`, lines 87–98 and
193–202). For fixed `E/k` and Frobenius exponent `D`, one constant works for all `B`.
We sum the orbits of Lemma 2.2 (`intnorms.tex`, lines 200–217) before descending
division to `k` up to torsion. -/
theorem uniform_trace_of_good_reduction [FiniteDimensional ℚ_[p] k] [IsScalarTower ℚ_[p] k ℂ_[p]]
    {D : ℕ} (hp : p ≠ 2) (hD : 2 ≤ D) (E : IntermediateField k ℂ_[p]) [FiniteDimensional k E] :
    ∃ C : ℝ, ∀ (B : SAV.AbVar k) (𝒜 : (B.baseChange E).GoodModel (intSubring p E)),
      𝒜.FrobeniusBound p D →
      ∀ (m : ℕ) (L : IntermediateField k ℂ_[p]) [FiniteDimensional k L],
        D * (m + C) ≤ different p k L → ∀ P : B.Point L,
          ∃ Q : B.Point k, ∃ j : ℕ, 0 < j ∧
            j • (pointTrace p B L P - B.map (Algebra.ofId k ℂ_[p]) (p ^ m • Q)) = 0 := by
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  obtain ⟨t, ht⟩ := exists_division_descent p E
  obtain ⟨c, hc⟩ := exists_different_le_add p E
  obtain ⟨C₀, hgood⟩ := uniform_good_trace_baseChange p hp hD E
  refine ⟨(t : ℝ) + C₀ + c / D, ?_⟩
  intro B 𝒜 h𝒜 m L _ hδ P
  let S : AddSubgroup (B.Point ℂ_[p]) :=
    ((B.map E.val).comp (nsmulAddMonoidHom (p ^ (m + t)))).range
  have htrace : pointTrace p B L P ∈ S := by
    rw [pointTrace, finsum_eq_sum_of_fintype, AddMonoidHom.finsetSum_apply]
    refine sum_embeddings_mem E S (fun σ : L →ₐ[k] ℂ_[p] ↦ B.map σ P) ?_
    intro M _ ι
    have hM : D * (↑(m + t) + C₀) ≤ different p E M := by
      have hD' : 0 < (D : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) hD)
      have h := hδ.trans (hc L M ι)
      rw [← add_assoc, mul_add, mul_div_cancel₀ _ hD'.ne'] at h
      rw [Nat.cast_add, add_assoc]
      exact le_of_add_le_add_right h
    simp only [B.map_comp]
    obtain ⟨U, hU⟩ := hgood B 𝒜 h𝒜 (m + t) M hM (B.map ι P)
    exact ⟨U, hU.symm⟩
  obtain ⟨U, hU⟩ := htrace
  obtain ⟨T, hT⟩ := exists_pointTrace_eq_map p B L P
  obtain ⟨Q, j, hj, hQ⟩ := ht B m T U (hT.symm.trans hU.symm)
  refine ⟨Q, j, hj, ?_⟩
  rw [hT, ← map_sub, ← map_nsmul, hQ, map_zero]

end SectionConjecture.PartI
