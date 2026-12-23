import SectionConjecture.PartI.ConstantSpaces

/-!
# Genus after extension of constants

For the pointed cover in Corollary 9.4 (`cor:full`), compute genus using
the intercept in Riemann's theorem for a pencil of pole divisors.
-/

namespace SectionConjecture.ConstantExtension

open scoped TensorProduct IntermediateField

variable {K E k L : Type} [Field K] [Field E] [Algebra K E]

/-- Two sufficiently large multiples of the pole divisor recover the genus.
Using n and 2n cancels the degree of the parameter. -/
private theorem genus_formula (hE : IsCurveFunctionField K E) (h : TauCeti.IsFunctionField K E)
    (x : Eˣ) (hx : Transcendental K (x : E)) :
    ∃ m : ℕ, ∀ n : ℕ, m ≤ n →
      (genus K E : ℤ) = TauCeti.Divisor.dim ((2 * n) • TauCeti.Divisor.poles h x) -
        2 * (TauCeti.Divisor.dim (n • TauCeti.Divisor.poles h x) : ℤ) + 1 := by
  obtain ⟨c, hc⟩ := TauCeti.exists_forall_dim_eq_degree_add_one_sub_genus h (closed hE)
  have : FiniteDimensional K⟮(x : E)⟯ E := h.finiteDimensional_adjoin hx
  let D := TauCeti.Divisor.poles h x
  have hd : 1 ≤ TauCeti.Divisor.degree D := by
    dsimp only [D]
    rw [TauCeti.Divisor.degree_poles h x hx]
    exact_mod_cast Module.finrank_pos
  have he (n : ℕ) (hn : c.toNat ≤ n) :
      (TauCeti.Divisor.dim (n • D) : ℤ) =
        n * TauCeti.Divisor.degree D + 1 - TauCeti.genus K E := by
    have hn' : c ≤ n * TauCeti.Divisor.degree D :=
      le_trans (show c ≤ (n : ℤ) by omega) (le_mul_of_one_le_right (by positivity) hd)
    have hdeg : TauCeti.Divisor.degree (n • D) = n * TauCeti.Divisor.degree D :=
      map_nsmul _ n D |>.trans (nsmul_eq_mul _ _)
    rw [hc _ (hdeg.symm ▸ hn'), hdeg]
  refine ⟨c.toNat, fun n hn ↦ ?_⟩
  rw [genus_eq_tauCeti, he (2 * n) (by omega), he n hn]
  push_cast
  ring

/-- Genus is invariant under arbitrary extension of the constants in
characteristic zero. This also applies to completions, where the extension
of the constant field need not be algebraic. -/
theorem genus_eq [CharZero K] [Field k] [Algebra K k] [Field L] [Algebra k L]
    [Algebra (k ⊗[K] E) L] [IsScalarTower k (k ⊗[K] E) L] [IsFractionRing (k ⊗[K] E) L]
    (hE : IsCurveFunctionField K E) (hL : IsCurveFunctionField k L) :
    genus k L = genus K E := by
  have : Algebra.EssFiniteType K E := IntermediateField.fg_top_iff.mp hE.fg
  have : Algebra.EssFiniteType k L := IntermediateField.fg_top_iff.mp hL.fg
  have h : TauCeti.IsFunctionField K E :=
    TauCeti.isFunctionField_iff_trdeg_eq_one.mpr hE.trdeg_eq_one
  have h' : TauCeti.IsFunctionField k L :=
    TauCeti.isFunctionField_iff_trdeg_eq_one.mpr hL.trdeg_eq_one
  have : Algebra.Transcendental K E :=
    trdeg_ne_zero_iff.mp (by rw [hE.trdeg_eq_one]; exact one_ne_zero)
  obtain ⟨a, ha⟩ := Algebra.Transcendental.transcendental (R := K) (A := E)
  let x := Units.mk0 a ha.ne_zero
  let y := Units.map (inc (K := K) k L).toMonoidHom x
  obtain ⟨m, hm⟩ := genus_formula hE h x ha
  obtain ⟨m', hm'⟩ := genus_formula hL h' y (inc_transcendental hL ha)
  apply Int.ofNat_injective
  change (genus k L : ℤ) = (genus K E : ℤ)
  rw [hm' (max m m') (le_max_right _ _), hm (max m m') (le_max_left _ _),
    dim_poles hE h h' x ha, dim_poles hE h h' x ha]

end SectionConjecture.ConstantExtension
