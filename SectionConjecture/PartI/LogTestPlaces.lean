import SectionConjecture.PartI.CompletionProper
import SectionConjecture.PartI.LogCoordinates

/-!
# The logarithm test at the places above `ℓ`

We specialize `exists_coefficients_of_boundedSpanTest` to the completions of openai/math at
finite places, as in the hypothesis of `exists_level_diagonal_of_logTests` (draft
Criterion 6.1, `crit:sc`, `eq:mv`). For a finite set of places above `ℓ`, the completions are
finite extensions of `ℚ_ℓ` (`exists_padic_finiteDimensional`); a place lies above `ℓ` exactly
when `‖ℓ‖ < 1` there. The bounded test on all finite places then gives the draft's form:
one list of rational coefficients for the logarithms at all these places.
-/

open IsDedekindDomain NumberField SAV

namespace SectionConjecture.PartI

open AV IsUltrametricDist

/-- In an ultrametric field at most one prime has norm less than one. This identifies the
residue characteristic of a place in draft §6 (`sec:solv`). -/
theorem eq_of_norm_natCast_lt_one {E : Type*} [NormedField E] [IsUltrametricDist E] {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hp1 : ‖(p : E)‖ < 1) (hq1 : ‖(q : E)‖ < 1) : p = q := by
  by_contra hne
  have hcop : Nat.gcd p q = 1 := (Nat.coprime_primes hp hq).mpr hne
  have h := Nat.gcd_eq_gcd_ab p q
  rw [hcop] at h
  have h1 : (1 : E) = (p : E) * (Nat.gcdA p q : E) + (q : E) * (Nat.gcdB p q : E) := by
    have h' := congrArg (fun z : ℤ => (z : E)) h
    push_cast at h'
    exact h'
  have hlt : ‖(1 : E)‖ < 1 := by
    rw [h1]
    refine (norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
    · rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (norm_intCast_le_one E _)).trans_lt hp1
    · rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (norm_intCast_le_one E _)).trans_lt hq1
  rw [norm_one] at hlt
  exact lt_irrefl _ hlt

variable {K : Type} [Field K] [NumberField K]

/-- At a finite place above `ℓ`, the completion is a finite extension of `ℚ_ℓ` with
continuous structure map (draft §6, `sec:solv`). -/
theorem exists_padic_of_norm_lt_one (ℓ : ℕ) [Fact ℓ.Prime] (w : HeightOneSpectrum (𝓞 K))
    (hw : ‖(ℓ : (SAV.Place.finite w).Completion)‖ < 1) :
    ∃ ι : ℚ_[ℓ] →+* (SAV.Place.finite w).Completion, Continuous ι ∧
      (letI := ι.toAlgebra; FiniteDimensional ℚ_[ℓ] (SAV.Place.finite w).Completion) := by
  obtain ⟨p, hp, ι, hι, hfin⟩ := exists_padic_finiteDimensional w
  have he : p = ℓ := eq_of_norm_natCast_lt_one hp.out (Fact.out : ℓ.Prime)
    (norm_natCast_lt_one_of_continuous w ι hι) hw
  subst he
  exact ⟨ι, hι, hfin⟩

/-- **The second test of Criterion 6.1 at the places above `ℓ`** (`crit:sc`, `eq:mv`; "One
list of coefficients works over all places above `ℓ`"). Let `W` be a finite set of finite
places above `ℓ`. If the tuple `y` of local points passes the bounded test against the
diagonal images of `J(K)`, as in `exists_level_diagonal_of_logTests`, then one finitely
supported list of coefficients in `ℚ_ℓ` writes every local logarithm of `y` at the places of
`W` through the logarithms of global points. -/
theorem exists_coefficients_at_places (J : AbVar K) (O : OriginChart J) (ℓ : ℕ) [Fact ℓ.Prime]
    (W : Finset (HeightOneSpectrum (𝓞 K)))
    (hW : ∀ w ∈ W, ‖(ℓ : (SAV.Place.finite w).Completion)‖ < 1)
    (y : ∀ w : HeightOneSpectrum (𝓞 K), J.Point (SAV.Place.finite w).Completion)
    (h : BoundedSpanTest ℓ y (Set.range fun (P : J.Point K) (w : HeightOneSpectrum (𝓞 K)) =>
      J.map (Algebra.ofId K (SAV.Place.finite w).Completion) P)) :
    ∃ ι : ∀ w : W, ℚ_[ℓ] →+* (SAV.Place.finite (w : HeightOneSpectrum (𝓞 K))).Completion,
      (∀ w, Continuous (ι w)) ∧ ∃ c : J.Point K →₀ ℚ_[ℓ],
        ∀ (w : W) (u : O.Logarithm (SAV.Place.finite (w : HeightOneSpectrum (𝓞 K))).Completion),
          u.log (y w) = c.sum fun P a => ι w a • u.log (J.map (Algebra.ofId K _) P) := by
  classical
  let E (w : W) := (SAV.Place.finite (w : HeightOneSpectrum (𝓞 K))).Completion
  choose ι hι hfin using fun w : W => exists_padic_of_norm_lt_one ℓ w.1 (hW w.1 w.2)
  let _ (w : W) : Algebra ℚ_[ℓ] (E w) := (ι w).toAlgebra
  have _ (w : W) : ContinuousSMul ℚ_[ℓ] (E w) := continuousSMul_of_algebraMap _ _ (hι w)
  have _ (w : W) : FiniteDimensional ℚ_[ℓ] (E w) := hfin w
  let π : (∀ w : HeightOneSpectrum (𝓞 K), J.Point (SAV.Place.finite w).Completion) →+
      (∀ w : W, J.Point (E w)) :=
    { toFun := fun x w => x w.1
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have h' : BoundedSpanTest ℓ (π y)
      (Set.range fun (P : J.Point K) (w : W) => J.map (Algebra.ofId K (E w)) P) :=
    h.map_of_mapsTo π (by rintro _ ⟨P, rfl⟩; exact ⟨P, rfl⟩)
  have hlog (w : W) : Nonempty (O.Logarithm (E w)) :=
    OriginChart.exists_logarithm O (Fact.out : ℓ.Prime) (hW w.1 w.2)
  let u (w : W) := (hlog w).some
  obtain ⟨c, hc⟩ := exists_coefficients_of_boundedSpanTest u (fun w => hW w.1 w.2) (π y) h'
  refine ⟨ι, hι, c, fun w u' => ?_⟩
  rw [u'.unique (u w)]
  have hs (a : ℚ_[ℓ]) (F : O.R → E w) : ι w a • F = a • F := algebraMap_smul (E w) a F
  simp only [hs]
  exact hc w

end SectionConjecture.PartI
