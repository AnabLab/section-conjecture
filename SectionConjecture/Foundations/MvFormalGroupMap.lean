import SectionConjecture.Foundations.MvFormalGroup

/-!
# Base change of formal group laws

The proof of the Frobenius congruence in Lemma 2.2 (`intnorms.tex`, lines 113–147) reduces the
formal group law of the good model to the geometric residue field.

* `MvFormalGroup.map F φ`: the image of a formal group law `F` in `g` variables under a ring
  map `φ : R → S`, with the coefficients of `F` mapped by `φ`.
* `MvFormalGroup.constantCoeff_nsmul`: the multiples `[n]_F` have no constant term.
-/

noncomputable section

namespace SectionConjecture

open MvPowerSeries

namespace MvFormalGroup

variable {R S : Type*} [CommRing R] [CommRing S] {g : ℕ}

/-- Substituting tuples without constant term for the two blocks of variables of a series
without constant term gives a series without constant term. -/
theorem constantCoeff_subst₂ {T τ : Type*} [CommRing T] [Algebra R T]
    {f : MvPowerSeries (Fin 2 × Fin g) R} (hf : constantCoeff f = 0)
    {a b : Fin g → MvPowerSeries τ T} (ha : ∀ i, constantCoeff (a i) = 0)
    (hb : ∀ i, constantCoeff (b i) = 0) : constantCoeff (subst₂ f a b) = 0 := by
  have h : ∀ s : Fin 2 × Fin g, constantCoeff (![a, b] s.1 s.2) = 0 := by
    rintro ⟨s, i⟩
    fin_cases s
    · exact ha i
    · exact hb i
  exact constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero h) h hf

/-- The image of `subst₂ f a b` under a ring map is `subst₂` of the images. -/
theorem map_subst₂ (φ : R →+* S) (f : MvPowerSeries (Fin 2 × Fin g) R) {τ : Type*}
    {a b : Fin g → MvPowerSeries τ R} (ha : ∀ i, constantCoeff (a i) = 0)
    (hb : ∀ i, constantCoeff (b i) = 0) :
    (subst₂ f a b).map φ =
      subst₂ (f.map φ) (fun i => (a i).map φ) (fun i => (b i).map φ) := by
  have h : ∀ s : Fin 2 × Fin g, constantCoeff (![a, b] s.1 s.2) = 0 := by
    rintro ⟨s, i⟩
    fin_cases s
    · exact ha i
    · exact hb i
  rw [subst₂, map_subst (hasSubst_of_constantCoeff_zero h), subst₂]
  congr 1
  funext ⟨s, i⟩
  fin_cases s <;> rfl

/-- `map_subst₂` for blocks of variables. -/
theorem map_subst₂_X (φ : R →+* S) (f : MvPowerSeries (Fin 2 × Fin g) R) {τ : Type*}
    (u v : Fin g → τ) :
    (subst₂ f (fun i => X (R := R) (u i)) (fun i => X (R := R) (v i))).map φ =
      subst₂ (f.map φ) (fun i => X (R := S) (u i)) (fun i => X (R := S) (v i)) := by
  rw [map_subst₂ φ f (fun i => constantCoeff_X (u i)) (fun i => constantCoeff_X (v i))]
  simp only [map_X]

/-- **The image of a formal group law** under a ring map `φ : R → S`: the law whose components
are the images `φ(F_j)` (as for the twisted law `F^(p)` in `intnorms.tex`, lines 113–126). -/
def map (F : MvFormalGroup R g) (φ : R →+* S) : MvFormalGroup S g where
  law j := (F.law j).map φ
  constantCoeff_law j := by rw [constantCoeff_map, F.constantCoeff_law, map_zero]
  coeff_law_single j a i := by
    rw [coeff_map, F.coeff_law_single]
    split_ifs <;> simp
  assoc j := by
    have h := congrArg (MvPowerSeries.map φ) (F.assoc j)
    have hX : ∀ (c : Fin 3) (i : Fin g), constantCoeff (X (R := R) (c, i)) = 0 :=
      fun c i => constantCoeff_X _
    have hL : ∀ (c d : Fin 3) (i : Fin g),
        constantCoeff (subst₂ (F.law i) (fun i => X (R := R) (c, i))
          (fun i => X (R := R) (d, i))) = 0 :=
      fun c d i => constantCoeff_subst₂ (F.constantCoeff_law i) (hX c) (hX d)
    rw [map_subst₂ φ _ (hL 0 1) (hX 2), map_subst₂ φ _ (hX 0) (hL 1 2)] at h
    simp only [map_subst₂_X, map_X] at h
    exact h

/-- The multiples `[n]_F` have no constant term. -/
theorem constantCoeff_nsmul (F : MvFormalGroup R g) (n : ℕ) (j : Fin g) :
    constantCoeff (F.nsmul n j) = 0 := by
  induction n generalizing j with
  | zero => simp [nsmul]
  | succ n ih =>
    exact constantCoeff_subst₂ (by rw [constantCoeff_map, F.constantCoeff_law, map_zero])
      (fun i => constantCoeff_X i) ih

end MvFormalGroup

end SectionConjecture
