import SectionConjecture.LogBound.Equations.Linearization
import SectionConjecture.LogBound.Ranks.Smooth

/-!
# Restricting polynomial jets to the free parameters

For a common centre in Lemma 12.2 (`lem:equations`), lift representatives
linearly in the free variables. If the truncation of a representative
vanishes, every monomial has degree at least the nilpotence order.
The representative is then zero in the jet algebra. This gives the
restriction used in `Ranks.Smooth` without an infinite-order limit.
-/

open MvPolynomial

namespace SectionConjecture.LogBound.Equations.Jet

noncomputable section

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
  {σ : Type} {d : ℕ} (I : Ideal A)

theorem map_variables (u : σ → A) (hu : ∀ j, u j ∈ I) :
    Ideal.map (aeval u) (idealOfVars σ k) ≤ I := by
  rw [Ideal.map_le_iff_le_comap, idealOfVars, Ideal.span_le]
  rintro _ ⟨j, rfl⟩
  change aeval u (X j : MvPolynomial σ k) ∈ I
  rw [aeval_X]
  exact hu j

theorem vanish (hd : I ^ d = ⊥) {u : σ → A} (hu : ∀ j, u j ∈ I) (p : MvPolynomial σ k)
    (hp : p ∈ idealOfVars σ k ^ d) : aeval u p = 0 := by
  have h := Ideal.mem_map_of_mem (aeval u) hp
  rw [Ideal.map_pow] at h
  have hi := Ideal.pow_right_mono (map_variables (k := k) I u hu) (n := d)
  rw [hd] at hi
  exact Ideal.mem_bot.mp (hi h)

/-- Linear representatives for the truncation map. -/
theorem representatives [Finite σ] (hd : I ^ d = ⊥) {u : σ → A} (hu : ∀ j, u j ∈ I)
    (hg : Algebra.adjoin k (Set.range u) = ⊤) :
    ∃ f : A →ₗ[k] MvPowerSeries σ k, ∀ a, MvPowerSeries.truncTotal d (f a) = 0 → a = 0 := by
  rw [Algebra.adjoin_range_eq_range_aeval, AlgHom.range_eq_top] at hg
  obtain ⟨r, hr⟩ := (aeval (R := k) u).toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hg)
  let c : MvPolynomial σ k →ₗ[k] MvPowerSeries σ k :=
    { toFun := fun p => p
      map_add' := coe_add
      map_smul' := fun a p => coe_smul p a }
  refine ⟨c.comp r, ?_⟩
  intro a ha
  have he : aeval u (r a) = a := LinearMap.congr_fun hr a
  rw [← he]
  apply vanish I hd hu
  rw [mem_pow_idealOfVars_iff']
  intro t ht
  rw [← MvPolynomial.coeff_coe, ← MvPowerSeries.coeff_truncTotal _ ht]
  change MvPowerSeries.truncTotal d (r a : MvPowerSeries σ k) = 0 at ha
  rw [ha]
  simp

/-- Restriction to power series in a numbered list of free
coordinates. Only the truncation of this linear lift is used. -/
theorem restrict [Fintype σ] {h : ℕ} {a : σ → k} {E : Relations.System k σ h}
    (he : E.At a) (x : σ → A) (hx : Algebra.adjoin k (Set.range x) = ⊤)
    (hy : ∀ j, aeval x (E.poly j) = 0)
    (hi : ∀ j, x j - algebraMap k A (a j) ∈ I) (hd : I ^ d = ⊥) :
    ∃ f : A →ₗ[k] MvPowerSeries (Fin (Nat.card E.free)) k,
      ∀ a, MvPowerSeries.truncTotal d (f a) = 0 → a = 0 := by
  let u (j : E.free) := x j.val - algebraMap k A (a j.val)
  let e := (Finite.equivFin E.free).symm
  apply representatives I hd (u := u ∘ e) (fun j => hi (e j).val)
  rw [Set.range_comp, Equiv.range_eq_univ, Set.image_univ]
  exact parameters he x hx hy I hi hd

/-- The estimate of Lemma 12.2 (`lem:equations`) for the algebra
obtained by killing the equations and the terms of order at least d.
No finite-dimensionality hypothesis on the quotient is needed. -/
theorem dimension [Fintype σ] {A : Type} [CommRing A] [Algebra ℂ A] (I : Ideal A)
    {h : ℕ} {a : σ → ℂ} {E : Relations.System ℂ σ h}
    (he : E.At a) (x : σ → A) (hx : Algebra.adjoin ℂ (Set.range x) = ⊤)
    (hy : ∀ j, aeval x (E.poly j) = 0)
    (hi : ∀ j, x j - algebraMap ℂ A (a j) ∈ I) (hd : I ^ d = ⊥) :
    FiniteDimensional ℂ A ∧ Module.finrank ℂ A ≤ d ^ (h - 1) := by
  obtain ⟨f, hf⟩ := restrict I he x hx hy hi hd
  have hr : Nat.card E.free ≤ h - 1 := Nat.le_sub_one_of_lt E.bound
  let g := (Ranks.record hr d).comp f
  have hg : Function.Injective g := by
    apply (injective_iff_map_eq_zero g).mpr
    intro x hx
    exact hf _ (Ranks.trunc_zero hr hx)
  have ht := FiniteDimensional.of_injective g hg
  exact ⟨ht, by simpa using LinearMap.finrank_le_finrank_of_injective hg⟩

end
end SectionConjecture.LogBound.Equations.Jet
