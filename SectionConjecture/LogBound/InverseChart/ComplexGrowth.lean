import SectionConjecture.LogBound.InverseChart.Growth
import SectionConjecture.LogBound.MovingGates.RadialDifferential

/-!
# All complex embeddings of the field of definition

Trperiod 779–795. Extend each complex embedding through the field
containing the chart. Take the maximum over the embeddings of the
finite field after descending the coefficients.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.InverseChart

open MvPowerSeries Real

variable {k R σ ι : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
  [CommRing R] [Algebra k R] [Fintype σ] [Finite ι] {q : R →ₐ[k] k} {u : σ → R}
  {b : Parameters q u} {l : ι → Regular q} (D : ArithmeticChart b l)
  {f : R →ₐ[k] b.Series} (hf : b.IsInverse f) (a : k)
  {F : IntermediateField ℚ k} [NumberField F]

include D hf in
theorem ArithmeticChart.complex_growth
    (g : ι → MvPowerSeries b.J F)
    (hg : ∀ i, scale b.J a (f (l i).den) * MvPowerSeries.map F.val.toRingHom (g i) =
      scale b.J a (f (l i).num)) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (e : F →ₐ[ℚ] ℂ) (i : ι) (d : b.J →₀ ℕ), 0 < d.degree →
      ‖e (coeff d (g i))‖ ≤ exp (L * d.degree) := by
  have ha (e : F →ₐ[ℚ] ℂ) : ∃ L : ℝ, ∀ i d, 0 < Finsupp.degree d →
      ‖e (coeff d (g i))‖ ≤ exp (L * d.degree) := by
    let : Algebra F ℂ := e.toRingHom.toAlgebra
    have := Algebra.IsAlgebraic.tower_top (K := ℚ) (A := k) F
    let z := IsAlgClosed.lift (R := F) (S := k) (M := ℂ)
    obtain ⟨L, _, hL⟩ := D.growth (NumberField.place z.toRingHom) hf a
    refine ⟨L, fun i d hd => ?_⟩
    have h := hL i _ (hg i) d hd
    rw [coeff_map] at h
    change ‖z (algebraMap F k (coeff d (g i)))‖ ≤ _ at h
    rw [z.commutes] at h
    exact h
  choose L hL using ha
  obtain ⟨B, hB⟩ := Finite.exists_le L
  exact ⟨max B 0, le_max_right .., fun e i d hd =>
    (hL e i d hd).trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      ((hB e).trans (le_max_left ..)) (Nat.cast_nonneg _)))⟩

end SectionConjecture.LogBound.InverseChart
