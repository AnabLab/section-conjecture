import SectionConjecture.LogBound.InverseChart.UniformChart
import SectionConjecture.LogBound.LocalSplitting.ReceiverBounds

/-!
# Uniform control of the full Taylor lift at an observed place

Fix algebra generators before applying the compact chart bound.
The centred family also generates the image of every regular function,
as needed for the continuation of the receiver along the base leg.
Only the observed archimedean value of the slope is replaced.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.LocalSplitting.Receiver

open OAI.NumberTheory.Transcendence Arith VolumeComparison Puiseux
open PeriodBounds HodgeBounds CompositeHeights
open MvPowerSeries MarkedCharts Real OnChart
open scoped Classical

private def observedSlope (D : Airy qbar) (ι : qbar →+* ℂ) {M : ℝ} (hM : 0 ≤ M) :
    Airy qbar where
  val v := if v = Emb.ofCompleted none ι then M else D v
  nonneg v := by split <;> first | exact hM | exact D.nonneg v
  light := by
    apply (D.light.add (Emb.light_arch M)).of_nonneg_of_le
    · intro v
      split <;> first | exact hM | exact D.nonneg v
    · intro v
      split
      · subst v
        change M ≤ D (Emb.ofCompleted none ι) + (Emb.ofCompleted none ι).arch M
        rw [Emb.arch, ite_eq_left (by rfl)]
        exact le_add_of_nonneg_left (D.nonneg _)
      · exact le_add_of_nonneg_right (v.arch_nonneg hM)

variable {k R I Z T U : Type} [Field k] [CommRing R] [Algebra (MvPolynomial I k) R]
  [Algebra.Etale (MvPolynomial I k) R] [Fintype I] [Fintype Z] [Finite T]
  [TopologicalSpace U] (x : U → R →+* ℂ) {P : Set U} (hP : IsCompact P)
  (hx : ∀ a, ContinuousOn (fun t => x t a) P) (η : I → Option Z) (entry : T → R)

include hP hx in
private theorem compact_coefficients :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (q : R →+* qbar) (f : Lift k q η) (ι : qbar →+* ℂ),
      (∃ t ∈ P, ι.comp q = x t) → ∀ j (d : Z →₀ ℕ), d ≠ 0 →
        (Emb.ofCompleted none ι).abv (coeff d (f.map (entry j))) ≤ exp (M * d.degree) := by
  let A := Σ q : R →+* qbar, Lift k q η × {ι : qbar →+* ℂ // ∃ t ∈ P, ι.comp q = x t}
  let F : A → R →+* MvPowerSeries Z qbar := fun a => a.2.1.map
  let v : A → AbsoluteValue qbar ℝ := fun a => (Emb.ofCompleted none a.2.2.val).abv
  have hb (r : R) : ∃ B : ℝ, ∀ a, v a (constantCoeff (F a r)) ≤ B := by
    obtain ⟨B, h⟩ := hP.exists_bound_of_continuousOn (hx r)
    refine ⟨B, ?_⟩
    rintro ⟨q, f, ι, t, ht, e⟩
    change (Emb.ofCompleted none ι).abv (constantCoeff (f.map r)) ≤ B
    rw [← Emb.norm_cHom, Emb.cHom_ofCompleted, show constantCoeff (f.map r) = q r
      from RingHom.congr_fun f.through.2 r, ← RingHom.comp_apply, e]
    exact h t ht
  obtain ⟨M, hM, h⟩ := InverseChart.uniform_chart (k := k) F v η entry
    (fun a => a.2.1.onChart.ground) (fun a i => by
      refine ⟨a.1 (coord k R i), ?_⟩
      simpa [F, base, coord] using RingHom.congr_fun a.2.1.through.1 (MvPolynomial.X i)) hb
  exact ⟨M, hM, fun q f ι ht => h ⟨q, f, ι, ht⟩⟩

private theorem centred_bound {J : Type} (u : J → R) {M : ℝ} (hM : 0 ≤ M)
    (v : Emb qbar) (f : R →+* MvPowerSeries Z qbar)
    (bound : ∀ j (d : Z →₀ ℕ), d ≠ 0 → v.abv (coeff d (f (u j))) ≤ exp (M * d.degree))
    (i : Z ⊕ J) (d : Z →₀ ℕ) :
    v.abv (coeff d (centred (tuple f u) i)) ≤ exp (M * d.degree) := by
  by_cases hd : d = 0
  · subst d
    rw [coeff_zero_eq_constantCoeff_apply, centred_zero, map_zero]
    exact (exp_pos _).le
  simp only [centred, map_sub, coeff_C, ite_eq_right hd, sub_zero]
  rcases i with i | i
  · change v.abv (coeff d (X i : MvPowerSeries Z qbar)) ≤ _
    rw [coeff_X]
    split
    · rw [map_one]
      exact one_le_exp (by positivity)
    · rw [map_zero]
      exact (exp_pos _).le
  · exact bound i d hd

include hP hx in
set_option maxHeartbeats 400000 in
/-- One slope cap at every observed member of the compact family. Each
lift keeps a full arithmetic control, including its coefficient field. -/
theorem compact_control :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (q : R →+* qbar) (f : Lift k q η) (ι : qbar →+* ℂ),
      (∃ t ∈ P, ι.comp q = x t) →
      ∃ D : Control f.map entry, D.slope (Emb.ofCompleted none ι) ≤ M := by
  let := Fintype.ofFinite T
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := MvPolynomial I k) (A := R)
  let u : s ⊕ T → R := Sum.elim Subtype.val entry
  have hu : Algebra.adjoin (MvPolynomial I k) (Set.range u) = ⊤ := by
    refine top_unique (hs ▸ Algebra.adjoin_le ?_)
    exact fun a ha => Algebra.subset_adjoin ⟨.inl ⟨a, ha⟩, rfl⟩
  obtain ⟨M, hM, uniform⟩ := compact_coefficients (k := k) x hP hx η u
  refine ⟨M, hM, ?_⟩
  intro q f ι hit
  obtain ⟨S, hS⟩ := f.onChart.system u hu
  let w := centred (tuple f.map u)
  obtain ⟨K, D, hK, hm, hb⟩ := system_bound hS (centred_zero _)
  have cost (v : Emb qbar) (i : Z ⊕ (s ⊕ T)) (d : Z →₀ ℕ) :
      v.abv (coeff d (w i)) ≤ exp (observedSlope D ι hM v * d.degree) := by
    change _ ≤ exp ((if v = Emb.ofCompleted none ι then M else D v) * d.degree)
    split
    · subst v
      exact centred_bound u hM _ f.map (uniform q f ι hit) i d
    · exact hb v i d
  refine ⟨⟨_, w, centred_zero _, fun r => ?_, fun j => ⟨.inr (.inr j), rfl⟩,
    K, hK, observedSlope D ι hM, hm, cost⟩, ?_⟩
  · have he : Algebra.adjoin qbar (Set.range (tuple f.map u)) ≤
        Algebra.adjoin qbar (Set.range w) := by
      apply Algebra.adjoin_le
      rintro _ ⟨i, rfl⟩
      let A := Algebra.adjoin qbar (Set.range w)
      have hw : w i ∈ A := Algebra.subset_adjoin (Set.mem_range_self i)
      have hc : C (constantCoeff (tuple f.map u i)) ∈ A := A.algebraMap_mem _
      exact (sub_add_cancel _ _ : w i + _ = tuple f.map u i) ▸ A.add_mem hw hc
    exact he (f.onChart.mem u hu r)
  · change (if Emb.ofCompleted none ι = Emb.ofCompleted none ι then M else D (Emb.ofCompleted none ι)) ≤ M
    rw [ite_eq_left rfl]

end SectionConjecture.LogBound.LocalSplitting.Receiver
