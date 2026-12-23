import SectionConjecture.LogBound.RelativeHeight.Transfer

/-!
# A uniform height comparison for a fixed multiple

The proof of Lemma 12.2 (`lem:equations`) needs a constant for
duplication that applies at every step of the tower. Otherwise
one could choose a sequence violating all such constants. The
fixed open and the group equation pass to the ultrapower, where
tangent injectivity and the polynomial root estimate give the
contradiction.
-/

open SAV MvPolynomial
open Filter Real OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags

namespace SectionConjecture.LogBound.RelativeHeight

noncomputable section

variable {K : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
  {U : Ultrafilter ℕ} {b : ℕ → ℝ}

open AV Vertical Division

/-- Turn an entrywise criterion along sequences into a single
linear bound. The constant may be taken at least one. -/
theorem uniform {ι : Type*} {σ : Type} [Finite σ] (x : ι → σ → K)
    (h : ι → ℝ) (hh : ∀ i, 1 ≤ h i)
    (hc : ∀ (U : Ultrafilter ℕ) (a : ℕ → ι) (j : σ),
      Controlled (h ∘ a) (seqGerm U (fun n => x (a n) j))) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ i, 1 + affineHeight (x i) ≤ C * h i := by
  by_contra! hn
  choose a ha using fun n : ℕ => hn (1 + n) (by simp)
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  obtain ⟨C, _, he⟩ := (tuple (x ∘ a)).mp (hc U a)
  have ht : Tendsto (fun n : ℕ => (n : ℝ)) U.toFilter atTop :=
    tendsto_natCast_atTop_atTop.mono_left (Ultrafilter.of_le _)
  obtain ⟨n, h₁, h₂⟩ := (he.and (ht.eventually (eventually_ge_atTop C))).exists
  have hp : 0 ≤ h (a n) := zero_le_one.trans (hh _)
  apply (ha n).not_ge
  rw [add_mul, one_mul]
  exact add_le_add (hh _) (h₁.trans (mul_le_mul_of_nonneg_right h₂ hp))

variable {k σ : Type} [Field k] [Algebra k K] {G : AbVar k} {O : OriginChart G}
  {u : σ → O.R} {n : ℕ} {V : Family G n} {s : V.Normalized O} {F : Formula k σ n}

/-- A fixed formula on one chart and one ambient algebraic extension
field. No compactness of the chart or height lower bound is needed. -/
theorem fixed (ρ : Type) [Finite ρ] [Finite σ] {D : ℕ} (hD : 0 < D) (hF : Formula.Computes s u D F)
    (hu : Algebra.adjoin k (Set.range u) = ⊤) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ q p : Tuple O ρ n K, IsUnit (aeval (q.q ∘ u) F.den) →
      Maps s D q p →
      1 + affineHeight (q.entries u) ≤ C * (1 + affineHeight (p.entries u)) := by
  let ι := {t : Tuple O ρ n K × Tuple O ρ n K //
    IsUnit (aeval (t.1.q ∘ u) F.den) ∧ Maps s D t.1 t.2}
  let x (t : ι) := t.val.1.entries u
  let y (t : ι) := t.val.2.entries u
  let h (t : ι) := 1 + affineHeight (y t)
  have hh (t : ι) : 1 ≤ h t := le_add_of_nonneg_right (affineHeight_nonneg _)
  suffices hs : ∀ (U : Ultrafilter ℕ) (a : ℕ → ι) (j : Slots σ ρ n),
      Controlled (h ∘ a) (seqGerm U (fun n => x (a n) j)) by
    obtain ⟨C, hc, he⟩ := uniform x h hh hs
    exact ⟨C, hc, fun q p hq hp => he ⟨(q, p), hq, hp⟩⟩
  intro U a j
  have hy : ∀ l, Controlled (h ∘ a) (seqGerm U (fun n => y (a n) l)) := by
    apply (tuple (y ∘ a)).mpr
    refine ⟨1, zero_le_one, Eventually.of_forall fun n => ?_⟩
    rw [one_mul]
    exact le_add_of_nonneg_left zero_le_one
  exact reverse hD hF hu (fun n => (a n).val.1) (fun n => (a n).val.2)
    (fun n => (a n).property.1) (fun n => (a n).property.2) (fun n => hh (a n)) hy j

end
end SectionConjecture.LogBound.RelativeHeight
