import SectionConjecture.LogBound.RelativeHeight.Uniform

/-!
# Height comparison on a fixed principal open

The original coordinates of the affine model of §11 also control
any fixed list of rational functions on a common principal open.
This gives the first comparison for the undivided tuple in
Lemma 12.2 (`lem:equations`). The height of the original affine
coordinates relative to the varying cover base is a separate cost.
-/

open Filter OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags

namespace SectionConjecture.LogBound.Specialization

open RelativeHeight

noncomputable section

variable {k R K σ τ : Type} [Field k] [CommRing R] [Algebra k R] [Field K]
  [CharZero K] [Algebra.IsAlgebraic ℚ K] [Algebra k K] {U : Ultrafilter ℕ}
  {v : σ → R} {b : ℕ → ℝ} {w : τ → R} {d : R}

/-- Regular functions of controlled coordinates also have controlled
height. This holds in the presence of arbitrary algebraic relations. -/
theorem regular (f : ℕ → R →ₐ[k] K) (hb : ∀ i, 1 ≤ b i)
    (hv : ∀ j, Controlled b (seqGerm U (fun i => f i (v j))))
    {r : R} (hr : r ∈ Algebra.adjoin k (Set.range v)) :
    Controlled b (seqGerm U (fun i => f i r)) := by
  let g := (Germ.coeRingHom U.toFilter).comp (AlgHom.pi f).toRingHom
  change g r ∈ field U K hb
  induction hr using Algebra.adjoin_induction with
  | mem x hx => obtain ⟨j, rfl⟩ := hx; exact hv j
  | algebraMap a =>
    have he : g (algebraMap k R a) = constGerm U (algebraMap k K a) := by
      apply Germ.coe_eq.mpr
      exact Eventually.of_forall fun i => (f i).commutes a
    rw [he]
    exact constant hb U _
  | add x y _ _ hx hy => rw [map_add]; exact (field U K hb).add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact (field U K hb).mul_mem hx hy

/-- A single denominator is allowed, with no lower bound on its
size at any individual place. -/
theorem fractions (f : ℕ → R →ₐ[k] K) (hb : ∀ i, 1 ≤ b i)
    (hv : ∀ j, Controlled b (seqGerm U (fun i => f i (v j))))
    (hd : d ∈ Algebra.adjoin k (Set.range v))
    (hw : ∀ j, w j * d ∈ Algebra.adjoin k (Set.range v))
    (hne : ∀ i, f i d ≠ 0) (j : τ) :
    Controlled b (seqGerm U (fun i => f i (w j))) := by
  have he : seqGerm U (fun i => f i (w j)) =
      seqGerm U (fun i => f i (w j * d)) / seqGerm U (fun i => f i d) := by
    apply Germ.coe_eq.mpr
    exact Eventually.of_forall fun i => (eq_div_iff (hne i)).mpr (map_mul (f i) _ _).symm
  rw [he]
  exact (field U K hb).div_mem (regular f hb hv (hw j)) (regular f hb hv hd)

/-- Uniformity in all specializations into a single field. -/
theorem fixed [Finite σ] [Finite τ] (hd : d ∈ Algebra.adjoin k (Set.range v))
    (hw : ∀ j, w j * d ∈ Algebra.adjoin k (Set.range v)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ f : R →ₐ[k] K, f d ≠ 0 →
      1 + affineHeight (f ∘ w) ≤ C * (1 + affineHeight (f ∘ v)) := by
  let I := {f : R →ₐ[k] K // f d ≠ 0}
  let h (i : I) := 1 + affineHeight (i.val ∘ v)
  have hh (i) : 1 ≤ h i := le_add_of_nonneg_right (affineHeight_nonneg _)
  have hc (U : Ultrafilter ℕ) (a : ℕ → I) (j) :
      Controlled (h ∘ a) (seqGerm U (fun n => (a n).val (w j))) := by
    refine fractions (fun n => (a n).val) (fun n => hh (a n)) ?_ hd hw (fun n => (a n).property) j
    apply (tuple (fun n => (a n).val ∘ v)).mpr
    refine ⟨1, zero_le_one, Eventually.of_forall fun n => ?_⟩
    rw [one_mul]
    exact le_add_of_nonneg_left zero_le_one
  obtain ⟨C, hC, he⟩ := uniform (fun i : I => i.val ∘ w) h hh hc
  exact ⟨C, hC, fun f hf => he ⟨f, hf⟩⟩

/-- One constant, even when the fields of the specialized points vary. -/
theorem compare [CharZero k] [Algebra.IsAlgebraic ℚ k] [Finite σ] [Finite τ]
    (hd : d ∈ Algebra.adjoin k (Set.range v))
    (hw : ∀ j, w j * d ∈ Algebra.adjoin k (Set.range v)) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {L : Type} [Field L] [CharZero L] [Algebra.IsAlgebraic ℚ L] [Algebra k L]
        (f : R →ₐ[k] L), f d ≠ 0 →
        1 + affineHeight (f ∘ w) ≤ C * (1 + affineHeight (f ∘ v)) := by
  have := Algebra.IsAlgebraic.trans ℚ k (AlgebraicClosure k)
  obtain ⟨C, hc, he⟩ := fixed (K := AlgebraicClosure k) hd hw
  refine ⟨C, hc, ?_⟩
  intro L _ _ _ _ f h
  have := Algebra.IsAlgebraic.tower_top (K := ℚ) (A := L) k
  let g := IsAlgClosed.lift (R := k) (S := L) (M := AlgebraicClosure k)
  have h' := he (g.comp f) ((map_ne_zero_iff g g.injective).mpr h)
  change 1 + affineHeight (fun i => g ((f ∘ w) i)) ≤
    C * (1 + affineHeight (fun i => g ((f ∘ v) i))) at h'
  rwa [affineHeight_map, affineHeight_map] at h'

end
end SectionConjecture.LogBound.Specialization
