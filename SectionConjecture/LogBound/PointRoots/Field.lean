import SectionConjecture.LogBound.ShutterRoots.Marking

/-!
# One finite field for the point roots and the stationary letters

Proof-OrdinaryRun §§1 and 9.2. Enlarge the prescribed moving field
while preserving the given embedding and primitive root.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PointRoots

noncomputable section

open OAI.NumberTheory.Transcendence Arith
open PadicSchanuel Encoding EncodingParameters VolumeComparison Puiseux
open ShutterRoots
open scoped Classical

variable {F : Type} [Field F] [NumberField F] {I : Type} [Finite I]
  (φ : F →+* qbar) {N D : ℕ}

/-- The target tuple can index both lists at once. The roots can be
chosen in advance to prescribe a specific marking in the algebraic closure. -/
theorem prescribed (E : IntermediateField ℚ qbar) [FiniteDimensional ℚ E]
    {ζ : qbar} (hζ : IsPrimitiveRoot ζ N) (hN : 0 < N) (hD : 0 < D)
    (g : EncodingParameters) (β θ : F) (y : I → F) (Y : I → qbar)
    (hY : ∀ i, Y i ^ N = φ (y i)) :
    ∃ K : IntermediateField ℚ qbar, FiniteDimensional ℚ K ∧ E ≤ K ∧
      ∃ (ι : F →+* K) (a : Marking N D g (ι β) (ι θ)) (P : I → K),
        (algebraMap K qbar).comp ι = φ ∧ algebraMap K qbar a.ζ = ζ ∧
        (∀ i, algebraMap K qbar (P i) = Y i) ∧ ∀ i, P i ^ N = ι (y i) := by
  obtain ⟨L, hL, he, _, X, _, hX⟩ := cover φ E Y
  obtain ⟨K, hK, hl, ι, a, hi, ha⟩ := exists_marking φ L hζ hN hD g β θ
  let P : I → K := fun i => ⟨X i, hl (X i).property⟩
  have hp (i : I) : algebraMap K qbar (P i) = Y i := hX i
  refine ⟨K, hK, he.trans hl, ι, a, P, hi, ha, hp, ?_⟩
  intro i
  apply (algebraMap K qbar).injective
  rw [map_pow, hp, hY]
  exact (DFunLike.congr_fun hi (y i)).symm

/-- Common and arc point constants can differ. Both lists use the
same marking of the stationary letters in the same coefficient field. -/
theorem paired (E : IntermediateField ℚ qbar) [FiniteDimensional ℚ E]
    {ζ : qbar} (hζ : IsPrimitiveRoot ζ N) (hN : 0 < N) (hD : 0 < D)
    (g : EncodingParameters) (β θ : F) (x y : I → F)
    (hx : ∀ i, x i ≠ 0) (hy : ∀ i, y i ≠ 0) :
    ∃ K : IntermediateField ℚ qbar, FiniteDimensional ℚ K ∧ E ≤ K ∧
      ∃ (ι : F →+* K) (a : Marking N D g (ι β) (ι θ)) (P Q : I → K),
        (algebraMap K qbar).comp ι = φ ∧ algebraMap K qbar a.ζ = ζ ∧
        (∀ i, P i ≠ 0) ∧ (∀ i, Q i ≠ 0) ∧
        (∀ i, P i ^ N = ι (x i)) ∧ ∀ i, Q i ^ N = ι (y i) := by
  let u : I ⊕ I → F := Sum.elim x y
  choose Y hY using fun i => IsAlgClosed.exists_pow_nat_eq (φ (u i)) hN
  obtain ⟨K, hK, he, ι, a, P, hi, ha, _, hp⟩ :=
    prescribed φ E hζ hN hD g β θ u Y hY
  have hn (j : I ⊕ I) : P j ≠ 0 := by
    intro h
    have hz := hp j
    rw [h, zero_pow hN.ne'] at hz
    have : u j = 0 := ι.injective (hz.symm.trans (map_zero ι).symm)
    cases j with
    | inl i => exact hx i this
    | inr i => exact hy i this
  exact ⟨K, hK, he, ι, a, fun i => P (.inl i), fun i => P (.inr i), hi, ha,
    fun i => hn _, fun i => hn _, fun i => hp (.inl i), fun i => hp (.inr i)⟩

end
end SectionConjecture.LogBound.PointRoots
