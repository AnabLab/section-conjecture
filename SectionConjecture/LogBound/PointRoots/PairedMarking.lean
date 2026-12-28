import SectionConjecture.LogBound.PointRoots.PrescribedPoint

/-!
# Keep both prescribed endpoint markings in the field of the stationary roots

Proof-OrdinaryRun §§1 and 9.2. Complete the two partial markings before
adjoining the roots of the stationary letters. This preserves the chosen
root at each designated slot even when the two lists of powers differ.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PointRoots

open OAI.NumberTheory.Transcendence Arith Groups
open PadicSchanuel Encoding EncodingParameters TorusActions

variable {F I J : Type} [Field F] [NumberField F] [Finite I] {N D : ℕ}

/-- All choices of roots on the two selected sublists survive extension
to a single number field. The stationary letters use the prescribed
primitive root, independently of the completion on the other slots. -/
theorem paired_marking (φ : F →+* qbar) (E : IntermediateField ℚ qbar)
    [FiniteDimensional ℚ E] (x : Bool → I → qbar) (hx : ∀ s i, x s i ≠ 0)
    (sel : J ↪ I) {y : Bool → J → qbarˣ} (T : ∀ s, Endpoint N (y s))
    (hy : ∀ s j, (y s j).val = x s (sel j))
    {ζ : qbar} (hζ : IsPrimitiveRoot ζ N) (hN : 0 < N) (hD : 0 < D)
    (G : EncodingParameters) (β θ : F) :
    ∃ K : IntermediateField ℚ qbar, FiniteDimensional ℚ K ∧ E ≤ K ∧
      ∃ (ι : F →+* K) (U : ShutterRoots.Marking N D G (ι β) (ι θ)) (P : Bool → I → K),
        (algebraMap K qbar).comp ι = φ ∧ algebraMap K qbar U.ζ = ζ ∧
        (∀ s j, algebraMap K qbar (P s (sel j)) = ((T s).r j).val) ∧
        (∀ s i, P s i ≠ 0) ∧ ∀ s i, algebraMap K qbar (P s i ^ N) = x s i := by
  choose Y power selected using fun s => complete_roots (x s) sel hN (T s) (hy s)
  obtain ⟨L, hL, he, _, Z, _, hz⟩ := ShutterRoots.cover φ E (Function.uncurry Y)
  obtain ⟨K, hK, hl, ι, U, hi, hu⟩ := ShutterRoots.exists_marking φ L hζ hN hD G β θ
  let P : Bool → I → K := fun s i => ⟨Z (s, i), hl (Z (s, i)).property⟩
  have hp (s i) : algebraMap K qbar (P s i) = Y s i := hz (s, i)
  have pow (s i) : algebraMap K qbar (P s i ^ N) = x s i := by
    rw [map_pow, hp, power]
  refine ⟨K, hK, he.trans hl, ι, U, P, hi, hu,
    fun s j => (hp s _).trans (selected s j), ?_, pow⟩
  intro s i h
  apply hx s i
  rw [← pow, h, zero_pow hN.ne', map_zero]

end SectionConjecture.LogBound.PointRoots
