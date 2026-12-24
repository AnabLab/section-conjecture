import SectionConjecture.Phase2.HighScales

/-!
# Integral homomorphisms on the real height space

The first assertion of `lemma:real-calculus` in §2 of *The Abelian Zilber–Pink Conjecture*
(24 September 2026), for height norms. A height norm extends to real combinations of
points, and an integral homomorphism acts on these combinations with bounded operator norm.
-/

open SAV

namespace SectionConjecture.Phase2

open AV

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k]
  {G G' : AbVar k} {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup V'] [NormedSpace ℝ V']

/-- **Integral homomorphisms act boundedly on the height space**, §2, `lemma:real-calculus`
(`02-sequences.tex`, lines 32–49, and the first paragraph of the proof, lines 51–63), in
*The Abelian Zilber–Pink Conjecture* (24 September 2026). On large multiples the comparison
with an ample Weil height loses its additive error, so the square of a height norm is
comparable to the canonical height. Hence a height norm extends to the real height space
`G(k) ⊗ ℝ`, where it is comparable to the Néron–Tate norm: on each finite-dimensional span
this is the positive definiteness of the Néron–Tate pairing. Ample domination gives
`ĥ (g p) ≤ C ĥ p`, and this bound extends to real combinations of points. -/
theorem IsHeightNorm.exists_norm_sum_smul_map_le {h : G.Point k →+ V} (hh : IsHeightNorm h)
    {h' : G'.Point k →+ V'} (hh' : IsHeightNorm h') {g : G.Point k →+ G'.Point k}
    (hg : Represented g) :
    ∃ C : ℝ, ∀ {ι : Type} (t : Finset ι) (c : ι → ℝ) (p : ι → G.Point k),
      ‖∑ j ∈ t, c j • h' (g (p j))‖ ≤ C * ‖∑ j ∈ t, c j • h (p j)‖ := by
  sorry

end SectionConjecture.Phase2
