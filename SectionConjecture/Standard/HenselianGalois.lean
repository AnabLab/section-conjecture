import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import TauCeti.Topology.Algebra.Group.Profinite.ProP.Basic

/-!
# The Galois characterization of henselianity
-/

namespace SectionConjecture.Standard

/-- **Standard result.** The Galois characterization of henselianity, "if" direction, for a
torsion-free Sylow subgroup: if a Sylow pro-`q` subgroup `P` of `G_K` is torsion-free, not
isomorphic to `ℤ_q`, and has a nontrivial closed normal abelian subgroup `A`, then `K` carries a
henselian valuation with residue characteristic `≠ q` whose value group is not `q`-divisible.
L. Gitin, J. Koenigsmann and B. Stock, *The Galois characterisation of p-adically closed fields
— a modern perspective*, arXiv:2602.08095v2, Thm. 3.29, p. 48, after J. Koenigsmann, *Encoding
valuations in absolute Galois groups*, Fields Inst. Commun. 33 (2003), 107–132, and
A. J. Engler and A. Prestel, *Valued fields* (2005), §5.4. There the valuation is tamely
branching at `q` (Def. 3.28, p. 48), whose conditions (i) and (ii) are recorded here; being
torsion-free, `P` is none of the excluded groups `C₂` and `ℤ₂ ⋊ C₂`.

`P` is a Sylow pro-`q` subgroup in the sense of `TauCeti.IsProPSylow` (closed, pro-`q`, and
`[G : P U]` prime to `q` for every open normal `U`, Ribes–Zalesskii, *Profinite groups*, §2.3);
that module of TauCeti is not compiled at the pinned cache, so the conditions are spelled out.

Searched Mathlib, openai/math and the other pinned dependencies (TauCeti included) for
henselian valuations from absolute Galois groups, Koenigsmann and tamely branching valuations.
This needs further decomposition. -/
theorem exists_henselian_of_sylow (q : ℕ) [Fact q.Prime] (K M : Type) [Field K] [Field M]
    [Algebra K M] [IsAlgClosed M] [Algebra.IsAlgebraic K M] (P A : Subgroup Gal(M/K))
    (hPc : IsClosed (P : Set Gal(M/K))) (hPq : TauCeti.IsProP q P)
    (hPi : ∀ U : OpenNormalSubgroup Gal(M/K), ¬ q ∣ (P ⊔ U.toSubgroup).index)
    (hPt : ∀ g ∈ P, ∀ n : ℕ, n ≠ 0 → g ^ n = 1 → g = 1)
    (hPZ : IsEmpty (P ≃ₜ* Multiplicative ℤ_[q])) (hAP : A ≤ P)
    (hAc : IsClosed (A : Set Gal(M/K))) (hAn : ∀ g ∈ P, ∀ a ∈ A, g * a * g⁻¹ ∈ A)
    (hAa : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a) (hA : A ≠ ⊥) :
    ∃ V : ValuationSubring K, HenselianLocalRing V ∧ (q : IsLocalRing.ResidueField V) ≠ 0 ∧
      ∃ x : K, x ≠ 0 ∧ ∀ y : K, V.valuation x ≠ V.valuation y ^ q := by
  sorry

end SectionConjecture.Standard
