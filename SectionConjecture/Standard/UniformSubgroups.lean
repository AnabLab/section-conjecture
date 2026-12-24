import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Instances.Matrix
import SectionConjecture.Foundations.UniformGroups

/-!
# Uniform subgroups of closed subgroups of `GL_d(ℤ_p)`

Used in §5 of the draft (`sec:metrotower`, splitglobal.tex l.297–299): "Choose `P = p^u T ⋊ H`
with `u ≥ 1` and `H` an open normal uniform pro-`p` subgroup of `G` acting trivially modulo
`p^{u+1}`. Such subgroups exist arbitrarily deep [ardakov]."
-/

namespace SectionConjecture.Standard

/-- **Standard result.** A closed subgroup `G` of `GL_d(ℤ_p)` has open normal uniform subgroups
inside every congruence subgroup. J. D. Dixon, M. P. F. du Sautoy, A. Mann and D. Segal,
*Analytic pro-`p` groups*, 2nd ed., Cambridge University Press, 1999: `GL_d(ℤ_p)` is a compact
`p`-adic analytic group and so is its closed subgroup `G` (Chapter 9: closed subgroups of
`p`-adic analytic groups are analytic); a compact `p`-adic analytic group has an open normal
uniform subgroup `U` (Theorem 8.32); and the subgroups `U^{p^k}` are again uniform, open and
characteristic in `U` (Chapter 4), so they are normal in `G` and lie in any given congruence
subgroup for large `k`. The draft cites K. Ardakov and K. A. Brown, *Ring-theoretic
properties of Iwasawa algebras: a survey*, Doc. Math., Extra Volume, 2006 (`[ardakov]`).

Searched Mathlib, TauCeti, openai/math and the other pinned dependencies for uniform or
powerful pro-`p` groups and Lazard's theory: none has them. -/
theorem exists_uniform_subgroup_le_congruence (p : ℕ) [Fact p.Prime] (d : ℕ)
    (G : Subgroup (Matrix (Fin d) (Fin d) ℤ_[p])ˣ)
    (hG : IsClosed (G : Set (Matrix (Fin d) (Fin d) ℤ_[p])ˣ)) (m : ℕ) :
    ∃ H : Subgroup ↥G, IsOpen (H : Set ↥G) ∧ H.Normal ∧ IsUniform p H ∧
      ∀ h ∈ H, ∀ i j,
        (p : ℤ_[p]) ^ m ∣ ((h : (Matrix (Fin d) (Fin d) ℤ_[p])ˣ).val - 1) i j := by
  sorry

end SectionConjecture.Standard
