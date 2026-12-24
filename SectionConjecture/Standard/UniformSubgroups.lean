import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Instances.Matrix
import SectionConjecture.Foundations.CongruenceSubgroups
import SectionConjecture.Foundations.UniformGroups

/-!
# Uniform subgroups of closed subgroups of `GL_d(ℤ_p)`

Used in §5 of the draft (`sec:metrotower`, splitglobal.tex l.297–299): "Choose `P = p^u T ⋊ H`
with `u ≥ 1` and `H` an open normal uniform pro-`p` subgroup of `G` acting trivially modulo
`p^{u+1}`. Such subgroups exist arbitrarily deep [ardakov]."
-/

namespace SectionConjecture.Standard

open SectionConjecture.Congruence

/-- A closed subgroup `G` of `GL_d(ℤ_p)` has open normal uniform subgroups inside every
congruence subgroup. J. D. Dixon, M. P. F. du Sautoy, A. Mann and D. Segal, *Analytic pro-`p`
groups*, 2nd ed., Cambridge University Press, 1999: `GL_d(ℤ_p)` is a compact `p`-adic analytic
group and so is its closed subgroup `G` (Chapter 9: closed subgroups of `p`-adic analytic
groups are analytic); a compact `p`-adic analytic group has an open normal uniform subgroup `U`
(Theorem 8.32); and the subgroups `U^{p^k}` are again uniform, open and characteristic in `U`
(Chapter 4), so they are normal in `G` and lie in any given congruence subgroup for large `k`.
The draft cites K. Ardakov and K. A. Brown, *Ring-theoretic properties of Iwasawa algebras: a
survey*, Doc. Math., Extra Volume, 2006 (`[ardakov]`).

The proof here is direct. For `n ≥ 2` the classes modulo `p` of the elements `1 + p^n X` of `G`
form a set `L_n ⊆ M_d(𝔽_p)` with `L_n ⊆ L_{n+1}` (take `p`-th powers). These sets stabilise from
some level `N ≥ m` on, and then `G ∩ Γ_N` is uniform (`Congruence.isUniform_of_stable`). -/
theorem exists_uniform_subgroup_le_congruence (p : ℕ) [Fact p.Prime] (d : ℕ)
    (G : Subgroup (Matrix (Fin d) (Fin d) ℤ_[p])ˣ)
    (hG : IsClosed (G : Set (Matrix (Fin d) (Fin d) ℤ_[p])ˣ)) (m : ℕ) :
    ∃ H : Subgroup ↥G, IsOpen (H : Set ↥G) ∧ H.Normal ∧ IsUniform p H ∧
      ∀ h ∈ H, ∀ i j,
        (p : ℤ_[p]) ^ m ∣ ((h : (Matrix (Fin d) (Fin d) ℤ_[p])ˣ).val - 1) i j := by
  classical
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let L : ℕ → Set (Matrix (Fin d) (Fin d) (ZMod p)) := fun n => {Y | ∃ x ∈ G, HasClass n x Y}
  have hLmono : ∀ n, 2 ≤ n → L n ⊆ L (n + 1) := by
    rintro n hn Y ⟨x, hx, hY⟩
    exact ⟨x ^ p, G.pow_mem hx p, hY.pow_p hn⟩
  let c : ℕ →o Set (Matrix (Fin d) (Fin d) (ZMod p)) :=
    ⟨fun n => L (n + 2), monotone_nat_of_le_succ fun n => hLmono (n + 2) (by omega)⟩
  obtain ⟨n₀, hn₀⟩ :=
    wellFoundedGT_iff_monotone_chain_condition.1 Finite.to_wellFoundedGT c
  have hstab : ∀ n, n₀ + 2 + m ≤ n → L n = L (n₀ + 2 + m) := by
    intro n hn
    have h1 : L (n₀ + 2) = L (n - 2 + 2) := hn₀ (n - 2) (by omega)
    have h2 : L (n₀ + 2) = L (n₀ + m + 2) := hn₀ (n₀ + m) (by omega)
    rw [show n - 2 + 2 = n by omega] at h1
    rw [show n₀ + m + 2 = n₀ + 2 + m by omega] at h2
    rw [← h1, h2]
  refine ⟨(congruenceSubgroup p d (n₀ + 2 + m)).comap G.subtype,
    (isOpen_congruenceSubgroup _).preimage continuous_subtype_val,
    Subgroup.Normal.comap inferInstance _, isUniform_of_stable G hG (by omega) hstab, ?_⟩
  intro h hh i j
  exact IsCong.iff_dvd.1 (IsCong.mono (by omega) hh) i j

end SectionConjecture.Standard
