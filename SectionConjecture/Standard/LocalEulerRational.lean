import Mathlib.FieldTheory.AbsoluteGaloisGroup
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.RepresentationTheory.Homological.ContCohomology.Basic
import SectionConjecture.Standard.LocalEulerLattice

/-!
# Tate's local Euler characteristic formula, rationally

Let `k` be a finite extension of `ℚ_p` and `H = G_L` an open subgroup of `G_k`, for a finite
extension `L` of `k`, so that `[L : ℚ_p] = [G_k : H] [k : ℚ_p]`. For a finite dimensional
continuous `ℚ_p`-representation `W` of `G_L`,
`dim H⁰(L, W) - dim H¹(L, W) + dim H²(L, W) = -[L : ℚ_p] dim W`
(`finrank_continuousCohomology_one_eq_of_isOpen`).

The draft uses this for `W = V_p J`, the rational Tate module of the Jacobian of a curve over `L`,
whose `H⁰` and `H²` vanish (draft §5, splitglobal.tex l.372–374, "The local Euler characteristic
formula gives dimension `2 dim(J_n) [L_{j,w} : ℚ_p]`").
-/

namespace SectionConjecture.Standard

/-- **Standard result.** Tate's local Euler characteristic formula for `ℚ_p`-coefficients. Let
`k` be a finite extension of `ℚ_p`, `H` an open subgroup of `G_k` (the absolute Galois group of a
finite extension `L` of `k`, with `[L : k] = [G_k : H]`), and `W` a finite dimensional continuous
`ℚ_p`-representation of `H`. Then
`dim H¹(H, W) = dim H⁰(H, W) + dim H²(H, W) + [G_k : H] [k : ℚ_p] dim W`, that is,
`χ(L, W) = -[L : ℚ_p] dim W`.

For finite `p`-primary coefficients `A` this is `#H⁰ · #H² / #H¹ = |#A|_L`: J. Neukirch,
A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Springer, 2008, Theorem 7.3.1;
J.-P. Serre, *Galois Cohomology*, Ch. II, §5.7, Theorem 5; J. S. Milne, *Arithmetic Duality
Theorems*, 2nd ed., Theorem I.2.8. For `ℚ_p`-coefficients pass to the limit over `T/p^m` for an
`H`-stable lattice `T` of `W` and tensor with `ℚ` (J. Tate, *Relations between `K₂` and Galois
cohomology*, Invent. Math. 36 (1976), 257–274, §2; U. Jannsen, *Continuous étale cohomology*,
Math. Ann. 280 (1988), 207–245, §2): the groups `Hⁱ(H, T)` are finitely generated over `ℤ_p` and
`Hⁱ(H, W) = Hⁱ(H, T) ⊗ ℚ_p`, and the ranks are read off from the orders of `Hⁱ(H, T/p^m)` for
large `m`.

Searched Mathlib, TauCeti and openai/math for a Lean proof: none has the Euler characteristic
formula for `ℓ`-adic coefficients. The project has it for finite modules
(`Standard.card_continuousCohomology_one_padic`, `Standard/LocalGaloisCohomology.lean`, and the
port `Ported/TauCeti/Euler/`), and for the Tate module of an abelian variety in integral form
(`Standard.finrank_tateRep_H1_eq`, `Standard/TateH1Rank.lean`). This needs further
decomposition. -/
theorem finrank_continuousCohomology_one_eq_of_isOpen (p : ℕ) [Fact p.Prime]
    (k : Type) [Field k] [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    (H : Subgroup (Field.absoluteGaloisGroup k))
    (hH : IsOpen (H : Set (Field.absoluteGaloisGroup k)))
    (W : TopRep.{0} ℚ_[p] H) [FiniteDimensional ℚ_[p] W.V] [T2Space W.V]
    (hWc : Continuous fun x : H × W.V ↦ W.ρ x.1 x.2) :
    Module.finrank ℚ_[p] (continuousCohomology 1 W) =
      Module.finrank ℚ_[p] (continuousCohomology 0 W) +
        Module.finrank ℚ_[p] (continuousCohomology 2 W) +
          H.index * Module.finrank ℚ_[p] k * Module.finrank ℚ_[p] W.V := by
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  obtain ⟨L, _, _, _, e, hL⟩ := exists_galoisEquiv_of_isOpen_finrank k H hH
  let : Algebra ℚ_[p] L := ((algebraMap k L).comp (algebraMap ℚ_[p] k)).toAlgebra
  have : IsScalarTower ℚ_[p] k L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : FiniteDimensional ℚ_[p] L := Module.Finite.trans k L
  let φ : Field.absoluteGaloisGroup L →ₜ* H := ContinuousMonoidHom.toContinuousMonoidHom e
  let W' := TopRep.res (φ : Field.absoluteGaloisGroup L →* H) W
  have : FiniteDimensional ℚ_[p] W'.V := inferInstanceAs (FiniteDimensional ℚ_[p] W.V)
  have : T2Space W'.V := inferInstanceAs (T2Space W.V)
  have hc : Continuous fun x : Field.absoluteGaloisGroup L × W'.V ↦ W'.ρ x.1 x.2 :=
    hWc.comp ((e.continuous.comp continuous_fst).prodMk continuous_snd)
  obtain ⟨E₀⟩ := nonempty_linearEquiv_continuousCohomology_res e W 0
  obtain ⟨E₁⟩ := nonempty_linearEquiv_continuousCohomology_res e W 1
  obtain ⟨E₂⟩ := nonempty_linearEquiv_continuousCohomology_res e W 2
  have : Module.Free ℚ_[p] k := Module.Free.of_divisionRing ℚ_[p] k
  have : Module.Free k L := Module.Free.of_divisionRing k L
  have hkL : Module.finrank ℚ_[p] L = H.index * Module.finrank ℚ_[p] k := by
    rw [← Module.finrank_mul_finrank ℚ_[p] k L, hL, mul_comm]
  rw [E₀.finrank_eq, E₁.finrank_eq, E₂.finrank_eq]
  exact (finrank_continuousCohomology_one_eq_absolute p L W' hc).trans (by rw [hkL])

end SectionConjecture.Standard
