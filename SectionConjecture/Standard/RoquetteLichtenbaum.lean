import Mathlib.NumberTheory.Padics.PadicNumbers
import SectionConjecture.Curves.Places
import SectionConjecture.Standard.ObstructionSplitting
import SectionConjecture.Standard.ObstructionSurjective
import TauCeti.Algebra.CentralSimple.Index

/-!
# The theorem of Roquette and Lichtenbaum on the relative Brauer group of a p-adic curve

Let `K` be the function field of a smooth proper geometrically integral curve `X` over a finite
extension `k` of `ℚ_p`. The kernel of `Br(k) → Br(K)` consists of the classes whose order divides
the index of `X`, the greatest common divisor of the degrees of the closed points of `X`. That
these classes lie in the kernel is `isSplittingField_of_forall_index_dvd_degree`.

The proof combines two facts on the Brauer obstructions of the Galois invariant divisor classes on
`X_{K̄}`: every class of `Br(k)` killed by the index is an obstruction, by Tate's local duality
(`exists_isObstruction_eq_of_isUnitCoboundary_pow`, `Standard/ObstructionSurjective.lean`), and `K`
splits the obstructions, by Hilbert's Theorem 90 for `GL_n` (`IsObstruction.isSplittingField`,
`Standard/ObstructionSplitting.lean`).
-/

namespace SectionConjecture.Standard

/-- **Standard result.** The theorem of Roquette and Lichtenbaum on the relative Brauer group of a
curve over a `p`-adic field. Let `X` be a smooth proper geometrically integral curve over a finite
extension `k` of `ℚ_p`, with function field `K`. If the index of a central simple `k`-algebra `C`
divides the index of `X`, that is, the degree of every closed point of `X`, then `K` splits `C`.

P. Roquette, *Splitting of algebras by function fields of one variable*, Nagoya Math. J. 27 (1966),
625–642, Theorem 1; S. Lichtenbaum, *Duality theorems for curves over p-adic fields*, Invent. Math.
7 (1969), 120–136, Theorem 3: the kernel of `Br(k) → Br(K)` is the subgroup of `Br(k) = ℚ/ℤ` of
order the index `i` of `X`, which is the group of all classes killed by `i`. Over `k` the order of a
class equals the index of the algebra (J.-P. Serre, *Local Fields*, Chapter XIII, §3, Corollary 3 of
Proposition 7), so a class is killed by `i` if and only if the index of the algebra divides `i`.
The hypothesis says that the index of `C` divides `i`: the degrees of the divisors of `X` are the
multiples of `i` (`IsCurveIndex` in `Standard/LichtenbaumIndex.lean`).

Only the deep inclusion is stated. The other one, that the index of `C` divides the degree of every
closed point if `K` splits `C`, is elementary and holds over every field: compare `index_dvd_degree`
(`Standard/IndexDvdFinrank.lean`) and, for algebras of prime index, `dvd_deg_of_not_isDomain_tensor`
(`Standard/BrauerSpecialization.lean`).

**Proof.** One may replace `C` by its division algebra `D`, of degree `n` equal to the index of `C`.
A splitting `K̄ ⊗ D ≅ M_n(K̄)` gives matrices `A_σ ∈ GL_n(K̄)` with `A_σ · σ(A_τ) = c(σ, τ) A_{στ}` for
a two-cocycle `c` in `K̄ˣ`, and `c ^ n` is the coboundary of `det A_σ`
(`exists_splitting_unitCocycle`). The Brauer obstruction is a homomorphism from the group of divisors
on `X_{K̄}` with invariant class to `Br(k) = ℚ/ℤ`. Its image is finite by Riemann–Roch, and its order
is divisible by `n`, as `n` divides the degrees of all divisors on `X`; this uses that the period of
`X` divides every integer which kills the obstructions of degree zero, by local duality. So the image
contains all classes killed by `n`, and `c` is an obstruction: there are functions `g_σ` on `X_{K̄}`
with `g_σ · σ g_τ = c(σ, τ) g_{στ}`. Then `g_σ⁻¹ A_σ` is a one-cocycle with values in `GL_n` of the
function field of `X_{K̄}`. By Hilbert's Theorem 90 it is a coboundary, and a change of basis by it
turns `D → M_n(K̄)` into a homomorphism `D → M_n(K)`. Hence `K ⊗ D ≅ M_n(K)`. -/
theorem isSplittingField_of_forall_index_dvd_degree (p : ℕ) [Fact p.Prime] (k : Type) [Field k]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] (K : Type) [Field K] [Algebra k K]
    (hK : IsCurveFunctionField k K) (C : Type) [Ring C] [Algebra k C] [FiniteDimensional k C]
    [Algebra.IsCentral k C] [IsSimpleRing C]
    (h : ∀ P : Place k K, TauCeti.Algebra.index k C ∣ P.degree) :
    TauCeti.Algebra.IsSplittingField k C K := by
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  obtain ⟨r, _, D, _, _, _, _, -, ⟨e⟩⟩ :=
    TauCeti.IsSimpleRing.exists_algEquiv_matrix_centralDivisionRing k C
  rw [TauCeti.Algebra.index_eq_deg_of_algEquiv_matrix e] at h
  suffices hD : TauCeti.Algebra.IsSplittingField k D K from
    (hD.matrix k D K r).of_algEquiv _ _ _ e.symm
  let n := TauCeti.Algebra.deg k D
  have : NeZero n := ⟨(TauCeti.Algebra.deg_pos k D).ne'⟩
  -- the function field of the curve over the algebraic closure
  let := isFractionRing_geomField k K hK
  have hLc := isCurveFunctionField_geomField hK
  have : Algebra.EssFiniteType (Kbar k K) (geomField k K) :=
    IntermediateField.fg_top_iff.mp hLc.fg
  have hL : TauCeti.IsFunctionField (Kbar k K) (geomField k K) :=
    TauCeti.isFunctionField_iff_trdeg_eq_one.mpr hLc.trdeg_eq_one
  have : IsAlgClosed (Kbar k K) := IsAlgClosure.isAlgClosed k
  obtain ⟨φ⟩ := (TauCeti.Algebra.isSplittingField_of_isSepClosed k D
    (Kbar k K)).nonempty_algEquiv_matrix_deg
  obtain ⟨A, c, hAloc, hc, hcn, hA, hφ⟩ := exists_splitting_unitCocycle (n := n) φ
  have hn (B : Divisor k K) : (n : ℤ) ∣ B.deg :=
    Finset.dvd_sum fun P _ ↦ (Int.natCast_dvd_natCast.mpr (h P)).mul_left _
  obtain ⟨B, g, hg⟩ := exists_isObstruction_eq_of_isUnitCoboundary_pow p hK hL hn hc hcn
  exact hg.isSplittingField
    (fun _ hx ↦ exists_inc_eq_of_forall_extendConstants_eq hK hx) φ hAloc hA hφ

end SectionConjecture.Standard
