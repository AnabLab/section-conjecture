import SectionConjecture.PartI.LocalGoodModels

/-!
# Rational points of a Jacobian are sums of traces of Abel–Jacobi values

Input of `SplitLocal.splitnorm_closedPoints` (draft §4, `splitlocal.tex` l.348–350, "divisor
representation using `o_n`"). For a curve `C` over a perfect field `k` with a `k`-point `o`, every
point of `J_C(k)` is the class of a `k`-rational divisor of degree zero, and so an integral
combination of the traces `Tr_{K/k} [x − o]` over closed points `x ∈ C(K)`, `K/k` finite.
-/

noncomputable section

namespace SectionConjecture.JacobianData

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry

variable {k : Type} [Field k] {C : SmoothProjCurve k}

/-- **Standard result.** Let `C` be a smooth projective geometrically integral curve over a
perfect field `k`, `𝒥` a Jacobian of `C` (`JacobianData`), `o ∈ C(k)`, and `Ω/k` algebraically
closed. Write `a_o : C → J` for the Abel–Jacobi map of `𝒥` at `o`, over `k`. Then every
`P ∈ J(k)` is, in `J(Ω)`, an integral combination `∑ c_i ∑_σ σ(a_o(x_i))` of traces of the values
of `a_o` at points `x_i ∈ C(K_i)`, for finite extensions `K_i/k` in `Ω`, where `σ` runs over the
`k`-embeddings `K_i → Ω`.

Proof: `(J, a_o)` is the Albanese variety of `(C, o)` (`JacobianData.isAlbanese`), so it is
isomorphic to `(Pic⁰_C, x ↦ [x − o])` (J. S. Milne, *Jacobian Varieties*, in *Arithmetic
Geometry*, Springer, 1986, Proposition 6.1 and the map `f^P` of §2). As `C(k) ≠ ∅`,
`Pic⁰_C(k) = Pic⁰(C)` (Milne, §1, the functor `P⁰_C` and Theorem 1.1), so `P` is the class of a
divisor `D = ∑ c_x x` of degree zero on `C`, a combination of closed points `x`. Embed the residue
field of `x` in `Ω` over `k`, with image `K`, giving `x_K ∈ C(K)`. As `k` is perfect, `x_Ω` is the
reduced divisor `∑_σ σ(x_K)` over the `[K : k]` embeddings `σ : K → Ω`. So the class of `D_Ω` is
`∑ c_x ∑_σ [σ(x_K) − o] = ∑ c_x ∑_σ σ(a_o(x_K))`, the terms in `o` cancelling as `deg D = 0`.

Search: not in Mathlib, TauCeti or openai/math. `JacobianData.abel_jacobi`
(`Standard/AbelJacobiTheorem.lean`) is the case of an algebraically closed `k`, phrased with the
places of the function field; `Standard/PicardDescent.lean` constructs a Picard scheme but does
not identify its rational points with divisor classes. -/
theorem exists_eq_sum_finsum_abelJacobi [PerfectField k] (𝒥 : JacobianData k C)
    (o : C.Point k) (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra k Ω]
    (P : (ofTC 𝒥.J).Point k) :
    ∃ (N : ℕ) (K : Fin N → IntermediateField k Ω) (_ : ∀ i, FiniteDimensional k (K i))
      (x : ∀ i, SAV.spec k (K i) ⟶ C.toOver) (c : Fin N → ℤ),
      (ofTC 𝒥.J).map (Algebra.ofId k Ω) P =
        ∑ i, c i • ∑ᶠ σ : K i →ₐ[k] Ω, (ofTC 𝒥.J).map σ (Additive.ofMul (x i ≫
          (baseChangeSelfIso C.toOver).inv ≫ 𝒥.abelJacobi k o ≫
            (baseChangeSelfIso 𝒥.J.toOver).hom)) := by
  sorry

end SectionConjecture.JacobianData
