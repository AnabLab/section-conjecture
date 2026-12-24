import SectionConjecture.PartI.SplitLocalStatements
import SectionConjecture.PartI.BoundedDifferent
import SectionConjecture.Foundations.JacobianPushforward

/-!
# The local norm at the growing level (#717, Theorem 4.3 `thm:splitnorm`)

Draft §4, `splitlocal.tex` l.321–358: "For `b, s ≥ 1` fixed, there are `ℚ_p`-subspaces
`V_n ⊂ Lie B_n(k)` of dimension at most `C_{b,s}(1+n)p^{(f−1)n}` such that for all sufficiently
large `n` and all `P ∈ J_{C_n}(k)^∧_p`,
`log_{B_n} a_n π_{n,*} P ∈ (V_n ∩ log_{B_n} B_n(k)) + p^{s−1} log_{B_n} B_n(k)`."

The setting is that of §2 and §4 (l.3–9): `k/ℚ_p` is finite and unramified, `k ⊆ ℂ_p`, the curve
`X/k` has genus `g ≥ 2` and good reduction with good models `𝒢`, `p > 2g`, `M = 1`, and the
`p`-rank `f` of the special fibre of `J` is positive. The geometric point is `Ω = ℂ_p` with
`V = O_{ℂ_p}`. The objects are those of `PartI/SplitLocal.lean`: `T = T_p J(ℂ_p) ⊇ L`,
`Z_n = C_n / (p^b L + p^n T)` with `π_n : C_n → Z_n`, `J'_n = J_{Z_n}`, and
`a_n : J'_n → B_n` for the projector `E` of `W`.

**The form of the statement.**
* **`log` is replaced by the group.** `B_n(k)` is a compact `p`-adic Lie group: `log_{B_n}` is a
  homomorphism `B_n(k) → Lie B_n(k)` whose kernel is the torsion and whose image `Λ_n` is a
  `ℤ_p`-lattice. The draft's conclusion is therefore equivalent to: there is a finite set
  `S ⊆ B_n(k)` with `|S| ≤ C_{b,s}(1+n)p^{(f−1)n}` such that `a_n π_{n,*} P` lies in
  `⟨S⟩ + p^{s−1} B_n(k)` up to torsion. Given `V_n`, take for `S` preimages of a `ℤ_p`-basis
  of `V_n ∩ Λ_n` (its rank is at most `dim V_n`, and `ℤ` is dense in `ℤ_p`). Conversely, let
  `V_n` be the span of `log S`. This is the form in which the proof of Theorem 5.1 uses the
  theorem (`splitglobal.tex` l.559–575, #719): a homomorphism from `B_n(k)` to a torsion-free
  `ℤ_p`-module, such as `λ_n κ_{J'_n} i_n`, kills the torsion, so it sends `a_n π_{n,*} P` into
  the span of the images of `S` plus `p^{s−1}` times the target.
* **`J_{C_n}(k)` instead of its completion.** `J_{C_n}(k)` is compact with an open subgroup
  isomorphic to `ℤ_p^d`, so `J_{C_n}(k) → J_{C_n}(k)^∧_p` is onto, and both sides of the
  statement only depend on the image.
* **`C_n` and the Jacobians are parameters.** `C_n` is any curve `C` with an isomorphism to the
  local cover `X ×_{J,[p^n]} J` (`LocalCover.exists_smoothProjCurve`). `J_{C_n}` and `J'_n` are
  given by any coherent Abel–Jacobi systems. `π_{n,*}` is `AbelJacobiSystem.pushforward`.
* **`W` is asserted to exist.** The draft's `W ⊆ L/pL` (l.37–50) is the annihilator of the
  kernel of the map from rows modulo `p` to the special Kummer classes of §3. It has dimension
  `f` and is Galois stable. In the convention of `SplitLocal` it is `W/pL` for a submodule
  `W ⊆ L`, which is all that the later steps use: `|W/(W ∩ pL)| = p^f` gives
  `|wImage| = p^f` (`card_wImage`), Galois stability gives the descent of `E`
  (`exists_smallE_descent`), and a basis of `L` with first vector in `W ∖ pL` is the choice in
  Proposition 4.4. The statement asserts that some `W` with these properties satisfies the
  theorem. The proof takes the draft's `W`, which §3 defines (#716).
-/

noncomputable section

namespace SectionConjecture.SplitLocal

open AlgebraicGeometry CategoryTheory LocalCover CpExt
open scoped Pointwise

variable (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [CharZero k] [Algebra ℚ_[p] k]
  [FiniteDimensional ℚ_[p] k] [Algebra k ℂ_[p]] [IsScalarTower ℚ_[p] k ℂ_[p]]
  {X : SmoothProjCurve k} (𝒥 : X.AbelJacobiSystem) (z : X.Point k)

/-- **Theorem 4.3** (`thm:splitnorm`, draft §4 l.321–358). There is a Galois stable `W ⊆ L` with
`|W/(W ∩ pL)| = p^f`, the draft's `W` of l.37–50, such that for all `b, s ≥ 1` there is a
constant `C` with the following property. For all large `n` and all choices of `Z_n`, `C_n` and
of the Jacobians there is a finite set `S ⊆ B_n(k)` with `|S| ≤ C (1+n) p^{(f−1)n}` such that
for every `P ∈ J_{C_n}(k)`, `a_n π_{n,*} P ∈ ⟨S⟩ + p^{s−1} B_n(k)` up to torsion. See the module
docstring for the equivalence with the draft's logarithmic form.

Proof in the draft (l.335–358): choose `H` such that (eq:splittrace) of Lemma 4.1 gives valuation
at least `s` for differents above `H`, and take the list of (eq:splitnear) for the others. `V_n`
is spanned by the traces of `log h_n(Q')` for the lifts `Q'` of that list, and Lemma 4.2 bounds
the number of their orbits. Every closed point of `C_n` is handled by (eq:splittrace) or by
(eq:splitnear). Divisor representation with `o_n` gives all of `J_{C_n}(k)`, and a vector of
valuation at least `s` divided by `p^{s−1}` exponentiates to a point of `B_n(k)`. -/
theorem splitnorm (hk : ∀ x : k, x ≠ 0 → ∃ m : ℤ, ‖algebraMap k ℂ_[p] x‖ = (p : ℝ) ^ m)
    (hg : 2 ≤ (ofTC 𝒥.J).dimNat) (hp : 2 * (ofTC 𝒥.J).dimNat < p)
    (𝒢 : GoodModels 𝒥 z (placeSubring p (algebraMap k ℂ_[p]))) (hf : 0 < 𝒢.jac.pRank p) :
    ∃ W : Submodule ℤ_[p] (tate 𝒥 ℂ_[p] p),
      W ≤ connected 𝒥 z 𝒢 (comap_padicComplexInt p) p ∧
      (∀ σ : ℂ_[p] ≃ₐ[k] ℂ_[p], ∀ w ∈ W, galoisTate 𝒥 p σ w ∈ W) ∧
      Nat.card (W ⧸ ((p : ℤ_[p]) • connected 𝒥 z 𝒢 (comap_padicComplexInt p) p).comap
        W.subtype) = p ^ 𝒢.jac.pRank p ∧
      ∀ b s : ℕ, 1 ≤ b → 1 ≤ s → ∃ C n₀ : ℕ, ∀ n ≥ n₀,
        ∀ (qZ : ZQuotient 𝒥 z 𝒢 ℂ_[p] (comap_padicComplexInt p) p b n)
          (𝒥Z : qZ.curve.AbelJacobiSystem) (Cn : SmoothProjCurve k)
          (e : Cn.toOver ≅ cover 𝒥 z (p ^ n)) (𝒥C : Cn.AbelJacobiSystem),
          ∃ S : Finset ((ofTC (imageAV qZ 𝒥Z W)).Point k),
            S.card ≤ C * (n + 1) * p ^ ((𝒢.jac.pRank p - 1) * n) ∧
            ∀ P : (ofTC 𝒥C.J).Point k, ∃ t ∈ AddSubgroup.closure (S : Set _),
              ∃ R : (ofTC (imageAV qZ 𝒥Z W)).Point k, ∃ m : ℕ, 0 < m ∧
                m • (AbelianVariety.pointHom
                    (𝒥C.pushforward 𝒥Z (e.hom ≫ qZ.π) ≫ imageProj qZ 𝒥Z W) k P -
                  t - p ^ (s - 1) • R) = 0 := by
  sorry

end SectionConjecture.SplitLocal
