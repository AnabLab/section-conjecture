import SectionConjecture.PartI.LocalGoodModels
import SectionConjecture.PartI.LocalTorsionPoints
import SectionConjecture.AbelianVarieties.ReductionMod
import SectionConjecture.Foundations.CpExtensions

/-!
# Bounded differents (#715, Lemma 2.5 `lem:bounded` and (eq:unrclose))

Draft §2, `intnorms.tex` l.356–451. The setting is that of §2 (l.3–9): `p` is odd, `k/ℚ_p` is
finite and unramified, `X/k` has genus `g ≥ 2` and good reduction, `z ∈ X(k)`, `M` is prime to
`p`, the good models `𝒳 → 𝒜` are given (`LocalCover.GoodModels`), and
`C_n = X ×_{A,[M p^n]} A` (`LocalCover.level`). As in `Foundations/CpExtensions.lean`,
`k ⊆ ℂ_p` and `L` runs over finite extensions of `k` inside `ℂ_p`.

Points of `𝒜` are compared modulo powers of `p` through `GoodModel.reductionMod` with
`W = O_{ℂ_p}`: a point of `A(ℂ_p)` extends to `𝒜(O_{ℂ_p})` and is reduced modulo `p^m`.
Congruence modulo `p` over `O_L` is congruence over `O_{ℂ_p}`. Convergence in `C_b(ℂ_p)` is
`p`-adic convergence of the second coordinate `u` in `𝒜(O_{ℂ_p})`, since
`C_b → A, (x, u) ↦ u` identifies `C_b` with the inverse image of the closed curve `X` under
`[M p^b]` (l.428–430).

* `LocalCover.unrclose` is (eq:unrclose) (l.411–416). The proof of Theorem 4.3 also uses it
  (`splitlocal.tex` l.221).
* `LocalCover.bounded_different_converges` and `LocalCover.bounded_different_torsion` are the
  two assertions of Lemma 2.5.
-/

noncomputable section

namespace SectionConjecture.LocalCover

open AlgebraicGeometry CategoryTheory Filter CpExt

variable (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
  [Algebra k ℂ_[p]] [IsScalarTower ℚ_[p] k ℂ_[p]]
  {X : SmoothProjCurve k} (𝒥 : X.AbelJacobiSystem) (z : X.Point k)

/-- The second coordinate `u ∈ A(R)` of a point `(x, u)` of `C_N` over a `k`-algebra `R`, as a
point of the Jacobian `J` (through `J_k ≅ J`). -/
def jacCoord {N : ℕ} {R : Type} [CommRing R] [Algebra k R] (P : SAV.spec k R ⟶ cover 𝒥 z N) :
    (ofTC 𝒥.J).Point R :=
  Additive.ofMul (P ≫ toJac 𝒥 z N ≫ (jacSelfIso 𝒥).hom)

omit [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] [IsScalarTower ℚ_[p] k ℂ_[p]] in
/-- `O_{ℂ_p}` lies over `O_k`. -/
theorem comap_padicComplexInt :
    (PadicComplexInt p).comap (algebraMap k ℂ_[p]) = placeSubring p (algebraMap k ℂ_[p]) :=
  rfl

/-- **(eq:unrclose)** (draft §2 l.400–416). Fix `r` and a bound `H` on the different. There is a
finite set `S` of points of the special fibre of `𝒜` such that, for all large `n`, every
`P_n = (x_n, u_n) ∈ C_n(L)` with `∂(L/k) ≤ H` has `U_r = [p^{n-r}] u_n` congruent modulo `p` to
an unramified point `u' ∈ A(L₀)` whose reduction lies in `S`.

In the draft's proof, `U_r(ϖ)` is congruent to `U_r(0)` modulo `p`, and the residual values
of `U_r(0)` lie in the fixed finite set given by the first-jet lemma (Lemma 2.3) and the
Eisenstein expansion (Lemma 2.4). -/
theorem unrclose (hp : p ≠ 2)
    (hk : ∀ x : k, x ≠ 0 → ∃ m : ℤ, ‖algebraMap k ℂ_[p] x‖ = (p : ℝ) ^ m)
    (hg : 2 ≤ (ofTC 𝒥.J).dimNat) (𝒢 : GoodModels 𝒥 z (placeSubring p (algebraMap k ℂ_[p])))
    {M : ℕ} (hM : M.Coprime p) (r : ℕ) (H : ℝ) :
    ∃ S : Finset (𝒢.jac.PointOf (residueMap (comap_padicComplexInt p))), ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ∀ L : IntermediateField k ℂ_[p], FiniteDimensional k L → different p k L ≤ H →
        ∀ P : SAV.spec k L ⟶ level 𝒥 z M p n,
          ∃ u' : (ofTC 𝒥.J).Point (maxUnramified p k L),
            𝒢.jac.reduction (comap_padicComplexInt p)
                ((ofTC 𝒥.J).map (maxUnramified p k L).val u') ∈ S ∧
              𝒢.jac.reductionMod (comap_padicComplexInt p) (Ideal.span {(p : PadicComplexInt p)})
                  ((p ^ (n - r)) • (ofTC 𝒥.J).map L.val (jacCoord 𝒥 z P)) =
                𝒢.jac.reductionMod (comap_padicComplexInt p) (Ideal.span {(p : PadicComplexInt p)})
                  ((ofTC 𝒥.J).map (maxUnramified p k L).val u') := by
  sorry

/-- **Lemma 2.5, convergence** (`lem:bounded`, draft §2 l.356–360). Let `P_n ∈ C_{b+n}(L_n)` with
`∂(L_n/k)` bounded. Then some subsequence of the points `π(P_n) ∈ C_b(L_n)` converges
`p`-adically to a point of `C_b(\widehat{k^{ur}})` inside `C_b(ℂ_p)`. -/
theorem bounded_different_converges (hp : p ≠ 2)
    (hk : ∀ x : k, x ≠ 0 → ∃ m : ℤ, ‖algebraMap k ℂ_[p] x‖ = (p : ℝ) ^ m)
    (hg : 2 ≤ (ofTC 𝒥.J).dimNat) (𝒢 : GoodModels 𝒥 z (placeSubring p (algebraMap k ℂ_[p])))
    {M : ℕ} (hM : M.Coprime p) (b : ℕ) (H : ℝ) (L : ℕ → IntermediateField k ℂ_[p])
    (hL : ∀ n, FiniteDimensional k (L n)) (hH : ∀ n, different p k (L n) ≤ H)
    (P : ∀ n, SAV.spec k (L n) ⟶ level 𝒥 z M p (b + n)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ Q : SAV.spec k (unramifiedCompletion p k) ⟶ level 𝒥 z M p b, ∀ m : ℕ, ∀ᶠ i in atTop,
        𝒢.jac.reductionMod (comap_padicComplexInt p)
            (Ideal.span {(p : PadicComplexInt p) ^ m})
            ((ofTC 𝒥.J).map (L (φ i)).val
              (jacCoord 𝒥 z (P (φ i) ≫ levelMap 𝒥 z M p (Nat.le_add_right b (φ i))))) =
          𝒢.jac.reductionMod (comap_padicComplexInt p)
            (Ideal.span {(p : PadicComplexInt p) ^ m})
            ((ofTC 𝒥.J).map (unramifiedCompletion p k).val (jacCoord 𝒥 z Q)) := by
  sorry

/-- **Lemma 2.5, the limits** (`lem:bounded`, draft §2 l.360–362). If moreover `v_p([L₀ : k])`
stays bounded, every `p`-adic limit in `C_b(ℂ_p)` of a subsequence of the `π(P_n)` lies in
`𝒯_b`. -/
theorem bounded_different_torsion (hp : p ≠ 2)
    (hk : ∀ x : k, x ≠ 0 → ∃ m : ℤ, ‖algebraMap k ℂ_[p] x‖ = (p : ℝ) ^ m)
    (hg : 2 ≤ (ofTC 𝒥.J).dimNat) (𝒢 : GoodModels 𝒥 z (placeSubring p (algebraMap k ℂ_[p])))
    {M : ℕ} (hM : M.Coprime p) (b : ℕ) (H : ℝ) (L : ℕ → IntermediateField k ℂ_[p])
    (hL : ∀ n, FiniteDimensional k (L n)) (hH : ∀ n, different p k (L n) ≤ H)
    (hL₀ : ∃ H' : ℕ, ∀ n, padicValNat p (Module.finrank k (maxUnramified p k (L n))) ≤ H')
    (P : ∀ n, SAV.spec k (L n) ⟶ level 𝒥 z M p (b + n)) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (Q : SAV.spec k ℂ_[p] ⟶ level 𝒥 z M p b)
    (hQ : ∀ m : ℕ, ∀ᶠ i in atTop,
      𝒢.jac.reductionMod (comap_padicComplexInt p) (Ideal.span {(p : PadicComplexInt p) ^ m})
          ((ofTC 𝒥.J).map (L (φ i)).val
            (jacCoord 𝒥 z (P (φ i) ≫ levelMap 𝒥 z M p (Nat.le_add_right b (φ i))))) =
        𝒢.jac.reductionMod (comap_padicComplexInt p) (Ideal.span {(p : PadicComplexInt p) ^ m})
          (jacCoord 𝒥 z Q)) :
    Q ∈ coverTorsionPoints 𝒥 z ℂ_[p] M p b := by
  sorry

end SectionConjecture.LocalCover
