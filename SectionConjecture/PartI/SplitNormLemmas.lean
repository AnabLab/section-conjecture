import SectionConjecture.PartI.SplitNorm
import SectionConjecture.PartI.MetroRed
import SectionConjecture.PartI.SplitFactors
import SectionConjecture.AbelianVarieties.PointTrace
import SectionConjecture.Foundations.AbVarProduct

/-!
# The lemmas of §4 for Theorem 4.3 (#717)

Draft §4, `splitlocal.tex` l.77–320: Lemma 4.1 (`lem:splitgood`), (eq:splitnear) and Lemma 4.2
(`lem:splitcount`), the three inputs of the proof of Theorem 4.3 (`SplitLocal.splitnorm`).

* `rho hbn qZ : Z_n → C_b` is the map of the draft's `Z_n = C_b ×_{Y_b} Y_n` to its first
  factor. It is the descent through `π_n : C_n → Z_n` of `π_{nb} : C_n → C_b`,
  `(x, u) ↦ (x, [p^{n-b}] u)`, which is invariant under `p^b L + p^n T` because
  `p^{n-b} p^b T ⊆ p^n T`.
* `nearMap qZ 𝒥Z W : Z_n → B_n` is `h_n : P ↦ a_n [P − π_n(o_n)]` (l.207), the Abel–Jacobi map of
  `Z_n` at the rational point `π_n(o_n)` followed by `a_n`.
* `splitcount` is Lemma 4.2, `splitnear` is (eq:splitnear) and `splitgood` is Lemma 4.1.

**Logarithms in group form.** As in `SplitLocal.splitnorm` and Lemma 2.2
(`PartI.large_different`), the valuations `v_{B_n}` of logarithms are stated through the group.
* (eq:splittrace): for `B_n` with good reduction of `p`-rank zero over a fixed `E'`, `log_{B_n}`
  is bounded on `B_n(k)` and an isomorphism on balls of the good Lie lattice, uniformly in `n`
  (the special fibre has no `p`-torsion, so `[B_n(E') : B̂_n(𝔪_{E'})]` is prime to `p`). So a lower
  bound `∂(K'/k)/D − O_b(1)` for `v_{B_n}(Tr log P)` is equivalent, after changing the constant, to:
  `∂(K'/k) ≥ D(m + C)` implies `Tr_{K'/k} P ∈ p^m B_n(k)` up to torsion. This is the second
  assertion of Lemma 2.2 for the family `B_n`.
* (eq:splitnear): for `p` odd and a good model of `B_n` over `O_{E'}`, the formal logarithm is an
  isomorphism from the points reducing to zero modulo `p` onto `p` times the Lie lattice. So
  `v_{B_n}(log x) ≥ s` for `s ≥ 1` is: `x ∈ p^{s−1} ker(red mod p)` up to torsion, where `red` is
  reduction to the good model over `O_{ℂ_p}`. This does not depend on the good model: two good
  models become isomorphic over a common finite extension (Néron).

**`W` in Lemma 4.1.** As in `SplitLocal.splitnorm`, Lemma 4.1 asserts that some `W` with the
properties of the draft's `W` works; the draft's `W` (§3, #716) does. (eq:splitnear) and
Lemma 4.2 hold for every `W` and every good model, so the proof of Theorem 4.3 combines them with
the `W` of Lemma 4.1.
-/

noncomputable section

namespace SectionConjecture.SplitLocal

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry LocalCover CpExt
open scoped Pointwise

/-! ### Levels of the Tate module -/

section Tate

variable {p : ℕ} {A : Type*} [AddCommGroup A]

/-- The level `b` of `p^n y` vanishes for `b ≤ n`. -/
theorem proj_pow_smul [Fact p.Prime] {b n : ℕ} (hbn : b ≤ n) (y : TauCeti.TateModule p A) :
    TauCeti.TateModule.proj b ((p : ℤ_[p]) ^ n • y) = 0 := by
  rw [TauCeti.TateModule.proj_smul, map_pow, map_natCast, ← Nat.cast_pow,
    (ZMod.natCast_eq_zero_iff _ _).mpr (pow_dvd_pow p hbn), zero_smul]

end Tate

/-! ### The map `Z_n → C_b` and the map `h_n` -/

section Maps

variable {k : Type} [Field k] {X : SmoothProjCurve k} {𝒥 : X.AbelJacobiSystem} {z : X.Point k}
  {O : ValuationSubring k} {𝒢 : GoodModels 𝒥 z O}
  {Ω : Type} [Field Ω] [Algebra k Ω] {V : ValuationSubring Ω}
  {hV : V.comap (algebraMap k Ω) = O} {p : ℕ} [Fact p.Prime]

/-- `[p^{n-b}]` kills the image of `p^b L + p^n T` in `J[p^n](Ω)`. -/
theorem torsionMap_eq_zero {b n : ℕ} (hbn : b ≤ n) {t : Torsion 𝒥 Ω (p ^ n)}
    (ht : t ∈ subgroupOf 𝒥 p (levelSubmodule 𝒥 z 𝒢 hV p b n) n) :
    torsionMap 𝒥 (pow_mul_pow_sub p hbn).symm t = 0 := by
  obtain ⟨x, hx, rfl⟩ := ht
  apply Subtype.ext
  rw [coe_torsionMap, ← TauCeti.TateModule.coe_proj_eq_pow_sub_nsmul x hbn]
  obtain ⟨y, hy, w, hw, rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨y, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hy
  obtain ⟨w, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hw
  rw [map_add, proj_pow_smul le_rfl, proj_pow_smul hbn, add_zero]

/-- **`Z_n → C_b`** (splitlocal.tex l.52–57): the projection of `Z_n = C_b ×_{Y_b} Y_n` to
`C_b`, the descent of `π_{nb} : C_n → C_b` through `π_n : C_n → Z_n`. -/
def rho {b n : ℕ} (hbn : b ≤ n) (qZ : ZQuotient 𝒥 z 𝒢 Ω hV p b n) :
    qZ.curve.toOver ⟶ cover 𝒥 z (p ^ b) :=
  qZ.lift (map 𝒥 z (pow_mul_pow_sub p hbn).symm) fun t ht => by
    rw [translateT_map, torsionMap_eq_zero hbn ht, translateT_zero, Category.comp_id]

/-- `ρ_n π_n = π_{nb}`. -/
@[reassoc (attr := simp)]
theorem π_rho {b n : ℕ} (hbn : b ≤ n) (qZ : ZQuotient 𝒥 z 𝒢 Ω hV p b n) :
    qZ.π ≫ rho hbn qZ = map 𝒥 z (pow_mul_pow_sub p hbn).symm :=
  qZ.π_lift _ _

/-- **`h_n : Z_n → B_n`**, `P ↦ a_n [P − π_n(o_n)]` (splitlocal.tex l.207): the Abel–Jacobi map of
`Z_n` given by `𝒥Z` at the rational point `π_n(o_n)`, followed by `a_n`. -/
def nearMap {b n : ℕ} (qZ : ZQuotient 𝒥 z 𝒢 Ω hV p b n) (𝒥Z : qZ.curve.AbelJacobiSystem)
    (W : Submodule ℤ_[p] (tate 𝒥 Ω p)) : qZ.curve.toOver ⟶ (imageAV qZ 𝒥Z W).toOver :=
  (baseChangeSelfIso qZ.curve.toOver).inv ≫
    𝒥Z.abelJacobi k (qZ.basePoint ≫ (baseChangeSelfIso qZ.curve.toOver).inv) ≫
    (baseChangeSelfIso 𝒥Z.J.toOver).hom ≫ AbelianVariety.Hom.toOverHom (imageProj qZ 𝒥Z W)

/-- `h_n(P) ∈ B_n(L)` for `P ∈ Z_n(L)`. -/
def nearPoint {b n : ℕ} (qZ : ZQuotient 𝒥 z 𝒢 Ω hV p b n) (𝒥Z : qZ.curve.AbelJacobiSystem)
    (W : Submodule ℤ_[p] (tate 𝒥 Ω p)) {L : Type} [Field L] [Algebra k L]
    (P : SAV.spec k L ⟶ qZ.curve.toOver) : (ofTC (imageAV qZ 𝒥Z W)).Point L :=
  Additive.ofMul (P ≫ nearMap qZ 𝒥Z W)

end Maps

/-! ### The statements -/

section Statements

variable (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [CharZero k] [Algebra ℚ_[p] k]
  [FiniteDimensional ℚ_[p] k] [Algebra k ℂ_[p]] [IsScalarTower ℚ_[p] k ℂ_[p]]

/-- **Uniform trace for a fixed list of factors** (draft §4, `splitlocal.tex` l.179–203,
`eq:splittrace`). The finite list gives one Frobenius bound `D₀` by §2, `intnorms.tex`
l.113–126. For every model in the statement, transfer it through the factorization to
`D = max 2 (D₀ * (a + 1))`. The uniform form of Lemma 2.2 then applies with the same
extension and exponent, regardless of the number of factors. This step needs further
decomposition. -/
theorem exists_trace_of_special_factors (hp : p ≠ 2) (E : IntermediateField k ℂ_[p])
    [FiniteDimensional k E] (a : ℕ) {t : ℕ}
    (Y : Fin t → SAV.AbVar (AlgebraicClosure (IsLocalRing.ResidueField (intSubring p E))))
    (hY : ∀ i (x : (Y i).Point (AlgebraicClosure (IsLocalRing.ResidueField (intSubring p E)))),
      p • x = 0 → x = 0) :
    ∃ D : ℕ, 2 ≤ D ∧ ∃ C : ℝ, ∀ (B : SAV.AbVar k)
      (𝒜 : (B.baseChange E).GoodModel (intSubring p E)), HasSpecialFactorization 𝒜 p a Y →
      ∀ (m : ℕ) (K' : IntermediateField k ℂ_[p]), FiniteDimensional k K' →
        D * (m + C) ≤ different p k K' → ∀ P : B.Point K',
          ∃ Q : B.Point k, ∃ j : ℕ, 0 < j ∧
            j • (pointTrace p B K' P - B.map (Algebra.ofId k ℂ_[p]) (p ^ m • Q)) = 0 := by
  sorry

variable {X : SmoothProjCurve k} (𝒥 : X.AbelJacobiSystem) (z : X.Point k)

omit [CharZero k] [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
  [IsScalarTower ℚ_[p] k ℂ_[p]] in
/-- `O_{ℂ_p}` lies over `O_E`, for `E ⊆ ℂ_p` finite over `k`. -/
theorem comap_padicComplexInt_intSubring (E : IntermediateField k ℂ_[p]) :
    (PadicComplexInt p).comap (algebraMap E ℂ_[p]) = intSubring p E :=
  rfl

variable {p} in
/-- A point of `C` over `ℂ_p` is **unramified** if it is defined over a finite unramified
extension of `k` in `ℂ_p`. -/
def IsUnramifiedPoint {C : Over (Spec (.of k))} (q : SAV.spec k ℂ_[p] ⟶ C) : Prop :=
  ∃ L : IntermediateField k ℂ_[p], FiniteDimensional k L ∧ maxUnramified p k L = L ∧
    ∃ q' : SAV.spec k L ⟶ C, q = SAV.specMap L.val ≫ q'

/-- **Lemma 4.2** (`lem:splitcount`, draft §4 l.285–319). For a fixed finite list of unramified
points of `C_b`, the lifts to `Z_n` of the points of the list fall into
`O_b((1+n) p^{(f−1)n})` orbits under `Aut(ℂ_p/k)`: there is a set `R` of lifts of that size such
that every lift is conjugate to an element of `R`. The constant may depend on the list.

The lifts are algebraic, since `Z_n → C_b` is finite étale, and `Aut(ℂ_p/k)` acts on
algebraic points through `Gal(k̄/k)`, all of which extends to `ℂ_p`. So these are the orbits over
`k`. Proof in the draft: over one point, the lifts form a torsor under `U/p^{n−b}U` on which a
power of Frobenius acts affinely with linear part `D ≡ 1 mod p` and `det(D − 1) ≠ 0`. Every orbit
has length a power of `p`, and the points fixed by `F^{p^j}` number at most
`p^{fj + v_p(det(D−1))}`. -/
theorem splitcount (hk : ∀ x : k, x ≠ 0 → ∃ m : ℤ, ‖algebraMap k ℂ_[p] x‖ = (p : ℝ) ^ m)
    (hg : 2 ≤ (ofTC 𝒥.J).dimNat) (hp : 2 * (ofTC 𝒥.J).dimNat < p)
    (𝒢 : GoodModels 𝒥 z (placeSubring p (algebraMap k ℂ_[p]))) (hf : 0 < 𝒢.jac.pRank p)
    {b : ℕ} (hb : 1 ≤ b) (Q : Finset (SAV.spec k ℂ_[p] ⟶ cover 𝒥 z (p ^ b)))
    (hQ : ∀ q ∈ Q, IsUnramifiedPoint q) :
    ∃ C : ℕ, ∀ n (hbn : b ≤ n) (qZ : ZQuotient 𝒥 z 𝒢 ℂ_[p] (comap_padicComplexInt p) p b n),
      ∃ R : Finset (SAV.spec k ℂ_[p] ⟶ qZ.curve.toOver),
        R.card ≤ C * (n + 1) * p ^ ((𝒢.jac.pRank p - 1) * n) ∧
        ∀ Q' : SAV.spec k ℂ_[p] ⟶ qZ.curve.toOver, Q' ≫ rho hbn qZ ∈ Q →
          ∃ σ : ℂ_[p] ≃ₐ[k] ℂ_[p], ∃ r ∈ R, Q' = SAV.specMap (σ : ℂ_[p] →ₐ[k] ℂ_[p]) ≫ r := by
  sorry

/-- **(eq:splitnear)** (draft §4 l.205–281). Fix `b, s ≥ 1` and a bound `H`. There is a finite list
of unramified points `q ∈ C_b(ℂ_p)` such that for all large `n`: if `P ∈ C_n(K')` with
`∂(K'/k) ≤ H`, then some `q` on the list has a lift `Q' ∈ Z_n(K'_0)`, `K'_0` the maximal
unramified subextension, with `v_{B_n}(log h_n(π_n P) − log h_n(Q')) ≥ s`.

The valuation is stated in group form (module docstring): for every finite `E'/k` in `ℂ_p` and
every good model `𝒜` of `B_n` over `O_{E'}`, the difference is `p^{s−1} y` up to torsion for a
point `y` reducing to zero modulo `p` on `𝒜`.

Proof in the draft: project to `C_b` and use (eq:unrclose) at `r = b + s` to approximate by one
of finitely many unramified points. On the disk `t = p^{b+1} z'` around it, the division
equations give a point of the division model over `O_{E''}[[z']]`. `h_n` extends over that disk
to the good model of `B_n` by resolving the rational map, and the two values of `z'` agree
modulo `p^s`. -/
theorem splitnear (hk : ∀ x : k, x ≠ 0 → ∃ m : ℤ, ‖algebraMap k ℂ_[p] x‖ = (p : ℝ) ^ m)
    (hg : 2 ≤ (ofTC 𝒥.J).dimNat) (hp : 2 * (ofTC 𝒥.J).dimNat < p)
    (𝒢 : GoodModels 𝒥 z (placeSubring p (algebraMap k ℂ_[p]))) (hf : 0 < 𝒢.jac.pRank p)
    (W : Submodule ℤ_[p] (tate 𝒥 ℂ_[p] p)) {b s : ℕ} (hb : 1 ≤ b) (hs : 1 ≤ s) (H : ℝ) :
    ∃ Q : Finset (SAV.spec k ℂ_[p] ⟶ cover 𝒥 z (p ^ b)), (∀ q ∈ Q, IsUnramifiedPoint q) ∧
      ∃ n₀ : ℕ, ∀ n (hbn : b ≤ n), n₀ ≤ n →
        ∀ (qZ : ZQuotient 𝒥 z 𝒢 ℂ_[p] (comap_padicComplexInt p) p b n)
          (𝒥Z : qZ.curve.AbelJacobiSystem) (E' : IntermediateField k ℂ_[p]),
          FiniteDimensional k E' →
          ∀ 𝒜 : ((ofTC (imageAV qZ 𝒥Z W)).baseChange E').GoodModel (intSubring p E'),
          ∀ K' : IntermediateField k ℂ_[p], FiniteDimensional k K' → different p k K' ≤ H →
          ∀ P : SAV.spec k K' ⟶ cover 𝒥 z (p ^ n),
            ∃ q ∈ Q, ∃ Q' : SAV.spec k (maxUnramified p k K') ⟶ qZ.curve.toOver,
              SAV.specMap (maxUnramified p k K').val ≫ Q' ≫ rho hbn qZ = q ∧
              ∃ y : ((ofTC (imageAV qZ 𝒥Z W)).baseChange E').Point ℂ_[p],
                𝒜.reductionMod (comap_padicComplexInt_intSubring p E')
                    (Ideal.span {(p : PadicComplexInt p)}) y = 0 ∧
                ∃ m : ℕ, 0 < m ∧
                  m • (nearPoint qZ 𝒥Z W (SAV.specMap K'.val ≫ P ≫ qZ.π) -
                    nearPoint qZ 𝒥Z W (SAV.specMap (maxUnramified p k K').val ≫ Q') -
                    p ^ (s - 1) • AV.baseChangePointEquiv (ofTC (imageAV qZ 𝒥Z W)) ℂ_[p] y) =
                  0 := by
  sorry

/-- **The geometry of Lemma 4.1** (draft §4, `splitlocal.tex` l.98–182, `eq:splitisog`).
Use the rows selected by the canonical `W` of §3. Choose a common field of definition and
semistable reduction for the finitely many cyclic covers at level `b`. Pullback along the
étale tower repeats the noncentral components, whose Jacobians form the list `Y`.
The row isogeny gives good reduction and the maps back to `B_n` kill the central factors,
so multiplication by a fixed `p ^ a` factors through a product drawn from `Y`.
This step needs further decomposition. -/
theorem exists_split_factors (hk : ∀ x : k, x ≠ 0 → ∃ m : ℤ, ‖algebraMap k ℂ_[p] x‖ = (p : ℝ) ^ m)
    (hg : 2 ≤ (ofTC 𝒥.J).dimNat) (hp : 2 * (ofTC 𝒥.J).dimNat < p)
    (𝒢 : GoodModels 𝒥 z (placeSubring p (algebraMap k ℂ_[p]))) (hf : 0 < 𝒢.jac.pRank p)
    {b : ℕ} (hb : 1 ≤ b) :
    ∃ E : IntermediateField k ℂ_[p], FiniteDimensional k E ∧
      ∃ (a t : ℕ) (Y : Fin t → SAV.AbVar (AlgebraicClosure (IsLocalRing.ResidueField
        (intSubring p E)))),
        (∀ i (x : (Y i).Point (AlgebraicClosure (IsLocalRing.ResidueField (intSubring p E)))),
          p • x = 0 → x = 0) ∧
        ∀ n, b ≤ n → ∀ (qZ : ZQuotient 𝒥 z 𝒢 ℂ_[p] (comap_padicComplexInt p) p b n)
          (𝒥Z : qZ.curve.AbelJacobiSystem),
          ∃ 𝒜 : ((ofTC (imageAV qZ 𝒥Z (wSub 𝒢 (comap_padicComplexInt p) p))).baseChange E).GoodModel
            (intSubring p E), HasSpecialFactorization 𝒜 p a Y := by
  sorry

/-- **Lemma 4.1** (`lem:splitgood`, draft §4 l.87–203). There is a `W` with the properties of
the draft's `W` (as in `SplitLocal.splitnorm`) such that for every `b ≥ 1`:
* there is a finite `E'/k` over which every `B_n` (`n ≥ b`) has good reduction of `p`-rank zero;
* (eq:splittrace) there are `D ≥ 2` and `C` such that for all `n ≥ b`, all finite `K'/k` in `ℂ_p`
  and all `P ∈ B_n(K')`: if `∂(K'/k) ≥ D(m + C)`, then `Tr_{K'/k} P ∈ p^m B_n(k)` up to torsion.

The draft also says that the `D`-th relative Frobenius kills the `p`-torsion group scheme of the
dual special fibre. That is a step of the proof, giving `p`-rank zero and (eq:splittrace), and it
is not stated. The trace bound is in group form (module docstring).

Proof in the draft: for one row `χ` per unit orbit of characters of `L/p^b L` nonzero on `W`,
the cyclic covers `D_{χ,n} = D_χ ×_X Y_n` have regular semistable models over a common `E'`
whose special fibre is a central smooth curve with trees of `p`-rank-zero components (§3).
`q_χ : Z_n → D_{χ,n}` gives `Σ_χ s_χ t_χ = [p^{(c−1)b+f}]` on `B_n` (eq:splitisog), hence good
reduction (Serre–Tate). On the special fibre, `[p^a]` factors through products from a fixed list
of `p`-rank-zero Jacobians, which gives `D`. Then the proof of Lemma 2.2 applies in the good Lie
lattices. -/
theorem splitgood (hk : ∀ x : k, x ≠ 0 → ∃ m : ℤ, ‖algebraMap k ℂ_[p] x‖ = (p : ℝ) ^ m)
    (hg : 2 ≤ (ofTC 𝒥.J).dimNat) (hp : 2 * (ofTC 𝒥.J).dimNat < p)
    (𝒢 : GoodModels 𝒥 z (placeSubring p (algebraMap k ℂ_[p]))) (hf : 0 < 𝒢.jac.pRank p) :
    ∃ W : Submodule ℤ_[p] (tate 𝒥 ℂ_[p] p),
      W ≤ connected 𝒥 z 𝒢 (comap_padicComplexInt p) p ∧
      (∀ σ : ℂ_[p] ≃ₐ[k] ℂ_[p], ∀ w ∈ W, galoisTate 𝒥 p σ w ∈ W) ∧
      Nat.card (W ⧸ ((p : ℤ_[p]) • connected 𝒥 z 𝒢 (comap_padicComplexInt p) p).comap
        W.subtype) = p ^ 𝒢.jac.pRank p ∧
      ∀ b : ℕ, 1 ≤ b →
        (∃ E' : IntermediateField k ℂ_[p], FiniteDimensional k E' ∧
          ∀ n, b ≤ n → ∀ (qZ : ZQuotient 𝒥 z 𝒢 ℂ_[p] (comap_padicComplexInt p) p b n)
            (𝒥Z : qZ.curve.AbelJacobiSystem),
            ∃ 𝒜 : ((ofTC (imageAV qZ 𝒥Z W)).baseChange E').GoodModel (intSubring p E'),
              𝒜.pRank p = 0) ∧
        ∃ D : ℕ, 2 ≤ D ∧ ∃ C : ℝ, ∀ m n : ℕ, b ≤ n →
          ∀ (qZ : ZQuotient 𝒥 z 𝒢 ℂ_[p] (comap_padicComplexInt p) p b n)
            (𝒥Z : qZ.curve.AbelJacobiSystem) (K' : IntermediateField k ℂ_[p]),
            FiniteDimensional k K' → D * (m + C) ≤ different p k K' →
            ∀ P : (ofTC (imageAV qZ 𝒥Z W)).Point K',
              ∃ Q : (ofTC (imageAV qZ 𝒥Z W)).Point k, ∃ j : ℕ, 0 < j ∧
                j • (pointTrace p (ofTC (imageAV qZ 𝒥Z W)) K' P -
                  (ofTC (imageAV qZ 𝒥Z W)).map (Algebra.ofId k ℂ_[p]) (p ^ m • Q)) = 0 := by
  obtain ⟨hWL, hGal, hcard⟩ := wSub_spec p 𝒢
  refine ⟨wSub 𝒢 (comap_padicComplexInt p) p, hWL, hGal, hcard, ?_⟩
  intro b hb
  obtain ⟨E, hE, a, t, Y, hY, hmodels⟩ := exists_split_factors p 𝒥 z hk hg hp 𝒢 hf hb
  constructor
  · refine ⟨E, hE, ?_⟩
    intro n hbn qZ 𝒥Z
    obtain ⟨𝒜, h𝒜⟩ := hmodels n hbn qZ 𝒥Z
    exact ⟨𝒜, h𝒜.pRank_eq_zero hY⟩
  · obtain ⟨D, hD, C, hC⟩ := exists_trace_of_special_factors p (by omega) E a Y hY
    refine ⟨D, hD, C, ?_⟩
    intro m n hbn qZ 𝒥Z
    obtain ⟨𝒜, h𝒜⟩ := hmodels n hbn qZ 𝒥Z
    exact hC _ 𝒜 h𝒜 m

end Statements

end SectionConjecture.SplitLocal
