import SectionConjecture.PartI.LargeDifferent
import SectionConjecture.PartI.TraceDescent
import SectionConjecture.PartI.SplitLocalStatements
import SectionConjecture.PartI.BoundedDifferent
import SectionConjecture.PartI.LiftsTorsor
import SectionConjecture.Foundations.JacobianPushforward
import SectionConjecture.AbelianVarieties.PointTrace
import SectionConjecture.Foundations.AbVarProduct
import SectionConjecture.PartI.AffineOrbitsPadic
import SectionConjecture.Standard.ConnectedEtale
import SectionConjecture.PartI.MetroRed
import SectionConjecture.PartI.SplitNear
import SectionConjecture.PartI.SplitNormFrobenius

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
`eq:splittrace`). By `exists_frobeniusBound_of_no_geometric_p_torsion` (§2, `intnorms.tex`
l.113–126), the finite list admits a common Frobenius bound `D₀ ≥ 2`. The factorization
transfers it to `D = D₀ * (a + 1)` for every model, regardless of the number of factors.
For fixed `E` and `D`, `PartI.uniform_trace_of_good_reduction` descends the estimate of
`PartI.uniform_good_trace` to `k` with one constant for all these models. -/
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
  have := PartI.charP_geometric_intSubring p E
  obtain ⟨D₀, hD₀, hY'⟩ := exists_common_frobeniusBound p Y hY
  let D := D₀ * (a + 1)
  have hD : 2 ≤ D := hD₀.trans (Nat.le_mul_of_pos_right D₀ (Nat.succ_pos a))
  obtain ⟨C, hC⟩ := PartI.uniform_trace_of_good_reduction p hp hD E
  refine ⟨D, hD, C, fun B 𝒜 hfac ↦ ?_⟩
  obtain ⟨r, l, hfac⟩ := hfac
  have hf : 𝒜.FrobeniusBound p D := by
    refine SAV.AbVar.GoodModel.frobeniusBound_of_factorization (D₀ := D₀) (by omega) a
      (fun i ↦ Y (l i)) (fun i ↦ hY' (l i)) ?_
    intro R _ _ f
    obtain ⟨u, v, hcomp, hker⟩ := hfac R f
    exact ⟨u, v, hcomp, fun x hx i ↦ hker (iterateFrobenius R p D) x hx i⟩
  exact hC B 𝒜 hf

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

/-- **The lifts of a point of `C_b` to `Z_n` are a torsor under `U/p^{n−b}U`, with an affine
Galois action** (`lem:splitcount`, draft §4 l.291–296: over one point, "the lifts are a torsor
for `U/p^{n−b}U` by multiplication by `p^b` into `U/p^nU`. Frobenius acts affinely on this set,
with linear part a fixed power of the Frobenius of `U`"). Here `U/p^{n−b}U = T/(L + p^{n−b}T)`.
Let `σ ∈ Aut(ℂ_p/k)` fix the point `q ∈ C_b(ℂ_p)` and preserve `O_{ℂ_p}`, so that it preserves
`L`. Then there is a bijection `e` from the lifts of `q` to `T/(L + p^{n−b}T)` and an `a` with
`e(σ Q') = σ e(Q') + a`.

Proof: `C_n → Z_n` is the quotient by the free action of `H = (p^b L + p^n T)/p^n T`, so the
points of `Z_n` over `ℂ_p` are the `H`-orbits of points of `C_n`, on which `T` acts through
`J[p^n]` by the deck translations (`deckTate`). The lifts of `q` to `C_n` are a torsor under
`J[p^{n−b}] = p^b T/p^n T`, since `ℂ_p` is algebraically closed and `[p^{n−b}]` is onto. So the
lifts to `Z_n` are a torsor under `p^b T/(p^b L + p^n T)`, which `x ↦ p^b x` identifies with
`T/(L + p^{n−b}T)` as `T` is torsion-free. Fix a lift `Q₀`, put `e(t · Q₀) = t` and
`σ Q₀ = a · Q₀`. Then `σ(t · Q₀) = σ(t) · σ Q₀`, since conjugation by `σ` acts on the deck
translations through the Galois action on `T` (`galoisConjAut_deckQuot_mk`). -/
theorem lifts_torsor (𝒢 : GoodModels 𝒥 z (placeSubring p (algebraMap k ℂ_[p]))) {b n : ℕ}
    (hbn : b ≤ n) (qZ : ZQuotient 𝒥 z 𝒢 ℂ_[p] (comap_padicComplexInt p) p b n)
    (q : SAV.spec k ℂ_[p] ⟶ cover 𝒥 z (p ^ b)) (σ : ℂ_[p] ≃ₐ[k] ℂ_[p])
    (hσ : SAV.specMap (σ : ℂ_[p] →ₐ[k] ℂ_[p]) ≫ q = q)
    (hσO : ∀ x, σ x ∈ PadicComplexInt p ↔ x ∈ PadicComplexInt p) :
    ∃ e : {Q' : SAV.spec k ℂ_[p] ⟶ qZ.curve.toOver // Q' ≫ rho hbn qZ = q} ≃
        tate 𝒥 ℂ_[p] p ⧸
          (connected 𝒥 z 𝒢 (comap_padicComplexInt p) p ⊔ ((p : ℤ_[p]) ^ (n - b)) • ⊤),
      ∃ a, ∀ Q₁ Q₂, Q₂.1 = SAV.specMap (σ : ℂ_[p] →ₐ[k] ℂ_[p]) ≫ Q₁.1 → ∀ x,
        e Q₁ = Submodule.Quotient.mk x → e Q₂ = Submodule.Quotient.mk (galoisTate 𝒥 p σ x) + a :=
  exists_lifts_equiv hbn qZ (rho hbn qZ) (π_rho hbn qZ)
    (fun σ' _ ht ↦ galoisTate_mem_connected_padic p 𝒢 σ' ht) q σ hσ

-- The statement keeps the section's `[CharZero k]`, although the proof does not use it.
set_option linter.unusedSectionVars false in
/-- **A Frobenius element whose action on `U` is `1 + p E` with `det E ≠ 0`** (`lem:splitcount`,
draft §4 l.294–300: "Use a further fixed power so that the linear part `D` is `1` modulo `p`
(...). The map `D − 1` has nonzero determinant since the residual abelian variety has only
finitely many points over the corresponding finite field"). For `K₀/k` finite in `ℂ_p` there is
`σ ∈ Aut(ℂ_p/K₀)` preserving `O_{ℂ_p}` that acts on `U = T/L` as `1 + p E` with `det E ≠ 0`, in
any basis of `U`, given by a surjection `φ : T → ℤ_p^f` with kernel `L`.

Proof: extend by continuity an element of `Gal(k̄/K₀)` that induces `Frob^r` on the residue
field `𝔽̄_p`, where `Frob` generates the Galois group of the residue field `𝔽_Q` of `K₀`. It
preserves `O_{ℂ_p}`, and acts on `U = T_p 𝒜₀(𝔽̄_p)` through `Frob^r`
(`GoodModel.tateReduction_map`), by `Φ^r` say. Choose `r` with `Φ^r ≡ 1 (mod p)`: `GL_f(𝔽_p)` is
finite. A nonzero `u ∈ U` with `Φ^r u = u` would give points of `𝒜₀(𝔽_{Q^r})[p^∞]` of every
order, but `𝒜₀(𝔽_{Q^r})` is finite. So `Φ^r − 1 = p E` with `det E ≠ 0`. Both conditions are
invariant under a change of basis. -/
theorem exists_frobenius_one_add_mul (𝒢 : GoodModels 𝒥 z (placeSubring p (algebraMap k ℂ_[p])))
    (K₀ : IntermediateField k ℂ_[p]) (hK₀ : FiniteDimensional k K₀) :
    ∃ σ : ℂ_[p] ≃ₐ[k] ℂ_[p], (∀ x ∈ K₀, σ x = x) ∧
      (∀ x, σ x ∈ PadicComplexInt p ↔ x ∈ PadicComplexInt p) ∧
      ∀ φ : tate 𝒥 ℂ_[p] p →ₗ[ℤ_[p]] (Fin (𝒢.jac.pRank p) → ℤ_[p]), Function.Surjective φ →
        LinearMap.ker φ = connected 𝒥 z 𝒢 (comap_padicComplexInt p) p →
        ∃ E : Matrix (Fin (𝒢.jac.pRank p)) (Fin (𝒢.jac.pRank p)) ℤ_[p], E.det ≠ 0 ∧
          ∀ t, φ (galoisTate 𝒥 p σ t) = φ t + (p : ℤ_[p]) • E.mulVec (φ t) := by
  obtain ⟨σ, hσK, hσO, h1, h2⟩ := exists_galoisTate_sub_mem p 𝒥 z 𝒢 K₀ hK₀
  exact ⟨σ, hσK, hσO, fun φ hφs hφk => exists_one_add_smul_matrix _ (galoisTate 𝒥 p σ)
    (fun _ ht => 𝒢.jac.map_mem_connectedTate _ p σ hσO ht) h1 h2 φ hφs hφk⟩

omit [CharZero k] [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
  [IsScalarTower ℚ_[p] k ℂ_[p]] in
private theorem specMap_mul (σ τ : ℂ_[p] ≃ₐ[k] ℂ_[p]) :
    SAV.specMap ((σ * τ : ℂ_[p] ≃ₐ[k] ℂ_[p]) : ℂ_[p] →ₐ[k] ℂ_[p]) =
      SAV.specMap (σ : ℂ_[p] →ₐ[k] ℂ_[p]) ≫ SAV.specMap (τ : ℂ_[p] →ₐ[k] ℂ_[p]) := by
  rw [← SAV.specMap_comp]
  rfl

omit [CharZero k] [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
  [IsScalarTower ℚ_[p] k ℂ_[p]] in
private theorem specMap_one :
    SAV.specMap ((1 : ℂ_[p] ≃ₐ[k] ℂ_[p]) : ℂ_[p] →ₐ[k] ℂ_[p]) = 𝟙 _ :=
  SAV.specMap_id

omit [CharZero k] [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
  [IsScalarTower ℚ_[p] k ℂ_[p]] in
private theorem specMap_inv_mul (σ : ℂ_[p] ≃ₐ[k] ℂ_[p]) :
    SAV.specMap ((σ⁻¹ : ℂ_[p] ≃ₐ[k] ℂ_[p]) : ℂ_[p] →ₐ[k] ℂ_[p]) ≫
      SAV.specMap (σ : ℂ_[p] →ₐ[k] ℂ_[p]) = 𝟙 _ := by
  rw [← specMap_mul, inv_mul_cancel, specMap_one]

omit [CharZero k] [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
  [IsScalarTower ℚ_[p] k ℂ_[p]] in
private theorem specMap_mul_inv (σ : ℂ_[p] ≃ₐ[k] ℂ_[p]) :
    SAV.specMap (σ : ℂ_[p] →ₐ[k] ℂ_[p]) ≫
      SAV.specMap ((σ⁻¹ : ℂ_[p] ≃ₐ[k] ℂ_[p]) : ℂ_[p] →ₐ[k] ℂ_[p]) = 𝟙 _ := by
  rw [← specMap_mul, mul_inv_cancel, specMap_one]

/-- **Lemma 4.2 over one point** (`lem:splitcount`, draft §4 l.290–319): the lifts to `Z_n` of
one unramified point of `C_b` fall into `O((1+n) p^{(f−1)n})` orbits under `Aut(ℂ_p/k)`. From
`lifts_torsor`, `exists_frobenius_one_add_mul` and the orbit count `card_orbits_affine_le`. -/
theorem splitcount_point (hp2 : p ≠ 2)
    (𝒢 : GoodModels 𝒥 z (placeSubring p (algebraMap k ℂ_[p]))) {b : ℕ}
    (q : SAV.spec k ℂ_[p] ⟶ cover 𝒥 z (p ^ b)) (hq : IsUnramifiedPoint q) :
    ∃ C : ℕ, ∀ n (hbn : b ≤ n) (qZ : ZQuotient 𝒥 z 𝒢 ℂ_[p] (comap_padicComplexInt p) p b n),
      ∃ R : Finset (SAV.spec k ℂ_[p] ⟶ qZ.curve.toOver),
        R.card ≤ C * (n + 1) * p ^ ((𝒢.jac.pRank p - 1) * n) ∧
        ∀ Q' : SAV.spec k ℂ_[p] ⟶ qZ.curve.toOver, Q' ≫ rho hbn qZ = q →
          ∃ σ : ℂ_[p] ≃ₐ[k] ℂ_[p], ∃ r ∈ R, Q' = SAV.specMap (σ : ℂ_[p] →ₐ[k] ℂ_[p]) ≫ r := by
  classical
  have hp : p.Prime := Fact.out
  obtain ⟨K₀, hK₀, -, q', rfl⟩ := hq
  obtain ⟨σ, hσK, hσO, hσU⟩ := exists_frobenius_one_add_mul p 𝒥 z 𝒢 K₀ hK₀
  set f := 𝒢.jac.pRank p
  have hσ : SAV.specMap (σ : ℂ_[p] →ₐ[k] ℂ_[p]) ≫ SAV.specMap K₀.val ≫ q' =
      SAV.specMap K₀.val ≫ q' := by
    rw [← Category.assoc, ← SAV.specMap_comp]
    congr 2
    ext x
    exact hσK x x.2
  have hσ' : SAV.specMap ((σ⁻¹ : ℂ_[p] ≃ₐ[k] ℂ_[p]) : ℂ_[p] →ₐ[k] ℂ_[p]) ≫
      SAV.specMap K₀.val ≫ q' = SAV.specMap K₀.val ≫ q' := by
    conv_lhs => rw [← hσ, ← Category.assoc, specMap_inv_mul, Category.id_comp]
  -- `U = T/L` with a basis: `φ : T → ℤ_p^f`, onto with kernel `L`
  have := Standard.free_specialTate 𝒢.jac (comap_padicComplexInt p) p
  have := Standard.finite_specialTate 𝒢.jac (comap_padicComplexInt p) p
  let bU := Module.finBasisOfFinrankEq ℤ_[p] _
    (Standard.finrank_specialTate 𝒢.jac (comap_padicComplexInt p) p)
  let φ : tate 𝒥 ℂ_[p] p →ₗ[ℤ_[p]] (Fin f → ℤ_[p]) :=
    bU.equivFun.toLinearMap ∘ₗ 𝒢.jac.tateReduction (comap_padicComplexInt p) p
  have hφs : Function.Surjective φ :=
    bU.equivFun.surjective.comp (Standard.tateReduction_surjective _ _ p)
  have hφk : LinearMap.ker φ = connected 𝒥 z 𝒢 (comap_padicComplexInt p) p :=
    LinearEquiv.ker_comp _ _
  obtain ⟨E, hE, hφE⟩ := hσU φ hφs hφk
  obtain ⟨v, hv⟩ := exists_reduction_one_add_mul E hE
  refine ⟨p ^ (f * v), fun n hbn qZ => ?_⟩
  obtain ⟨e, a, he⟩ := lifts_torsor p 𝒥 z 𝒢 hbn qZ _ σ hσ hσO
  obtain ⟨D, E', B, hD, hB, hDφ⟩ := hv (n - b)
  -- the reduction `T → (ℤ/p^m)^f`, with kernel `L + p^m T`
  let N := connected 𝒥 z 𝒢 (comap_padicComplexInt p) p ⊔
    ((p : ℤ_[p]) ^ (n - b)) • (⊤ : Submodule ℤ_[p] (tate 𝒥 ℂ_[p] p))
  let ψ : tate 𝒥 ℂ_[p] p → (Fin f → ZMod (p ^ (n - b))) := fun t i =>
    PadicInt.toZModPow (n - b) (φ t i)
  have hψadd (x y : tate 𝒥 ℂ_[p] p) : ψ (x + y) = ψ x + ψ y := by
    funext i
    simp [ψ]
  have hψsub (x y : tate 𝒥 ℂ_[p] p) : ψ x = ψ (x - y) + ψ y := by
    rw [← hψadd, sub_add_cancel]
  have hψ0 (x : tate 𝒥 ℂ_[p] p) : ψ x = 0 ↔ x ∈ N := by
    constructor
    · intro hx
      have hc (i : Fin f) : ∃ c : ℤ_[p], φ x i = (p : ℤ_[p]) ^ (n - b) * c := by
        have : φ x i ∈ RingHom.ker (PadicInt.toZModPow (p := p) (n - b)) :=
          congrFun hx i
        rwa [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at this
      choose c hc using hc
      obtain ⟨y, hy⟩ := hφs c
      have hL : x - ((p : ℤ_[p]) ^ (n - b)) • y ∈ connected 𝒥 z 𝒢 (comap_padicComplexInt p) p := by
        rw [← hφk, LinearMap.mem_ker, map_sub, map_smul, hy]
        funext i
        simp [hc]
      exact Submodule.mem_sup.mpr ⟨_, hL, _,
        Submodule.smul_mem_pointwise_smul y _ ⊤ Submodule.mem_top, sub_add_cancel _ _⟩
    · intro hx
      obtain ⟨l, hl, t, ht, rfl⟩ := Submodule.mem_sup.mp hx
      obtain ⟨y, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp ht
      rw [hψadd]
      have hl' : φ l = 0 := by rwa [← LinearMap.mem_ker, hφk]
      funext i
      simp only [ψ, hl', map_smul, Pi.zero_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        map_zero, map_mul, map_pow, map_natCast, zero_add]
      rw [← Nat.cast_pow, ZMod.natCast_self, zero_mul]
  let Ψ : tate 𝒥 ℂ_[p] p ⧸ N → (Fin f → ZMod (p ^ (n - b))) :=
    Quotient.lift ψ fun x y (h : N.quotientRel x y) => by
      rw [Submodule.quotientRel_def, ← hψ0] at h
      rw [hψsub x y, h, zero_add]
  have hΨmk (x : tate 𝒥 ℂ_[p] p) : Ψ (Submodule.Quotient.mk x) = ψ x := rfl
  have hΨadd (c d : tate 𝒥 ℂ_[p] p ⧸ N) : Ψ (c + d) = Ψ c + Ψ d := by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ d
    rw [← Submodule.Quotient.mk_add, hΨmk, hΨmk, hΨmk, hψadd]
  have hΨ : Function.Bijective Ψ := by
    constructor
    · intro c d hcd
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ c
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ d
      rw [hΨmk, hΨmk, hψsub x y, add_eq_right] at hcd
      exact (Submodule.Quotient.eq N).mpr ((hψ0 _).mp hcd)
    · intro w
      obtain ⟨t, ht⟩ := hφs fun i => (((w i).val : ℕ) : ℤ_[p])
      refine ⟨Submodule.Quotient.mk t, ?_⟩
      rw [hΨmk]
      funext i
      simp [ψ, ht]
  let e' := e.trans (Equiv.ofBijective Ψ hΨ)
  -- `σ` on the lifts
  let S := {Q' : SAV.spec k ℂ_[p] ⟶ qZ.curve.toOver // Q' ≫ rho hbn qZ = SAV.specMap K₀.val ≫ q'}
  let g : Equiv.Perm S :=
    { toFun := fun s => ⟨SAV.specMap (σ : ℂ_[p] →ₐ[k] ℂ_[p]) ≫ s.1, by
        rw [Category.assoc, s.2, hσ]⟩
      invFun := fun s => ⟨SAV.specMap ((σ⁻¹ : ℂ_[p] ≃ₐ[k] ℂ_[p]) : ℂ_[p] →ₐ[k] ℂ_[p]) ≫ s.1, by
        rw [Category.assoc, s.2, hσ']⟩
      left_inv := fun s => Subtype.ext (by
        change _ ≫ _ ≫ _ = _
        rw [← Category.assoc, specMap_inv_mul, Category.id_comp])
      right_inv := fun s => Subtype.ext (by
        change _ ≫ _ ≫ _ = _
        rw [← Category.assoc, specMap_mul_inv, Category.id_comp]) }
  have hgpow (j : ℤ) : ∀ s : S,
      ((g ^ j) s).1 = SAV.specMap ((σ ^ j : ℂ_[p] ≃ₐ[k] ℂ_[p]) : ℂ_[p] →ₐ[k] ℂ_[p]) ≫ s.1 := by
    induction j using Int.induction_on with
    | zero => intro s; rw [zpow_zero, zpow_zero, specMap_one, Category.id_comp]; rfl
    | succ j ih =>
      intro s
      rw [_root_.zpow_add_one, _root_.zpow_add_one, Equiv.Perm.mul_apply, ih, specMap_mul,
        Category.assoc]
      rfl
    | pred j ih =>
      intro s
      rw [_root_.zpow_sub_one, _root_.zpow_sub_one, Equiv.Perm.mul_apply, ih, specMap_mul,
        Category.assoc]
      rfl
  let F := affinePerm D (Ψ a)
  have he' (s : S) : e' (g s) = F (e' s) := by
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (e s)
    change Ψ (e (g s)) = (D : AddMonoid.End _) (Ψ (e s)) + Ψ a
    rw [he s (g s) rfl x hx.symm, hΨadd, ← hx, hΨmk, hΨmk]
    congr 1
    funext i
    simp only [ψ]
    rw [hDφ, hφE]
  obtain ⟨R₀, hR₀, hR₀s⟩ := exists_finset_zpow_orbit_reps e' F g he'
  refine ⟨R₀.map (Function.Embedding.subtype _), ?_, fun Q' hQ' => ?_⟩
  · rw [Finset.card_map]
    refine hR₀.trans ((card_orbits_affine_le hp hp2 D E' B hD hB (Ψ a)).trans ?_)
    calc (n - b + 1) * p ^ ((f - 1) * (n - b) + f * v)
        = (n - b + 1) * p ^ ((f - 1) * (n - b)) * p ^ (f * v) := by rw [pow_add, mul_assoc]
      _ ≤ (n + 1) * p ^ ((f - 1) * n) * p ^ (f * v) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega)
          (Nat.pow_le_pow_right hp.pos (Nat.mul_le_mul_left _ (by omega))))
      _ = p ^ (f * v) * (n + 1) * p ^ ((f - 1) * n) := by ring
  · obtain ⟨r, hr, j, hj⟩ := hR₀s ⟨Q', hQ'⟩
    refine ⟨σ ^ j, r.1, Finset.mem_map_of_mem _ hr, ?_⟩
    rw [← hgpow, ← hj]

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
  classical
  have hp2 : p ≠ 2 := by omega
  choose C hC using fun q : Q => splitcount_point p 𝒥 z hp2 𝒢 q.1 (hQ q.1 q.2)
  refine ⟨∑ q : Q, C q, fun n hbn qZ => ?_⟩
  choose R hRcard hR using fun q : Q => hC q n hbn qZ
  refine ⟨Finset.univ.biUnion R, ?_, fun Q' hQ' => ?_⟩
  · refine Finset.card_biUnion_le.trans ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_le_sum fun q _ => hRcard q
  · obtain ⟨σ, r, hr, rfl⟩ := hR ⟨_, hQ'⟩ Q' rfl
    exact ⟨σ, r, Finset.mem_biUnion.mpr ⟨_, Finset.mem_univ _, hr⟩, rfl⟩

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
  have hp' : p ≠ 2 := by omega
  obtain ⟨Q, hQ, n₀, hQn⟩ := splitnear_downstairs p 𝒥 z hp' hk hg 𝒢 b s H
  refine ⟨Q, hQ, n₀, fun n hbn hn qZ 𝒥Z E' hE' 𝒜 K' hK' hH P => ?_⟩
  obtain ⟨q, hq, q', hq'q, hcongr⟩ := hQn n hbn hn K' hK' hH P
  obtain ⟨Q', hQ'ρ, hred⟩ := splitnear_disk p 𝒥 z hp' hk hg 𝒢 hb hs hbn qZ (rho hbn qZ)
    (π_rho hbn qZ) (nearMap qZ 𝒥Z W) E' hE' 𝒜 K' hK' q' P (by rw [hcongr, hq'q])
  obtain ⟨y, hy, hxy⟩ := exists_eq_pow_smul_of_reductionMod_eq_zero p hp' E' hE' 𝒜 hs hred
  refine ⟨q, hq, Q', by rw [hQ'ρ, hq'q], y, hy, 1, one_pos, ?_⟩
  have hd : AV.baseChangePointEquiv (ofTC (imageAV qZ 𝒥Z W)) ℂ_[p] (p ^ (s - 1) • y) =
      nearPoint qZ 𝒥Z W (SAV.specMap K'.val ≫ P ≫ qZ.π) -
        nearPoint qZ 𝒥Z W (SAV.specMap (maxUnramified p k K').val ≫ Q') := by
    rw [hxy]
    exact AddEquiv.apply_symm_apply _ _
  rw [one_smul, ← map_nsmul, hd, sub_self]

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
