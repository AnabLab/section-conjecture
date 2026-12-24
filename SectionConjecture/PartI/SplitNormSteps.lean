import SectionConjecture.PartI.SplitNormLemmas
import SectionConjecture.AbelianVarieties.PointTraceGalois
import SectionConjecture.AbelianVarieties.PointTraceTower
import SectionConjecture.Standard.AxSenTatePoints
import SectionConjecture.Standard.GaloisTensor
import SectionConjecture.Standard.MultiplicativeTate
import SectionConjecture.Standard.ReductionKernelConjugate
import SectionConjecture.Standard.ReductionKernelTorsion
import SectionConjecture.Standard.JacobianTraces
import SectionConjecture.Foundations.AbelJacobiBaseChange

/-!
# The remaining steps of the proof of Theorem 4.3 (#890)

Draft §4, `splitlocal.tex` l.335–358. The proof of `SplitLocal.splitnorm` combines Lemma 4.1
(`splitgood`), (eq:splitnear) and Lemma 4.2 (`splitcount`) of `SplitNormLemmas.lean` with three
steps that the draft states in a sentence each. They are stated here.

* `splitnorm_orbitTrace` (l.340–348): the traces of `h_n(Q')` "agree on each orbit", and the
  trace of the approximant `Q'` over the field `K'` of a closed point of `C_n` is a positive
  multiple of the generator of `V_n` attached to its orbit;
* `splitnorm_nearTrace` (l.344–345 and l.352–356): if a point over `K'` is `p^{s−1}` times a point
  reducing to zero modulo `p`, up to torsion, then its trace is `p^{s−1}` times a `k`-rational
  point, up to torsion ("the trace of the difference still has valuation at least `s` by Galois
  invariance", and "a `k`-rational vector of valuation at least `s` divided by `p^{s−1}`
  exponentiates" to a point of `B_n(k)`);
* `splitnorm_closedPoints` (l.348–350, "divisor representation using `o_n`"): `a_n π_{n,*} P` is
  an integral combination of the traces `Tr_{K'/k} h_n(π_n x)` of closed points `x` of `C_n`.

The valuations of logarithms are stated in group form, as in `SplitNormLemmas.lean`.
-/

noncomputable section

namespace SectionConjecture.SplitLocal

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry LocalCover CpExt

section Steps

variable (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [Algebra k ℂ_[p]]

/-- **Traces over the orbit of a point** (draft §4 l.340–348: "These traces agree on each orbit",
and "The trace of the approximant differs from the corresponding generator of `V_n` only by a
positive integral factor"). Let `g : Z → B` be a morphism from a `k`-scheme to an abelian variety
and `r ∈ Z(ℂ_p)`. There is `τ ∈ B(k)` such that, whenever a conjugate `σ(r)` of `r` is defined
over a finite extension `K/k` in `ℂ_p`, by a point `x ∈ Z(K)`, the trace `Tr_{K/k} g(x)` is a
positive multiple of `τ`.

Proof: let `F ⊆ ℂ_p` be the field of definition of `r`, the image of the residue field of the
point of `Z` under `r`; it is finite over `k` as soon as some `x` exists, and take
`τ = Tr_{F/k} g(r)`, which is fixed by `Gal(k̄/k)` and so lies in `B(k)`. The field of definition
of `σ(r)` is `σ(F) ⊆ K`, so `Tr_{K/k} g(x) = [K : σ(F)] Tr_{σ(F)/k} g(σ(r))`, and the
`k`-embeddings of `σ(F)` are those of `F` composed with `σ⁻¹`, so `Tr_{σ(F)/k} g(σ(r)) = τ`. -/
theorem splitnorm_orbitTrace {Z : Over (Spec (.of k))} (B : SAV.AbVar k) (g : Z ⟶ B.sch)
    (r : SAV.spec k ℂ_[p] ⟶ Z) :
    ∃ τ : B.Point k, ∀ K : IntermediateField k ℂ_[p], FiniteDimensional k K →
      ∀ (x : SAV.spec k K ⟶ Z) (σ : ℂ_[p] ≃ₐ[k] ℂ_[p]),
        SAV.specMap K.val ≫ x = SAV.specMap (σ : ℂ_[p] →ₐ[k] ℂ_[p]) ≫ r →
        ∃ N : ℕ, 0 < N ∧ pointTrace p B K (Additive.ofMul (x ≫ g)) =
          N • B.map (Algebra.ofId k ℂ_[p]) τ := by
  -- `r` lies in an affine patch `i : Spec R → Z`, as the `k`-algebra map `f : R → ℂ_p`.
  obtain ⟨R, _, _, i, f, _, rfl⟩ := SAV.point_in_patch r
  -- The field of definition `F` of `r` is generated over `k` by the image of `f`.
  let F := IntermediateField.adjoin k (Set.range f)
  let fF : R →ₐ[k] F := f.codRestrict F.toSubalgebra fun y ↦
    IntermediateField.subset_adjoin k _ ⟨y, rfl⟩
  -- Each `x` as in the statement is `r_F` mapped along a `k`-embedding `F → K`, namely `σ`.
  have key (K : IntermediateField k ℂ_[p]) (x : SAV.spec k K ⟶ Z) (σ : ℂ_[p] ≃ₐ[k] ℂ_[p])
      (hx : SAV.specMap K.val ≫ x = SAV.specMap (σ : ℂ_[p] →ₐ[k] ℂ_[p]) ≫ SAV.specMap f ≫ i) :
      ∃ ι : F →ₐ[k] K, x = SAV.specMap ι ≫ SAV.specMap fF ≫ i := by
    let : Unique (SAV.spec k K).left := SAV.spec_singleton
    let : Unique (SAV.spec k ℂ_[p]).left := SAV.spec_singleton
    -- `x` lies in the patch too, so it is given by some `a : R → K`.
    obtain ⟨a, rfl⟩ := SAV.lift_spec_patch i x (by
      rintro _ ⟨y, rfl⟩
      have h := congrArg (fun z ↦ z.left default) hx
      simp only [Over.comp_left, Scheme.Hom.comp_apply] at h
      rw [Subsingleton.elim y ((SAV.specMap K.val).left default), h]
      exact Set.mem_range_self _)
    have ha : K.val.comp a = (σ : ℂ_[p] →ₐ[k] ℂ_[p]).comp f := by
      apply SAV.specMap_patch_injective i
      simp only [SAV.specMap_comp, Category.assoc]
      exact hx
    have hσ : F.map (σ : ℂ_[p] →ₐ[k] ℂ_[p]) ≤ K := by
      rw [IntermediateField.adjoin_map, IntermediateField.adjoin_le_iff]
      rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
      rw [← AlgHom.comp_apply, ← ha]
      exact (a y).2
    refine ⟨(IntermediateField.inclusion hσ).comp (F.equivMap _).toAlgHom, ?_⟩
    rw [← Category.assoc, ← SAV.specMap_comp]
    congr 2
    ext y
    exact (AlgHom.congr_fun ha y).trans rfl
  by_cases hF : FiniteDimensional k F
  · -- `τ` is `Tr_{F/k} g(r_F)`, which is `k`-rational.
    obtain ⟨τ, hτ⟩ :=
      exists_pointTrace_eq_map p B F (Additive.ofMul (SAV.specMap fF ≫ i ≫ g))
    refine ⟨τ, fun K _ x σ hx ↦ ?_⟩
    obtain ⟨ι, rfl⟩ := key K x σ hx
    obtain ⟨N, hN, h⟩ :=
      exists_pointTrace_map_eq_nsmul p B ι (Additive.ofMul (SAV.specMap fF ≫ i ≫ g))
    refine ⟨N, hN, ?_⟩
    rw [← hτ, ← h]
    simp only [Category.assoc]
    rfl
  · -- Otherwise there is no `x`: `F` embeds in every `K` as in the statement.
    refine ⟨0, fun K _ x σ hx ↦ (hF ?_).elim⟩
    obtain ⟨ι, -⟩ := key K x σ hx
    exact FiniteDimensional.of_injective ι.toLinearMap ι.injective

/-- A `k`-embedding `τ : K → ℂ_p` of an algebraic `K/k` extends to an isometric automorphism of
`ℂ_p/k`: extend it to some automorphism, then replace that by an isometric one agreeing with it
on `ℚ̄_p ⊇ K`. -/
theorem exists_isometric_algEquiv_comp_eq [Algebra ℚ_[p] k] [Algebra.IsAlgebraic ℚ_[p] k]
    [IsScalarTower ℚ_[p] k ℂ_[p]] (K : IntermediateField k ℂ_[p]) [Algebra.IsAlgebraic k K]
    (τ : K →ₐ[k] ℂ_[p]) :
    ∃ σ : ℂ_[p] ≃ₐ[k] ℂ_[p], (∀ z, ‖σ z‖ = ‖z‖) ∧ (σ : ℂ_[p] →ₐ[k] ℂ_[p]).comp K.val = τ := by
  obtain ⟨σ₀, hσ₀⟩ := Standard.exists_algEquiv_comp_eq_of_isAlgebraic K.val τ
  obtain ⟨σ, hσn, hσ⟩ := Standard.exists_algEquiv_norm_eq σ₀
  refine ⟨σ, hσn, AlgHom.ext fun z ↦ ?_⟩
  obtain ⟨w, hw⟩ := Standard.exists_algebraMap_eq_of_isAlgebraic p
    (((Algebra.IsAlgebraic.isAlgebraic (R := k) z).algHom K.val).restrictScalars ℚ_[p])
  change σ (K.val z) = τ z
  rw [← hσ₀, ← hw, hσ]

/-- **Traces of points near zero** (draft §4 l.344–345 and l.352–356). Let `k/ℚ_p` be finite,
`p` odd, `B/k` an abelian variety with a good model `𝒜` over `O_{E'}` for a finite `E'/k` in
`ℂ_p`, and `K/k` finite in `ℂ_p`. If `x ∈ B(K)` is `p^{s−1} y` up to torsion, for a point
`y ∈ B(ℂ_p)` reducing to zero modulo `p` on `𝒜`, then `Tr_{K/k} x = p^{s−1} R` up to torsion
for some `R ∈ B(k)`.

In the draft's terms: `v_B(log x) ≥ s` gives `v_B(Tr_{K/k} log x) ≥ s` "by Galois invariance"
of `v_B`, and "a `k`-rational vector of valuation at least `s` divided by `p^{s−1}` exponentiates
on the formal `p`-ball after a finite Galois extension giving good reduction. The resulting point
is `k`-rational by functoriality and uniqueness there." Proof: for `p` odd the formal logarithm
of `𝒜` maps the points reducing to zero modulo `p` isomorphically onto `p` times the Lie lattice.
Every `σ ∈ Aut(ℂ_p/k)` is continuous and carries `𝒜` to a good model of `B` over `O_{σ E'}`;
two good models agree over a common finite extension (Néron), so `σ y` reduces to zero modulo `p`
on `𝒜` as well. Thus `Tr_{K/k} x = p^{s−1} Y` up to torsion with `Y` reducing to zero, and
`log Y = p^{1−s} log Tr_{K/k} x` is `k`-rational. Then `R = exp(log Y)` is fixed by `Gal(k̄/k)`,
so `R ∈ B(k)`, and `Tr_{K/k} x − p^{s−1} R` has logarithm zero, so it is torsion. -/
theorem splitnorm_nearTrace [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [IsScalarTower ℚ_[p] k ℂ_[p]] (hp : p ≠ 2) (B : SAV.AbVar k)
    (E' : IntermediateField k ℂ_[p]) (hE' : FiniteDimensional k E')
    (𝒜 : (B.baseChange E').GoodModel (intSubring p E'))
    (K : IntermediateField k ℂ_[p]) (hK : FiniteDimensional k K) (x : B.Point K)
    (y : (B.baseChange E').Point ℂ_[p])
    (hy : 𝒜.reductionMod (comap_padicComplexInt_intSubring p E')
      (Ideal.span {(p : PadicComplexInt p)}) y = 0)
    (s m : ℕ) (hm : 0 < m)
    (h : m • (B.map K.val x - p ^ (s - 1) • AV.baseChangePointEquiv B ℂ_[p] y) = 0) :
    ∃ R : B.Point k, ∃ j : ℕ, 0 < j ∧
      j • (pointTrace p B K x - B.map (Algebra.ofId k ℂ_[p]) (p ^ (s - 1) • R)) = 0 := by
  classical
  have : Algebra.IsAlgebraic ℚ_[p] k := Algebra.IsAlgebraic.of_finite ℚ_[p] k
  have : Algebra.IsAlgebraic k K := Algebra.IsAlgebraic.of_finite k K
  have : Fintype (K →ₐ[k] ℂ_[p]) := Fintype.ofFinite _
  obtain ⟨e, he⟩ : ∃ e, e = AV.baseChangePointEquiv (k := E') B ℂ_[p] := ⟨_, rfl⟩
  rw [← he] at h
  obtain ⟨red, hred⟩ : ∃ red, red = 𝒜.reductionMod (comap_padicComplexInt_intSubring p E')
      (Ideal.span {(p : PadicComplexInt p)}) := ⟨_, rfl⟩
  rw [← hred] at hy
  have hconj (σ : ℂ_[p] ≃ₐ[k] ℂ_[p]) (hσ : ∀ z, ‖σ z‖ = ‖z‖) (z) (hz : red z = 0) :
      red (e.symm (B.map (σ : ℂ_[p] →ₐ[k] ℂ_[p]) (e z))) = 0 := by
    subst hred he
    have h₁ := Standard.reductionMod_map_eq_zero p B E' hE' 𝒜 1 σ hσ (y := z)
      (by rw [pow_one]; exact hz)
    rw [pow_one] at h₁
    exact h₁
  have htors (w : B.Point ℂ_[p]) (hw : red (e.symm w) = 0) {n : ℕ} (hn : 0 < n)
      (hnw : n • w = 0) : w = 0 := by
    subst hred he
    have h₁ := Standard.eq_zero_of_reductionMod_eq_zero_of_nsmul_eq_zero p hp E' hE' 𝒜 hw hn
      (by rw [← map_nsmul, hnw, map_zero])
    exact (AddEquiv.map_eq_zero_iff _).mp h₁
  choose σ hσn hστ using exists_isometric_algEquiv_comp_eq p K
  obtain ⟨t, ht, hmt⟩ : ∃ t, B.map K.val x = p ^ (s - 1) • e y + t ∧ m • t = 0 :=
    ⟨_, (add_sub_cancel _ _).symm, h⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = ∑ τ, B.map (σ τ : ℂ_[p] →ₐ[k] ℂ_[p]) (e y) := ⟨_, rfl⟩
  obtain ⟨T, hT'⟩ : ∃ T, T = ∑ τ, B.map (σ τ : ℂ_[p] →ₐ[k] ℂ_[p]) t := ⟨_, rfl⟩
  have hT : m • T = 0 := by
    rw [hT', Finset.smul_sum]
    exact Finset.sum_eq_zero fun τ _ ↦ by rw [← map_nsmul, hmt, map_zero]
  have htr : pointTrace p B K x = p ^ (s - 1) • Y + T := by
    rw [pointTrace_eq_sum p B K σ hστ, ht, hY, hT', Finset.smul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun τ _ ↦ by rw [map_add, map_nsmul]
  have hYred : red (e.symm Y) = 0 := by
    rw [hY, map_sum, map_sum]
    exact Finset.sum_eq_zero fun τ _ ↦ hconj (σ τ) (hσn τ) y hy
  have hYfix (ρ : ℂ_[p] ≃ₐ[k] ℂ_[p]) (hρ : ∀ z, ‖ρ z‖ = ‖z‖) :
      B.map (ρ : ℂ_[p] →ₐ[k] ℂ_[p]) Y = Y := by
    refine (red.comp e.symm.toAddMonoidHom).ker.map_eq_self_of_nsmul_add
      (fun z hz n hn hnz ↦ htors z (AddMonoidHom.mem_ker.mp hz) hn hnz)
      (B.map (ρ : ℂ_[p] →ₐ[k] ℂ_[p])) (fun z hz ↦ AddMonoidHom.mem_ker.mpr ?_)
      (pow_pos (Fact.out : p.Prime).pos _) hm htr hT (pointTrace_map p B K x ρ)
      (AddMonoidHom.mem_ker.mpr hYred)
    have h₁ := hconj ρ hρ (e.symm z) (AddMonoidHom.mem_ker.mp hz)
    rwa [AddEquiv.apply_symm_apply] at h₁
  obtain ⟨Q, hQ⟩ := Standard.exists_comp_eq_of_isometric_fixed p B.sch (Additive.toMul Y)
    fun ρ hρ ↦ congrArg Additive.toMul (hYfix ρ hρ)
  obtain ⟨R, hR'⟩ : ∃ R : B.Point k, R = Additive.ofMul Q := ⟨_, rfl⟩
  have hRY : B.map (Algebra.ofId k ℂ_[p]) R = Y := by
    rw [hR']
    exact congrArg Additive.ofMul hQ
  refine ⟨R, m, hm, ?_⟩
  have hR : B.map (Algebra.ofId k ℂ_[p]) (p ^ (s - 1) • R) = p ^ (s - 1) • Y := by
    rw [← hRY]
    exact map_nsmul _ _ _
  rw [hR, htr, add_sub_cancel_left, hT]

variable [CharZero k] {X : SmoothProjCurve k} (𝒥 : X.AbelJacobiSystem) (z : X.Point k)

omit [CharZero k] in
/-- `Y_k ≅ Y` is natural in `Y`. -/
@[reassoc]
theorem baseChangeSelfIso_inv_naturality {Y Y' : Over (Spec (.of k))} (f : Y ⟶ Y') :
    (baseChangeSelfIso Y).inv ≫ (baseChangeOver k k).map f = f ≫ (baseChangeSelfIso Y').inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
  ext1
  simp only [baseChangeSelfIso, Over.isoMk_hom_left, asIso_hom, Over.comp_left,
    Over.pullback_map_left]
  exact Limits.pullback.lift_fst _ _ _

/-- **Divisor representation** (draft §4 l.348–350: "This holds for the entire local Jacobian by
divisor representation using `o_n`"). Every `P ∈ J_{C_n}(k)` gives `a_n π_{n,*} P` as an
integral combination `Σ c_i Tr_{K_i/k} h_n(π_n x_i)` of traces over closed points
`x_i ∈ C_n(K_i)`, `K_i/k` finite in `ℂ_p`.

Proof: `C_n` has the `k`-point `o_n` over `z`, so `J_{C_n}(k) = Pic⁰(C_n)` and `P` is the class
of a `k`-rational divisor `Σ c_x x` of degree zero, a combination of closed points. A closed point
`x` with residue field `K ⊆ ℂ_p` has `[x] − [K : k] [o_n] = Tr_{K/k} [x_K − o_n]`, as its base
change to `k̄` is the sum of its conjugates. The pushforward satisfies
`π_{n,*} [y − o_n] = [π_n y − π_n o_n]` (`abelJacobi_pushforward`). The base point of `h_n` is any
`k`-point of `Z_n`: changing it changes `Tr_{K/k} h_n(π_n x)` by `[K : k]` times a constant, which
cancels in a divisor of degree zero. -/
theorem splitnorm_closedPoints (𝒢 : GoodModels 𝒥 z (placeSubring p (algebraMap k ℂ_[p])))
    (W : Submodule ℤ_[p] (tate 𝒥 ℂ_[p] p)) {b n : ℕ}
    (qZ : ZQuotient 𝒥 z 𝒢 ℂ_[p] (comap_padicComplexInt p) p b n)
    (𝒥Z : qZ.curve.AbelJacobiSystem) (Cn : SmoothProjCurve k)
    (e : Cn.toOver ≅ cover 𝒥 z (p ^ n)) (𝒥C : Cn.AbelJacobiSystem) (P : (ofTC 𝒥C.J).Point k) :
    ∃ (N : ℕ) (K : Fin N → IntermediateField k ℂ_[p]) (_ : ∀ i, FiniteDimensional k (K i))
      (x : ∀ i, SAV.spec k (K i) ⟶ cover 𝒥 z (p ^ n)) (c : Fin N → ℤ),
      (ofTC (imageAV qZ 𝒥Z W)).map (Algebra.ofId k ℂ_[p])
          (AbelianVariety.pointHom (𝒥C.pushforward 𝒥Z (e.hom ≫ qZ.π) ≫ imageProj qZ 𝒥Z W) k P) =
        ∑ i, c i • pointTrace p (ofTC (imageAV qZ 𝒥Z W)) (K i)
          (nearPoint qZ 𝒥Z W (x i ≫ qZ.π)) := by
  -- `o_n ∈ C_n(k)`, the base point of the cover, and `f = π_n` on `C_n`.
  set f : Cn.toOver ⟶ qZ.curve.toOver := e.hom ≫ qZ.π with hf
  let o : Cn.Point k :=
    (LocalCover.basePoint 𝒥 z (p ^ n) ≫ e.inv) ≫ (baseChangeSelfIso Cn.toOver).inv
  obtain ⟨N, K, hK, y, c, h⟩ :=
    𝒥C.toJacobianData.exists_eq_sum_finsum_abelJacobi o ℂ_[p] P
  refine ⟨N, K, hK, fun i ↦ y i ≫ e.hom, c, ?_⟩
  set g := 𝒥C.pushforward 𝒥Z f ≫ imageProj qZ 𝒥Z W with hg
  -- `π_{n,*} [y − o_n] = [π_n y − π_n o_n]`, followed by `a_n`.
  have key : (baseChangeSelfIso Cn.toOver).inv ≫ 𝒥C.abelJacobi k o ≫
      (baseChangeSelfIso 𝒥C.J.toOver).hom ≫ AbelianVariety.Hom.toOverHom g =
        f ≫ nearMap qZ 𝒥Z W := by
    have h₁ := 𝒥C.abelJacobi_pushforward 𝒥Z f k o
    have h₂ : (AbelianVariety.Hom.toOverHom
        (AbelianVariety.Hom.baseChange (𝒥C.pushforward 𝒥Z f) k)) ≫
          (baseChangeSelfIso 𝒥Z.J.toOver).hom =
        (baseChangeSelfIso 𝒥C.J.toOver).hom ≫
          AbelianVariety.Hom.toOverHom (𝒥C.pushforward 𝒥Z f) := by
      ext1
      exact toOverHom_baseChange_fst _
    have h₃ : o ≫ SmoothProjCurve.baseChangeMap f k =
        qZ.basePoint ≫ (baseChangeSelfIso qZ.curve.toOver).inv := by
      simp only [o, Category.assoc, baseChangeSelfIso_inv_naturality, Iso.inv_hom_id_assoc, f,
        CoverQuotient.basePoint]
    have h₂' : AbelianVariety.Hom.toOverHom
        (AbelianVariety.Hom.baseChange (𝒥C.pushforward 𝒥Z f) k) ≫
          (baseChangeSelfIso 𝒥Z.J.toOver).hom ≫ AbelianVariety.Hom.toOverHom (imageProj qZ 𝒥Z W) =
        (baseChangeSelfIso 𝒥C.J.toOver).hom ≫
          AbelianVariety.Hom.toOverHom (𝒥C.pushforward 𝒥Z f) ≫
            AbelianVariety.Hom.toOverHom (imageProj qZ 𝒥Z W) := by
      exact (Category.assoc _ _ _).symm.trans ((h₂ =≫ _).trans (Category.assoc _ _ _))
    rw [hg, AbelianVariety.Hom.toOverHom_comp]
    refine (congrArg (fun t ↦ (baseChangeSelfIso Cn.toOver).inv ≫ 𝒥C.abelJacobi k o ≫ t)
      h₂'.symm).trans ?_
    rw [reassoc_of% h₁, h₃]
    exact baseChangeSelfIso_inv_naturality_assoc f _
  have hcomm : ∀ {R S : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
      (φ : R →ₐ[k] S) (Q : (ofTC 𝒥C.J).Point R),
      (ofTC (imageAV qZ 𝒥Z W)).map φ (AbelianVariety.pointHom g R Q) =
        AbelianVariety.pointHom g S ((ofTC 𝒥C.J).map φ Q) := fun φ Q ↦
    congrArg Additive.ofMul (Category.assoc (SAV.specMap φ) (Additive.toMul Q) _).symm
  rw [hcomm, h, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have := hK i
  rw [map_zsmul, pointTrace, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, map_sum,
    AddMonoidHom.finsetSum_apply]
  congr 1
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  refine (hcomm σ _).symm.trans ?_
  congr 1
  change Additive.ofMul ((y i ≫ (baseChangeSelfIso Cn.toOver).inv ≫ 𝒥C.abelJacobi k o ≫
      (baseChangeSelfIso 𝒥C.J.toOver).hom) ≫ AbelianVariety.Hom.toOverHom g) =
    Additive.ofMul (((y i ≫ e.hom) ≫ qZ.π) ≫ nearMap qZ 𝒥Z W)
  have key' : y i ≫ (baseChangeSelfIso Cn.toOver).inv ≫ 𝒥C.abelJacobi k o ≫
      (baseChangeSelfIso 𝒥C.J.toOver).hom ≫ AbelianVariety.Hom.toOverHom g =
        ((y i ≫ e.hom) ≫ qZ.π) ≫ nearMap qZ 𝒥Z W := by
    rw [key, hf]
    simp only [Category.assoc]
  exact congrArg Additive.ofMul (((Category.assoc _ _ _).trans (congrArg (y i ≫ ·)
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))))).trans key')

end Steps

end SectionConjecture.SplitLocal
