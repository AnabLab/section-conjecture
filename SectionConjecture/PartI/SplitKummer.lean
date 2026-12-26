import OAI.AlgebraicGeometry.FormalGeometry.Completion.SchemeFlatCompositionDescent
import SectionConjecture.AbelianVarieties.GoodModelBaseChangeAV
import SectionConjecture.PartI.KummerResidue
import SectionConjecture.PartI.RowCoverPullback
import SectionConjecture.PartI.SelectedRow
import SectionConjecture.PartI.SpecialKummerPairing
import SectionConjecture.PartI.SpecialKummerReduction
import SectionConjecture.PartI.SpecialKummerRoot
import SectionConjecture.PartI.SplitNear.EtaleTower
import SectionConjecture.PartI.SplitPullback
import SectionConjecture.Standard.CurveFunctionFieldBaseChange
import SectionConjecture.Standard.EtaleUnramified
import SectionConjecture.Standard.SpecialFibreGenus
import TauCeti.FieldTheory.FunctionField.Place.Extension.Existence

/-!
# The Kummer function of a selected row (#2505)

Step (b) of the D3 + D4 assembly (`SplitPieces.exists_kummer_of_isSelected`,
`SplitResidueSteps.lean`): for a selected row, the cyclic cover `D_χ → X` is `u^{p^b} = f` over
`ℂ_p`, with `f` a unit at the special fibre valuation `O_X`, `div f ∈ p^b Div(F_X)`, and `f̄` not a
`p`-th power (`splitlocal.tex` l.98–104, `metrodisks.tex` l.28–47 and l.62–73). The pieces:

* `LocalCover.CoverQuotient.isGalois_functionField`: the function field of `C_N / H` over `Ω` is
  Galois over that of `X`, with group `J[N](Ω)/H`;
* `LocalCover.CoverQuotient.isFinite_etale_toCurve`: `C_N / H → X_k` is finite étale, since
  flatness descends along the faithfully flat `C_N → C_N / H`;
* `ramificationIdx_eq_one_of_ramIndex_eq_one`: a place unramified in the sense of `WeilCurves`
  is unramified in the sense of TauCeti;
* `exists_principal_eq_smul_of_pow_eq`: in an unramified extension, an element of `F` with an
  `n`-th root has its divisor in `n Div(F)`;
* `OverInt.exists_valuation_eq_algebraMap`: every value of `O_X` on `F_X` is a value of `ℂ_p`;
* `SplitPieces.surjective_of_isSelected`: an extension of a selected row is onto;
* `SplitPieces.exists_specialKummerDivisor_of_isUnit`: the geometric input, a degree-`p` root
  with nontrivial special divisor class;
* `SplitPieces.pow_ne_residue_of_isSelected`: the residue of a Kummer generator of `D_χ → X` which
  is a unit at `O_X` is not a `p`-th power.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing TauCeti.AlgebraicGeometry
open scoped Pointwise
open OAI.AlgebraicGeometry.Picard.Homomorphisms.FinitePresentation.Construction
  (locallyOfFinitePresentation_of_comp_of_finiteType)
open OAI.AlgebraicGeometry.FormalGeometry.Completion.SchemeFlatCompositionDescent.Construction
  (scheme_flat_of_surjective_flat_composition)

namespace SectionConjecture

/-! ### The function field of a quotient of a local cover -/

/-- An étale morphism is locally quasi-finite. This copies the private lemma of the same name in
`LocalCoverCurve.lean`. -/
private theorem locallyQuasiFinite_of_etale {X Y : Scheme} (f : X ⟶ Y) [Etale f] :
    LocallyQuasiFinite f := by
  refine ⟨fun {U} hU {V} hV e => ?_⟩
  let := (f.appLE U V e).hom.toAlgebra
  have := (Etale.etale_appLE (f := f) hU hV e).toAlgebra
  exact inferInstanceAs (Algebra.QuasiFinite Γ(Y, U) Γ(X, V))

namespace LocalCover.CoverQuotient

variable {K : Type} [Field K] {X : SmoothProjCurve K} {𝒥 : X.AbelJacobiSystem}

/-- **The function field of `C_N / H` is Galois over that of `X`, with group `J[N](Ω)/H`**
(`splitlocal.tex` l.98–113, for the cyclic cover `D_χ = C_b / ker χ'`). Let `char K = 0`, `Ω`
algebraically closed and `N > 0`, and let `F_X` and `F_D` be the function fields of `X` and of
`C_N / H` over `Ω`, with `F_X → F_D` given by `C_N / H → X` (`h`). Then `F_D / F_X` is finite
Galois, with group `J[N](Ω)/H`.

Why: `(C_N)_Ω → X_Ω` is the pullback along the Abel map of `[N] : J_Ω → J_Ω`, a torsor under the
constant group `J[N](Ω)` acting by the translations, and `(C_N)_Ω` is connected
(`exists_smoothProjCurve`), so its function field is Galois over `F_X` with group `J[N](Ω)`. By
the universal property `descΩ`, `(C_N / H)_Ω` is the quotient of `(C_N)_Ω` by the translations by
`H`, whose function field is the fixed field of `H`; as `J[N](Ω)` is abelian, it is Galois over
`F_X` with group `J[N](Ω)/H`.

This needs further decomposition. -/
theorem isGalois_functionField [CharZero K] {z : X.Point K} {Ω : Type} [Field Ω] [IsAlgClosed Ω]
    [Algebra K Ω] {N : ℕ} (hN : 0 < N) {H : AddSubgroup (Torsion 𝒥 Ω N)}
    (q : CoverQuotient 𝒥 z Ω N H) {FX FD : Type} [Field FX] [Field FD] [Algebra Ω FX]
    [Algebra Ω FD] [Algebra FX FD] [IsScalarTower Ω FX FD]
    (ηX : SAV.spec Ω FX ⟶ X.baseChange Ω) (hηX : Flat ηX.left ∧ Mono ηX.left)
    (ηD : SAV.spec Ω FD ⟶ q.curve.baseChange Ω) (hηD : Flat ηD.left ∧ Mono ηD.left)
    (h : ηD ≫ (baseChangeOver K Ω).map (q.toCurve ≫ (curveSelfIso (X := X)).hom) =
      SAV.specMap (IsScalarTower.toAlgHom Ω FX FD) ≫ ηX) :
    FiniteDimensional FX FD ∧ IsGalois FX FD ∧
      Nonempty ((FD ≃ₐ[FX] FD) ≃* Multiplicative (Torsion 𝒥 Ω N ⧸ H)) := by
  sorry

/-- **`C_N / H → X_k` is finite étale** (`splitlocal.tex` l.98–104: `D_χ → X` is a cyclic étale
cover), for `char k = 0`, `Ω` algebraically closed and `N > 0`. As `H` is stable under `Aut(Ω/k)`
(`map_torsionGalois_le`), `π : C_N → C_N / H` is a finite étale surjection
(`isFinite_etale_surjective`) and `C_N / H → X_k` is formally unramified
(`formallyUnramified_toCurve`). It is flat, as its composite with `π` is the étale map
`C_N → X_k` (`etale_toCurve`) and flatness descends along `π`, and locally of finite presentation,
hence étale. It is proper, as `C_N / H` is proper over `k`, and locally quasi-finite, hence
finite. -/
theorem isFinite_etale_toCurve {k : Type} [Field k] [Algebra K k] [CharZero k] {z : X.Point k}
    {Ω : Type} [Field Ω] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] [IsAlgClosed Ω]
    {N : ℕ} (hN : 0 < N) {H : AddSubgroup (Torsion 𝒥 Ω N)} (q : CoverQuotient 𝒥 z Ω N H) :
    IsFinite q.toCurve.left ∧ Etale q.toCurve.left := by
  have hH := q.map_torsionGalois_le hN
  obtain ⟨_, _, _⟩ := q.isFinite_etale_surjective hN hH
  have : FormallyUnramified q.toCurve.left := q.formallyUnramified_toCurve hN hH
  have : Etale (LocalCover.toCurve 𝒥 z N).left := etale_toCurve 𝒥 z hN
  have : Flat (q.π.left ≫ q.toCurve.left) := by
    rw [← Over.comp_left, q.π_toCurve]
    infer_instance
  have : Flat q.toCurve.left := scheme_flat_of_surjective_flat_composition q.π.left q.toCurve.left
  have : Smooth (X.baseChange k).hom := (X.baseChangeCurve k).smooth
  have : IsProper (X.baseChange k).hom := (X.baseChangeCurve k).proper
  have : LocallyOfFinitePresentation q.toCurve.left := by
    refine locallyOfFinitePresentation_of_comp_of_finiteType (g := (X.baseChange k).hom) ?_
      inferInstance
    rw [Over.w]
    infer_instance
  have : Etale q.toCurve.left := Etale.of_formallyUnramified_of_flat _
  have : IsProper q.toCurve.left := by
    have : IsProper (q.toCurve.left ≫ (X.baseChange k).hom) := by
      rw [Over.w]
      infer_instance
    exact IsProper.of_comp q.toCurve.left (X.baseChange k).hom
  have : LocallyQuasiFinite q.toCurve.left := locallyQuasiFinite_of_etale _
  exact ⟨IsFinite.of_isProper_of_locallyQuasiFinite _, inferInstance⟩

end LocalCover.CoverQuotient

/-! ### Kummer generators of unramified extensions -/

/-- **Unramified places, from `WeilCurves` to TauCeti.** If every place of `E` has ramification
index `1` over `F` in the sense of `WeilCurves` (`ramIndex`, as `Standard.ramIndex_eq_one_of_etale`
gives), then so in the sense of TauCeti (`TauCeti.Place.ramificationIdx`): both measure the order
at a place of `E` of a uniformizer of the place below. -/
theorem ramificationIdx_eq_one_of_ramIndex_eq_one {k F E : Type} [Field k] [PerfectField k]
    [Field F] [Field E] [Algebra k F] [Algebra k E] [Algebra F E] [IsScalarTower k F E]
    [FiniteDimensional F E] [WeilCurves.FunctionField.IsFunctionField k F]
    [WeilCurves.FunctionField.IsFunctionField k E]
    (h : ∀ Q : WeilCurves.FunctionField.Place k E, WeilCurves.FunctionField.ramIndex F Q = 1)
    (P' : TauCeti.Place k E) : TauCeti.Place.ramificationIdx F P' = 1 := by
  have : Algebra.IsIntegral F E := Algebra.IsIntegral.of_finite F E
  obtain ⟨P, rfl⟩ := (Place.tauCetiEquiv (AlgEquiv.refl : E ≃ₐ[k] E)).surjective P'
  have h1 := h P.toWC
  rw [WeilCurves.FunctionField.ramIndex, Place.ord_toWC,
    ← Place.ord_tauCetiEquiv (AlgEquiv.refl : E ≃ₐ[k] E)] at h1
  simp only [AlgEquiv.coe_refl, id_eq] at h1
  rw [TauCeti.Place.ord_algebraMap_restrict k F] at h1
  exact_mod_cast Int.eq_one_of_mul_eq_one_right (Nat.cast_nonneg _) h1

/-- **The divisor of a Kummer generator of an unramified extension** (Stichtenoth, *Algebraic
Function Fields and Codes*, Prop. 3.7.3, the unramified case). Let `E/F` be a finite extension of
function fields over `k` in which no place of `E` is ramified, and `u ∈ E` with `u^n = f ∈ F^×`.
Then `div f = n D` for a divisor `D` of `F`: for a place `P'` of `E` over `P`,
`ord_P f = ord_{P'} f = n ord_{P'} u`. -/
theorem exists_principal_eq_smul_of_pow_eq {k F E : Type} [Field k] [Field F] [Field E]
    [Algebra k F] [Algebra k E] [Algebra F E] [IsScalarTower k F E] [FiniteDimensional F E]
    (hF : TauCeti.IsFunctionField k F) (hE : TauCeti.IsFunctionField k E)
    (hram : ∀ P' : TauCeti.Place k E, TauCeti.Place.ramificationIdx F P' = 1)
    {f : Fˣ} {u : E} {n : ℕ} (hu : u ^ n = algebraMap F E f) :
    ∃ D : TauCeti.Divisor k F, TauCeti.Divisor.principal hF f = (n : ℤ) • D := by
  have : Algebra.IsIntegral F E := Algebra.IsIntegral.of_finite F E
  have hdvd : ∀ P : TauCeti.Place k F, (n : ℤ) ∣ P.ord (f : F) := by
    intro P
    obtain ⟨P', rfl⟩ := TauCeti.Place.restrict_surjective_of_finiteDimensional hF hE P
    refine ⟨P'.ord u, ?_⟩
    have h1 := TauCeti.Place.ord_algebraMap_restrict k F P' (f : F)
    rw [hram P', Nat.cast_one, one_mul, ← hu, TauCeti.Place.ord_pow] at h1
    exact h1.symm
  refine ⟨(TauCeti.Divisor.principal hF f).mapRange (fun m ↦ m / (n : ℤ)) (by simp), ?_⟩
  ext P
  have h1 : TauCeti.AlgebraicGeometry.WeilDivisor.coeff
      ((TauCeti.Divisor.principal hF f).mapRange (fun m ↦ m / (n : ℤ)) (by simp)) P =
        P.ord (f : F) / n := by
    rw [← TauCeti.Divisor.coeff_principal hF f P]
    rfl
  rw [TauCeti.AlgebraicGeometry.WeilDivisor.coeff_zsmul, h1, TauCeti.Divisor.coeff_principal,
    Int.mul_ediv_cancel' (hdvd P)]

/-! ### The values of a point of type II -/

namespace OverInt

open Polynomial

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra ℂ_[p] F] {W : ValuationSubring F}

/-- If a power `v(y)^m`, `m ≥ 1`, is a value of `ℂ_p`, then so is `v(y)`: `ℂ_p` is algebraically
closed, and the value group is torsion free. -/
theorem exists_valuation_eq_of_pow_eq {y : F} {m : ℕ} (hm : m ≠ 0) {d : ℂ_[p]}
    (hd : W.valuation y ^ m = W.valuation (algebraMap ℂ_[p] F d)) :
    ∃ c : ℂ_[p], W.valuation y = W.valuation (algebraMap ℂ_[p] F c) := by
  obtain ⟨c, rfl⟩ := IsAlgClosed.exists_pow_nat_eq d (Nat.pos_of_ne_zero hm)
  exact ⟨c, (pow_left_inj hm).mp (by rw [hd, map_pow, map_pow])⟩

/-- **Every value of a point of type II is a value of `ℂ_p`**: for `W` a valuation subring of a
field `F` of transcendence degree one over `ℂ_p`, over `𝒪_{ℂ_p}`, whose residue field is a function
field over `κ`, every `v(y)`, `y ≠ 0`, is `v(c)` for some `c ∈ ℂ_p`. Take `t ∈ W` with
transcendental residue; then `v(G(t))` is a value of `ℂ_p` for `G ∈ ℂ_p[X]`
(`exists_valuation_aeval_eq`). In an algebraic relation `∑ G_i(t) y^i = 0` the largest term is
attained twice, so `v(y)^m` is a value of `ℂ_p` for some `m ≥ 1`. -/
theorem exists_valuation_eq_algebraMap (hW : W.comap (algebraMap ℂ_[p] F) = PadicComplexInt p)
    (hF : Algebra.trdeg ℂ_[p] F = 1)
    (hκ : letI := Standard.residueAlgebra hW; TauCeti.IsFunctionField (κ p) (ResidueField W))
    {y : F} (hy : y ≠ 0) :
    ∃ c : ℂ_[p], W.valuation y = W.valuation (algebraMap ℂ_[p] F c) := by
  let _i := Standard.residueAlgebra hW
  have hvy : W.valuation y ≠ 0 := by simpa using hy
  -- if `v(c_i) v(y)^i = v(c_j) v(y)^j` with `i < j`, then `v(y)^{j-i}` is a value of `ℂ_p`
  have key : ∀ (i j : ℕ) (Ci Cj : ℂ_[p]), Cj ≠ 0 → i < j →
      W.valuation (algebraMap ℂ_[p] F Ci) * W.valuation y ^ i =
        W.valuation (algebraMap ℂ_[p] F Cj) * W.valuation y ^ j →
      ∃ c : ℂ_[p], W.valuation y = W.valuation (algebraMap ℂ_[p] F c) := by
    intro i j Ci Cj hCj hij h
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hij
    refine exists_valuation_eq_of_pow_eq (m := m + 1) m.succ_ne_zero (d := Ci / Cj) ?_
    have hvj : W.valuation (algebraMap ℂ_[p] F Cj) ≠ 0 := by simpa using hCj
    rw [map_div₀, map_div₀]
    refine eq_div_of_mul_eq hvj (mul_right_cancel₀ (pow_ne_zero i hvy) ?_)
    rw [h, add_assoc, pow_add (W.valuation y) i (m + 1)]
    ac_rfl
  -- a lift `t` of a transcendental residue
  obtain ⟨tb, htb, -⟩ := hκ
  obtain ⟨t, rfl⟩ := residue_surjective tb
  have htF : Transcendental ℂ_[p] (t : F) := by
    intro halg
    have hdeg := IsAlgClosed.degree_eq_one_of_irreducible ℂ_[p]
      (minpoly.irreducible halg.isIntegral)
    obtain ⟨c, hc⟩ := minpoly.natDegree_eq_one_iff.mp (natDegree_eq_of_degree_eq_some hdeg)
    have hc1 : c ∈ PadicComplexInt p := by
      rw [CpExt.mem_padicComplexInt_iff, ← valuation_algebraMap_le_one_iff hW, hc]
      exact (ValuationSubring.valuation_le_one_iff _ _).mpr t.2
    have : t = integralMap hW ⟨c, hc1⟩ := Subtype.ext hc.symm
    exact htb (this ▸ isAlgebraic_algebraMap (residue (PadicComplexInt p) ⟨c, hc1⟩))
  have hind : AlgebraicIndependent ℂ_[p] ![(t : F)] :=
    algebraicIndependent_iff_transcendental.mpr htF
  have hbasis := hind.isTranscendenceBasis_of_trdeg_le_of_finite (by rw [hF]; simp)
  have := hbasis.isAlgebraic
  set S := Algebra.adjoin ℂ_[p] (Set.range ![(t : F)])
  -- an algebraic relation `∑ Q_i y^i = 0` over `ℂ_p[t]`
  obtain ⟨Q, hQ0, hQ⟩ := Algebra.IsAlgebraic.isAlgebraic (R := S) y
  have hcoeff : ∀ i, ∃ g : ℂ_[p][X], aeval (t : F) g = (Q.coeff i : F) := by
    intro i
    have h : (Q.coeff i : F) ∈ Algebra.adjoin ℂ_[p] {(t : F)} := by
      simpa [S] using (Q.coeff i).2
    rw [Algebra.adjoin_singleton_eq_range_aeval] at h
    obtain ⟨g, hg⟩ := h
    exact ⟨g, hg⟩
  choose g hg using hcoeff
  set T : ℕ → F := fun i => (Q.coeff i : F) * y ^ i
  have hsum : ∑ i ∈ Finset.range (Q.natDegree + 1), T i = 0 := by
    rw [aeval_eq_sum_range] at hQ
    simpa [T, Algebra.smul_def] using hQ
  set s := Finset.range (Q.natDegree + 1)
  -- the largest term
  obtain ⟨i0, hi0, hmax⟩ := s.exists_max_image (fun i => W.valuation (T i)) ⟨0, by simp [s]⟩
  have hlead : T Q.natDegree ≠ 0 := by
    refine mul_ne_zero ?_ (pow_ne_zero _ hy)
    exact_mod_cast (leadingCoeff_ne_zero.mpr hQ0 : Q.coeff Q.natDegree ≠ 0)
  have hT0 : W.valuation (T i0) ≠ 0 := by
    intro h0
    have h1 := hmax Q.natDegree (by simp [s])
    rw [h0] at h1
    exact hlead ((Valuation.zero_iff _).mp (le_antisymm h1 zero_le))
  -- it is attained twice
  obtain ⟨j, hj, hle⟩ : ∃ j ∈ s.erase i0, W.valuation (T i0) ≤ W.valuation (T j) := by
    by_contra hcon
    push Not at hcon
    have h2 := Valuation.map_sum_lt W.valuation hT0 hcon
    rw [← Finset.add_sum_erase _ _ hi0] at hsum
    rw [eq_neg_of_add_eq_zero_right hsum, Valuation.map_neg] at h2
    exact lt_irrefl _ h2
  have hji : j ≠ i0 := Finset.ne_of_mem_erase hj
  have heq : W.valuation (T j) = W.valuation (T i0) :=
    le_antisymm (hmax j (Finset.mem_of_mem_erase hj)) hle
  -- the values of the coefficients are values of `ℂ_p`
  have hcoeffv : ∀ i, W.valuation (T i) ≠ 0 → ∃ C : ℂ_[p], C ≠ 0 ∧
      W.valuation (T i) = W.valuation (algebraMap ℂ_[p] F C) * W.valuation y ^ i := by
    intro i hi
    have hgi : g i ≠ 0 := by
      intro h0
      apply hi
      simp only [T, ← hg, h0, map_zero, zero_mul]
    obtain ⟨C, hC0, -, hCv⟩ := exists_valuation_aeval_eq hW htb hgi
    exact ⟨C, hC0, by simp only [T, map_mul, map_pow, ← hg, hCv]⟩
  obtain ⟨C0, hC00, hC0v⟩ := hcoeffv i0 hT0
  obtain ⟨C1, hC10, hC1v⟩ := hcoeffv j (heq ▸ hT0)
  rw [hC0v, hC1v] at heq
  rcases lt_or_gt_of_ne hji with hlt | hlt
  · exact key j i0 C1 C0 hC00 hlt heq
  · exact key i0 j C0 C1 hC10 hlt heq.symm

end OverInt

/-! ### The Kummer function of a selected row -/

namespace SplitPieces

open LocalCover SplitLocal SplitIsog SmoothProjCurve CpExt

/-- **An extension of a selected row is onto** (`splitlocal.tex` l.108–110: "the first coordinate
is still onto on `L`"). If `χ₀ : L → ℤ/p^b` is the restriction of a row at some level `n ≥ b`
which is selected by some `W`, then every `χ'` on `J[p^b](Ω)` restricting to `χ₀` is onto: by
`exists_rowChar_eq_one`, `χ₀` takes the value `1`. -/
theorem surjective_of_isSelected {K : Type} [Field K] {X : SmoothProjCurve K}
    {𝒥 : X.AbelJacobiSystem} {z : X.Point K} {O : ValuationSubring K} {𝒢 : GoodModels 𝒥 z O}
    {Ω : Type} [Field Ω] [Algebra K Ω] {V : ValuationSubring Ω}
    {hV : V.comap (algebraMap K Ω) = O} {p : ℕ} [Fact p.Prime] {b : ℕ}
    {W : Submodule ℤ_[p] (tate 𝒥 Ω p)} {χ₀ : connected 𝒥 z 𝒢 hV p →+ ZMod (p ^ b)}
    {χ' : Torsion 𝒥 Ω (p ^ b) →+ ZMod (p ^ b)}
    (hχ' : ∀ x : connected 𝒥 z 𝒢 hV p, χ' (torsionPoint 𝒥 p b x) = χ₀ x)
    (hsel : ∃ n, b ≤ n ∧ ∃ χ : Row 𝒢 hV p b n,
      (∀ x : connected 𝒥 z 𝒢 hV p,
        χ ⟨(levelSubmodule 𝒥 z 𝒢 hV p b n).mkQ x, Submodule.mem_map_of_mem x.2⟩ = χ₀ x) ∧
      RowCharacters.IsSelected (wSel 𝒢 hV p b n W) χ) :
    Function.Surjective χ' := by
  obtain ⟨n, hbn, χ, hχ, hselχ⟩ := hsel
  obtain ⟨l, hl⟩ := exists_rowChar_eq_one hbn hselχ
  have h1 : χ' (torsionPoint 𝒥 p b l) = 1 := by
    rw [hχ', ← hχ l]
    exact hl
  intro m
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective m
  exact ⟨a • torsionPoint 𝒥 p b l, by rw [map_zsmul, h1, zsmul_eq_mul, mul_one]⟩

variable (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [CharZero k] [Algebra ℚ_[p] k]
  [FiniteDimensional ℚ_[p] k] [Algebra k ℂ_[p]] [IsScalarTower ℚ_[p] k ℂ_[p]]

/-- **Special Kummer divisor at level one** (`splitlocal.tex`, lines 98–104,
`metrodisks.tex`, lines 28–47 and 62–73). The character is nonzero modulo `p` on
`T_mult`. There is a unit `a` at the generic point of the special fibre whose `p`-th
root belongs to the cover field and whose reduction has divisor `p D` for a
nonprincipal divisor `D`.

Proof, with the Abel–Jacobi values `α` at the centres of the places of `F_X`, which are Abel data
with an equivariant action of `Aut(ℂ_p/K)` (`SplitLocal.exists_abelIso_centreAbel`):
* (B)–(C) `T_mult ⊆ L^⊥` for the Weil pairing, so the mod-`p` character is `e_p(p^{b-1} ·, P)`
  for a point `P ∈ J[p]` that does not reduce to `0` (`exists_weilPairing_point`);
* (D) Jacobi inversion: `P = Σ_α D` with `deg D = 0`, and `p D = div a`; scaling by a constant
  makes `a` a unit at `O_X` (`OverInt.exists_valuation_eq_algebraMap`);
* (E) the deck formula on the cover `C_b → D_χ` gives the `p`-th root of `a` in `F_{D_χ}`
  (`exists_root_of_weilPairing_eq_zero`);
* (F) the divisor of `ā` is the reduction of `p D`, and its quotient by `p` is not principal, as
  `P` does not reduce to `0` (`exists_specialDivisor_of_reduction_ne_zero`). -/
theorem exists_specialKummerDivisor_of_isUnit (K : IntermediateField k ℂ_[p])
    [FiniteDimensional k K] {X : SmoothProjCurve K}
    {𝒥 : X.AbelJacobiSystem} {z : X.Point K}
    (𝒢 : GoodModels 𝒥 z (placeSubring p (algebraMap K ℂ_[p]))) {b : ℕ} (hb : 1 ≤ b)
    (χ' : Torsion 𝒥 ℂ_[p] (p ^ b) →+ ZMod (p ^ b))
    (qχ : CoverQuotient 𝒥 z ℂ_[p] (p ^ b) χ'.ker)
    (hunit : ∃ t ∈ Standard.multTate (ofTC 𝒥.J) (PadicComplexInt p) p,
      IsUnit (χ' (torsionPoint 𝒥 p b t)))
    {FX : Type} [Field FX] [Algebra ℂ_[p] FX]
    (ηX : SAV.spec ℂ_[p] FX ⟶ X.baseChange ℂ_[p]) (hηX : Flat ηX.left ∧ Mono ηX.left)
    (OX : OverInt p FX)
    (hOX : GoodModel.IsSpecialFibreValuation
      (𝒢.curve.toPadicComplexInt (X.baseChangeCurve ℂ_[p]) (Iso.refl _)) ηX OX)
    (hF₀ : TauCeti.IsFunctionField (κ p) (ResidueField OX.1))
    {FDχ : Type} [Field FDχ] [Algebra ℂ_[p] FDχ] [Algebra FX FDχ] [IsScalarTower ℂ_[p] FX FDχ]
    (ηχ : SAV.spec ℂ_[p] FDχ ⟶ qχ.curve.baseChange ℂ_[p]) (hηχ : Flat ηχ.left ∧ Mono ηχ.left)
    (hχX : ηχ ≫ (baseChangeOver K ℂ_[p]).map (qχ.toCurve ≫ (curveSelfIso (X := X)).hom) =
      SAV.specMap (IsScalarTower.toAlgHom ℂ_[p] FX FDχ) ≫ ηX) :
    ∃ (a : FX) (ha : OX.1.valuation a = 1) (y : FDχ) (a₀ : (ResidueField OX.1)ˣ)
      (D : TauCeti.Divisor (κ p) (ResidueField OX.1)),
      y ^ p = algebraMap FX FDχ a ∧
      residue OX.1 ⟨a, (OX.1.valuation_le_one_iff _).mp ha.le⟩ = a₀ ∧
      TauCeti.Divisor.principal hF₀ a₀ = (p : ℤ) • D ∧
      ¬ ∃ v, TauCeti.Divisor.principal hF₀ v = D := by
  have : NeZero ((p : ℕ) : ℂ_[p]) := ⟨Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero⟩
  have hFX : TauCeti.IsFunctionField ℂ_[p] FX :=
    (X.baseChangeCurve ℂ_[p]).isFunctionField_of_flat_mono ηX hηX
  obtain ⟨ab, aut, haut, hα, hgal⟩ := exists_abelIso_centreAbel 𝒥 z hFX ηX hηX
  obtain ⟨P, hPred, hPw⟩ := exists_weilPairing_point p K 𝒢 hb χ' hunit ab aut haut hgal
  -- (D) `P = Σ_α D` with `deg D = 0`, and `p D = div f`
  obtain ⟨D, hD, hDP⟩ := ab.exists_abelSum (P : (ofTC 𝒥.J).Point ℂ_[p])
  have hpP : (p : ℤ) • (P : (ofTC 𝒥.J).Point ℂ_[p]) = 0 :=
    (Submodule.mem_torsionBy_iff _ _).1 P.2
  obtain ⟨f, hf⟩ := ab.exists_principal ((p : ℤ) • D)
    (by rw [TauCeti.Divisor.degree_zsmul, hD, mul_zero]) (by rw [map_zsmul, hDP, hpP])
  -- scale `f` by a constant to a unit at `O_X`
  obtain ⟨c, hc⟩ := OverInt.exists_valuation_eq_algebraMap OX.2 hFX.trdeg_eq_one hF₀ f.ne_zero
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero, map_zero] at hc
    exact f.ne_zero ((map_eq_zero _).mp hc)
  let a : FXˣ := f * (Units.mk0 (algebraMap ℂ_[p] FX c) ((map_ne_zero _).mpr hc0))⁻¹
  have ha1 : OX.1.valuation (a : FX) = 1 := by
    simp only [a, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0, map_mul, map_inv₀, hc]
    exact mul_inv_cancel₀ (by rw [← hc]; simp)
  have hdiv : TauCeti.Divisor.principal hFX a = (p : ℤ) • D := by
    have h0 : TauCeti.Divisor.principal hFX
        (Units.mk0 (algebraMap ℂ_[p] FX c) ((map_ne_zero _).mpr hc0)) = 0 :=
      TauCeti.Divisor.principal_eq_zero_of_isAlgebraic hFX (isAlgebraic_algebraMap c)
    rw [TauCeti.Divisor.principal_mul, TauCeti.Divisor.principal_inv, h0, neg_zero, add_zero, hf]
  -- (E) the root, (F) the special divisor
  obtain ⟨y, hy⟩ := exists_root_of_weilPairing_eq_zero p K hb χ' qχ hFX ηX hηX ab hα ηχ hηχ hχX
    hdiv P hDP.symm hPw
  obtain ⟨a₀, D₀, h1, h2, h3⟩ := exists_specialDivisor_of_reduction_ne_zero p K 𝒢 hFX ηX hηX
    OX hOX hF₀ ab hα ha1 (D := D) (by rw [← hdiv]; rfl) (by rwa [hDP])
  exact ⟨a, ha1, y, a₀, D₀, hy, h1, h2, h3⟩

/-- **(b), the residue: the residue of a Kummer function of a selected row is not a `p`-th power**
(`splitlocal.tex` l.98–104, `metrodisks.tex` l.28–47 and l.62–73). Setting of
`exists_kummer_of_isSelected`: `χ₀` is a row of `L` at level `b`, the restriction of a selected
row (`hsel`), `χ'` an extension of `χ₀` to `J[p^b](ℂ_p)`, `D_χ = C_b / ker χ'` (`qχ`),
`F_X → F_{D_χ}` the map of function fields over `ℂ_p` (`hχX`), and `O_X` the valuation of the
special fibre of the good model of `X` (`hOX`). Let `F_{D_χ} = F_X(u)` with `u^{p^b} = f`, for
`f` a unit at `O_X`. Then the residue `f̄` is not a `p`-th power.

Selection gives a unit value on the multiplicative part (`exists_isUnit_of_isSelected`).
Take the degree-`p` witness from `exists_specialKummerDivisor_of_isUnit`. Its residue cannot
be a `p`-th power, since the special divisor class would then vanish. Transfer this to
the given generator by `pow_ne_residue_of_root`.

Finiteness of `K/k` ensures that the inertia definition of `multTate` gives `L^⊥` (#2518). -/
theorem pow_ne_residue_of_isSelected (K : IntermediateField k ℂ_[p]) [FiniteDimensional k K]
    {X : SmoothProjCurve K}
    {𝒥 : X.AbelJacobiSystem} {z : X.Point K}
    (𝒢 : GoodModels 𝒥 z (placeSubring p (algebraMap K ℂ_[p]))) {b : ℕ}
    (χ₀ : connected 𝒥 z 𝒢 (comap_padicComplexInt p) p →+ ZMod (p ^ b))
    (χ' : Torsion 𝒥 ℂ_[p] (p ^ b) →+ ZMod (p ^ b))
    (hχ' : ∀ x : connected 𝒥 z 𝒢 (comap_padicComplexInt p) p,
      χ' (torsionPoint 𝒥 p b x) = χ₀ x)
    (qχ : CoverQuotient 𝒥 z ℂ_[p] (p ^ b) χ'.ker)
    (hsel : ∃ n, b ≤ n ∧ ∃ χ : Row 𝒢 (comap_padicComplexInt p) p b n,
      (∀ x : connected 𝒥 z 𝒢 (comap_padicComplexInt p) p,
        χ ⟨(levelSubmodule 𝒥 z 𝒢 (comap_padicComplexInt p) p b n).mkQ x,
          Submodule.mem_map_of_mem x.2⟩ = χ₀ x) ∧
      RowCharacters.IsSelected (wSel 𝒢 (comap_padicComplexInt p) p b n
        (Standard.multTate (ofTC 𝒥.J) (PadicComplexInt p) p ⊔
          (p : ℤ_[p]) • connected 𝒥 z 𝒢 (comap_padicComplexInt p) p)) χ)
    {FX : Type} [Field FX] [Algebra ℂ_[p] FX]
    (ηX : SAV.spec ℂ_[p] FX ⟶ X.baseChange ℂ_[p]) (hηX : Flat ηX.left ∧ Mono ηX.left)
    (OX : OverInt p FX)
    (hOX : GoodModel.IsSpecialFibreValuation
      (𝒢.curve.toPadicComplexInt (X.baseChangeCurve ℂ_[p]) (Iso.refl _)) ηX OX)
    {FDχ : Type} [Field FDχ] [Algebra ℂ_[p] FDχ] [Algebra FX FDχ] [IsScalarTower ℂ_[p] FX FDχ]
    (ηχ : SAV.spec ℂ_[p] FDχ ⟶ qχ.curve.baseChange ℂ_[p]) (hηχ : Flat ηχ.left ∧ Mono ηχ.left)
    (hχX : ηχ ≫ (baseChangeOver K ℂ_[p]).map (qχ.toCurve ≫ (curveSelfIso (X := X)).hom) =
      SAV.specMap (IsScalarTower.toAlgHom ℂ_[p] FX FDχ) ≫ ηX)
    {f : FX} (hfX : OX.1.valuation f = 1) (pb : PowerBasis FX FDχ)
    (hpb : pb.gen ^ (p ^ b) = algebraMap FX FDχ f) (c : ResidueField OX.1) :
    c ^ p ≠ residue OX.1 ⟨f, (OX.1.valuation_le_one_iff _).mp hfX.le⟩ := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have hp : p.Prime := Fact.out
  have hpbpos := pow_pos hp.pos b
  obtain ⟨hfin, hgal, ⟨e⟩⟩ := qχ.isGalois_functionField hpbpos ηX hηX ηχ hηχ hχX
  let e' := e.trans (AddEquiv.toMultiplicative
    (QuotientAddGroup.quotientKerEquivOfSurjective χ' (surjective_of_isSelected hχ' hsel)))
  have hdeg : Module.finrank FX FDχ = p ^ b := by
    rw [← IsGalois.card_aut_eq_finrank, Nat.card_congr e'.toEquiv]
    exact (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod _)
  obtain ⟨n, hbn, χ, hχ, hs⟩ := hsel
  obtain ⟨hb, hunit⟩ := exists_isUnit_of_isSelected (χ'.comp (torsionPoint 𝒥 p b))
    hbn (fun x ↦ (hχ x).trans (hχ' x).symm) hs
  obtain ⟨η₀, hη₀⟩ := hOX.exists_generic
  have hF₀ : TauCeti.IsFunctionField (κ p) (ResidueField OX.1) :=
    SmoothProjCurve.isFunctionField_of_flat_mono _ η₀ hη₀
  obtain ⟨a, ha, y, a₀, D, hy, ha₀, hD, hnp⟩ :=
    exists_specialKummerDivisor_of_isUnit p K 𝒢 hb χ' qχ hunit ηX hηX OX hOX hF₀ ηχ hηχ hχX
  have hbar : ∀ z : ResidueField OX.1,
      z ^ p ≠ residue OX.1 ⟨a, (OX.1.valuation_le_one_iff _).mp ha.le⟩ := by
    intro z hz
    exact hnp (WeilPairing.Cover.principal_of_pow hF₀ hp.pos D a₀ hD z (hz.trans ha₀))
  -- Only the degree-p layer is needed, even when the chosen root generates a larger cover.
  have : NeZero ((p ^ b : ℕ) : ℂ_[p]) := ⟨by exact_mod_cast hpbpos.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[p] (p ^ b)
  have hζ' := hζ.map_of_injective (algebraMap ℂ_[p] FX).injective
  have he : p ^ b = p ^ (b - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel hb]
  rw [he] at hdeg hζ' hpb
  exact pow_ne_residue_of_root (pow_pos hp.pos _) hdeg hζ' OX.1 ha hfX pb hpb hy hbar c

end SplitPieces

end SectionConjecture
