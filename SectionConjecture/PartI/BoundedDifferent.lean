import SectionConjecture.Curves.FunctionField
import SectionConjecture.PartI.GoodModelClosed
import SectionConjecture.PartI.LocalCoverClosed
import SectionConjecture.Standard.JacobianGenus
import SectionConjecture.PartI.LocalGoodModels
import SectionConjecture.PartI.LocalTorsionPoints
import SectionConjecture.AbelianVarieties.ReductionMod
import SectionConjecture.Foundations.CpExtensions
import SectionConjecture.PartI.UnramifiedReduction
import SectionConjecture.PartI.LocalCovers
import SectionConjecture.AbelianVarieties.GoodReduction
import TauCeti.AlgebraicGeometry.AbelianVariety.MorphismGroup
import TauCeti.AlgebraicGeometry.AbelianVariety.End.Basic
import SectionConjecture.AbelianVarieties.GoodReductionGalois
import SectionConjecture.AbelianVarieties.ReductionKernel
import SectionConjecture.Foundations.PointsSeparated
import SectionConjecture.AbelianVarieties.PrimeToPReduction
import SectionConjecture.Foundations.PointsComplete
import SectionConjecture.PartI.IntegralLimits
import SectionConjecture.AbelianVarieties.TorsionLift
import SectionConjecture.Standard.AxSenTate
import SectionConjecture.LogBound.Equations.Chart
import SectionConjecture.AbelianVarieties.ResidueFrobenius
import SectionConjecture.Standard.FrobeniusLift
import SectionConjecture.PartI.UnramifiedArc.Lifting
import SectionConjecture.PartI.UnramifiedArc.FirstJet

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
  two assertions of Lemma 2.5. Both are proved here from (eq:unrclose) as in the draft
  (l.417–450), through properties of the good model `𝒜` over `O_{ℂ_p}` and `\widehat{k^{ur}}`
  stated separately: multiplication by `p` on the formal group, congruence of unramified points
  with the same reduction, the bounded exponent of the `p`-part of `𝒜₀(F_q)`, prime-to-`p`
  torsion (lifting and injectivity of reduction), separation and completeness for the `p`-adic
  topology, and closedness of `C_b` in `A`.
-/

noncomputable section

-- Keep the original completion instance for ℂ_p when importing the Jacobian dimension formula.
attribute [local instance 2000] Valued.completable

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

/-! ### Reduction modulo ideals -/

section ReductionMod

variable {K : Type} [Field K] {A : SAV.AbVar K} {O : ValuationSubring K} (𝒜 : A.GoodModel O)
  {Ω : Type} [Field Ω] [Algebra K Ω] {W : ValuationSubring Ω} (hW : W.comap (algebraMap K Ω) = O)

/-- Reduction modulo `J ⊇ I` factors through reduction modulo `I`. -/
theorem reductionMod_factor {I J : Ideal W} (hIJ : I ≤ J) (x : A.Point Ω) :
    𝒜.pointMap (Ideal.Quotient.factor hIJ)
        (by rw [← RingHom.comp_assoc, Ideal.Quotient.factor_comp_mk])
        (𝒜.reductionMod hW I x) = 𝒜.reductionMod hW J x := by
  simp only [SAV.AbVar.GoodModel.reductionMod, AddMonoidHom.comp_apply, pointMap_pointMap]
  congr 1

theorem reductionMod_eq_of_le {I J : Ideal W} (hIJ : I ≤ J) {x y : A.Point Ω}
    (h : 𝒜.reductionMod hW I x = 𝒜.reductionMod hW I y) :
    𝒜.reductionMod hW J x = 𝒜.reductionMod hW J y := by
  rw [← reductionMod_factor 𝒜 hW hIJ x, ← reductionMod_factor 𝒜 hW hIJ y, h]

theorem reduction_eq_of_reductionMod_eq {I : Ideal W} (hI : I ≤ IsLocalRing.maximalIdeal W)
    {x y : A.Point Ω} (h : 𝒜.reductionMod hW I x = 𝒜.reductionMod hW I y) :
    𝒜.reduction hW x = 𝒜.reduction hW y :=
  reductionMod_eq_of_le 𝒜 hW hI h

end ReductionMod

omit [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] [IsScalarTower ℚ_[p] k ℂ_[p]] in
theorem reductionMod_pow_eq_of_le {A : SAV.AbVar k}
    (𝒜 : A.GoodModel (placeSubring p (algebraMap k ℂ_[p]))) {m m' : ℕ} (h : m ≤ m')
    {x y : A.Point ℂ_[p]}
    (hxy : 𝒜.reductionMod (comap_padicComplexInt p) (Ideal.span {(p : PadicComplexInt p) ^ m'}) x =
      𝒜.reductionMod (comap_padicComplexInt p) (Ideal.span {(p : PadicComplexInt p) ^ m'}) y) :
    𝒜.reductionMod (comap_padicComplexInt p) (Ideal.span {(p : PadicComplexInt p) ^ m}) x =
      𝒜.reductionMod (comap_padicComplexInt p) (Ideal.span {(p : PadicComplexInt p) ^ m}) y :=
  reductionMod_eq_of_le 𝒜 _
    (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow _ h)) hxy

omit [Algebra k ℂ_[p]] in
/-- `p` lies in the maximal ideal of `O_{ℂ_p}`. -/
theorem natCast_mem_maximalIdeal :
    (p : PadicComplexInt p) ∈ IsLocalRing.maximalIdeal (PadicComplexInt p) := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  rintro ⟨u, hu⟩
  have h1 : ((u.val : PadicComplexInt p) : ℂ_[p]) * ((u.inv : PadicComplexInt p) : ℂ_[p]) = 1 :=
    congrArg Subtype.val u.val_inv
  have hv : Valued.v ((u.val : PadicComplexInt p) : ℂ_[p]) = 1 / (p : NNReal) := by
    rw [hu]
    simpa using PadicComplex.valuation_p p
  have hinv : Valued.v ((u.inv : PadicComplexInt p) : ℂ_[p]) ≤ 1 := (u.inv).2
  have h2 := congrArg Valued.v h1
  rw [_root_.map_mul, _root_.map_one, hv] at h2
  have hp1 : (1 : NNReal) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have : (1 : NNReal) ≤ 1 / p := by
    calc (1 : NNReal) = 1 / p * Valued.v ((u.inv : PadicComplexInt p) : ℂ_[p]) := h2.symm
      _ ≤ 1 / p * 1 := by gcongr
      _ = 1 / p := mul_one _
  rw [le_div_iff₀ (by positivity), one_mul] at this
  exact absurd this (not_le.mpr hp1)

/-! ### `L₀ ⊆ \widehat{k^{ur}}` -/

/-- The inclusion `L₀ ⊆ \widehat{k^{ur}}`. -/
def toUnramifiedCompletion (L : IntermediateField k ℂ_[p]) :
    maxUnramified p k L →ₐ[k] unramifiedCompletion p k :=
  Subalgebra.inclusion (maxUnramified_le_unramifiedCompletion p L)

omit [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] [IsScalarTower ℚ_[p] k ℂ_[p]] in
theorem map_maxUnramified_val {A : SAV.AbVar k} (L : IntermediateField k ℂ_[p])
    (u : A.Point (maxUnramified p k L)) :
    A.map (maxUnramified p k L).val u =
      A.map (unramifiedCompletion p k).val (A.map (toUnramifiedCompletion p L) u) := by
  rw [← SAV.AbVar.map_comp]
  rfl

/-! ### The second coordinate -/

section JacCoord

open CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj TauCeti.AlgebraicGeometry.AbelianVariety.Hom

omit [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] [IsScalarTower ℚ_[p] k ℂ_[p]] in
/-- `Y → Y` over `Spec k`, viewed over `Spec k → Spec k`. -/
def overMapSelf (Y : Over (Spec (.of k))) :
    Y ⟶ (Over.map (Spec.map (CommRingCat.ofHom (algebraMap k k)))).obj Y :=
  Over.homMk (𝟙 _) (by
    have h := spec_algebraMap_self (k := k)
    simp only [Over.map_obj_hom, Category.id_comp]
    rw [h, Category.comp_id])

omit [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] [IsScalarTower ℚ_[p] k ℂ_[p]] in
theorem comp_jacSelfIso {Y : Over (Spec (.of k))} (a : Y ⟶ (jac 𝒥 k).toOver) :
    a ≫ (jacSelfIso 𝒥).hom = overMapSelf Y ≫
      ((Over.mapPullbackAdj (Spec.map (CommRingCat.ofHom (algebraMap k k)))).homEquiv _ _).symm
        a := by
  ext
  change a.left ≫ _ = 𝟙 _ ≫ a.left ≫ _
  rw [Category.id_comp]
  rfl

omit [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] [IsScalarTower ℚ_[p] k ℂ_[p]] in
theorem pow_comp_jacSelfIso {Y : Over (Spec (.of k))} (a : Y ⟶ (jac 𝒥 k).toOver) (N : ℕ) :
    (a ^ N) ≫ (jacSelfIso 𝒥).hom = (a ≫ (jacSelfIso 𝒥).hom) ^ N := by
  let adj := Over.mapPullbackAdj (Spec.map (CommRingCat.ofHom (algebraMap k k)))
  let e : (Y ⟶ (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap k k)))).obj
      𝒥.J.toOver) ≃* ((Over.map (Spec.map (CommRingCat.ofHom (algebraMap k k)))).obj Y ⟶
        𝒥.J.toOver) :=
    { (adj.homEquiv Y 𝒥.J.toOver).symm with
      map_mul' := adjunction_homEquiv_symm_mul adj Y 𝒥.J.toOver }
  have h : e (a ^ N) = e a ^ N := _root_.map_pow e a N
  rw [comp_jacSelfIso, comp_jacSelfIso]
  change _ ≫ e (a ^ N) = (_ ≫ e a) ^ N
  rw [h, MonObj.comp_pow]

omit [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] [IsScalarTower ℚ_[p] k ℂ_[p]] in
theorem pow_eq_one_of_comp_jacSelfIso {Y : Over (Spec (.of k))} {a : Y ⟶ (jac 𝒥 k).toOver}
    {N : ℕ} (h : (a ≫ (jacSelfIso 𝒥).hom) ^ N = 1) : a ^ N = 1 := by
  rw [← pow_comp_jacSelfIso] at h
  have h1 : (1 : Y ⟶ (jac 𝒥 k).toOver) ≫ (jacSelfIso 𝒥).hom = 1 := by
    simpa using pow_comp_jacSelfIso 𝒥 a 0
  rw [← h1] at h
  exact (cancel_mono _).mp h

omit [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] [IsScalarTower ℚ_[p] k ℂ_[p]] in
/-- Composing with `[N]` is the `N`-th power. -/
theorem comp_mulMap' {Y : Over (Spec (.of k))} (a : Y ⟶ (jac 𝒥 k).toOver) (N : ℕ) :
    a ≫ mulMap 𝒥 k N = a ^ N := by
  have h : ∀ n : ℕ, TauCeti.AlgebraicGeometry.AbelianVariety.Hom.toOverHom
      (𝟙 (jac 𝒥 k) ^ n) = 𝟙 _ ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, TauCeti.AlgebraicGeometry.AbelianVariety.Hom.toOverHom_mul, ih,
        TauCeti.AlgebraicGeometry.AbelianVariety.Hom.toOverHom_id, pow_succ]
  rw [mulMap, TauCeti.AlgebraicGeometry.AbelianVariety.mulBy_eq_zpow, zpow_natCast, h,
    MonObj.comp_pow, Category.comp_id]

omit [Fact p.Prime] [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] [IsScalarTower ℚ_[p] k ℂ_[p]] in
/-- `π_{nb}` multiplies the second coordinate by `p^{n-b}`. -/
theorem jacCoord_levelMap {M b n : ℕ} {R : Type} [CommRing R] [Algebra k R] (h : b ≤ n)
    (P : SAV.spec k R ⟶ level 𝒥 z M p n) :
    jacCoord 𝒥 z (P ≫ levelMap 𝒥 z M p h) = (p ^ (n - b)) • jacCoord 𝒥 z P := by
  change Additive.ofMul ((P ≫ levelMap 𝒥 z M p h) ≫ toJac 𝒥 z _ ≫ (jacSelfIso 𝒥).hom) =
    Additive.ofMul ((P ≫ toJac 𝒥 z _ ≫ (jacSelfIso 𝒥).hom) ^ (p ^ (n - b)))
  congr 1
  rw [Category.assoc, levelMap, map_toJac_assoc, ← Category.assoc, ← Category.assoc,
    comp_mulMap', pow_comp_jacSelfIso, Category.assoc]

omit [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] [IsScalarTower ℚ_[p] k ℂ_[p]] in
theorem map_jacCoord {N : ℕ} {R S : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    (f : R →ₐ[k] S) (P : SAV.spec k R ⟶ cover 𝒥 z N) :
    (ofTC 𝒥.J).map f (jacCoord 𝒥 z P) = jacCoord 𝒥 z (SAV.specMap f ≫ P) := by
  change Additive.ofMul (SAV.specMap f ≫ P ≫ toJac 𝒥 z N ≫ _) =
    Additive.ofMul ((SAV.specMap f ≫ P) ≫ toJac 𝒥 z N ≫ _)
  rw [Category.assoc]

end JacCoord

end SectionConjecture.LocalCover

namespace SectionConjecture.SplitLocal

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry LocalCover CpExt
open scoped CategoryTheory.MonObj

section Cover

variable {k : Type} [Field k] {X : SmoothProjCurve k} (𝒥 : X.AbelJacobiSystem) (z : X.Point k)
  {R : Type} [CommRing R] [Algebra k R] (N : ℕ)

/-- The value `ι(x) ∈ J(R)` of the Abel embedding based at `z` at a point `x ∈ X(R)`, as a point
of the Jacobian `J` (through `J_k ≅ J`). -/
abbrev abelValue (x : SAV.spec k R ⟶ X.baseChange k) : (ofTC 𝒥.J).Point R :=
  Additive.ofMul (x ≫ abelEmbedding 𝒥 z ≫ (jacSelfIso 𝒥).hom)

/-- On `C_N` the Abel value of the first coordinate satisfies
`ι(x) = [N] u` for `(x, u) ∈ C_N(R)`. -/
theorem abelValue_toCurve (P : SAV.spec k R ⟶ cover 𝒥 z N) :
    abelValue 𝒥 z (P ≫ toCurve 𝒥 z N) = N • jacCoord 𝒥 z P := by
  have h : (P ≫ toCurve 𝒥 z N) ≫ abelEmbedding 𝒥 z = (P ≫ toJac 𝒥 z N) ≫ mulMap 𝒥 k N := by
    rw [Category.assoc, toCurve_abelEmbedding, ← Category.assoc]
  change Additive.ofMul ((P ≫ toCurve 𝒥 z N) ≫ abelEmbedding 𝒥 z ≫ (jacSelfIso 𝒥).hom) =
    Additive.ofMul ((P ≫ toJac 𝒥 z N ≫ (jacSelfIso 𝒥).hom) ^ N)
  congr 1
  rw [← Category.assoc, h, comp_mulMap', pow_comp_jacSelfIso, Category.assoc]

end Cover

section Integral

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
  {X : SmoothProjCurve k} {𝒥 : X.AbelJacobiSystem} {z : X.Point k}
  {O : ValuationSubring k} {W : ValuationSubring Ω}

/-- The Abel image on the generic fibre corresponds to the Abel image of integral points
by properness of the curve model (draft §4, the proof of (eq:splitnear)). -/
theorem exists_abelEmbedding_eq_iff_exists_integral_abel
    (𝒢 : GoodModels 𝒥 z O) (hW : W.comap (algebraMap k Ω) = O)
    (u : (ofTC 𝒥.J).Point Ω) :
    (∃ x : SAV.spec k Ω ⟶ X.baseChange k,
      Additive.ofMul (x ≫ abelEmbedding 𝒥 z ≫ (jacSelfIso 𝒥).hom) = u) ↔
    ∃ t : specOver (integralMap hW) ⟶ 𝒢.curve.sch,
      t ≫ 𝒢.abel = Additive.toMul ((𝒢.jac.integralPointEquiv hW).symm (𝒢.jac.genericPoint u)) := by
  let a := Spec.map (CommRingCat.ofHom (algebraMap O k))
  let f := (algebraMap k Ω).comp (algebraMap O k)
  let i : specOver f ≅ (Over.map a).obj (SAV.spec k Ω) :=
    Over.isoMk (Iso.refl _) (Over.w (SAV.AbVar.GoodModel.specGeneric O Ω))
  let adj := Over.mapPullbackAdj a
  let e : (SAV.spec k Ω ⟶ X.baseChange k) ≃ (specOver f ⟶ 𝒢.curve.sch) :=
    ((curveSelfIso (X := X) ≪≫ 𝒢.curve.generic.symm).homToEquiv).trans
      ((adj.homEquiv _ _).symm.trans i.homFromEquiv.symm)
  have he (x : SAV.spec k Ω ⟶ X.baseChange k) :
      Additive.ofMul (e x ≫ 𝒢.abel) =
        𝒢.jac.genericPoint (Additive.ofMul (x ≫ abelEmbedding 𝒥 z ≫ (jacSelfIso 𝒥).hom)) := by
    have habel :
        ((curveSelfIso (X := X)).hom ≫ 𝒢.curve.generic.inv) ≫ (genericFibre O).map 𝒢.abel =
          (abelEmbedding 𝒥 z ≫ (jacSelfIso 𝒥).hom) ≫ 𝒢.jac.generic.inv := by
      rw [← cancel_mono 𝒢.jac.generic.hom]
      simp [Category.assoc, 𝒢.abel_generic]
    apply Additive.toMul.injective
    change (i.hom ≫ (adj.homEquiv _ 𝒢.curve.sch).symm
      (x ≫ (curveSelfIso (X := X)).hom ≫ 𝒢.curve.generic.inv)) ≫ 𝒢.abel =
      i.hom ≫ (adj.homEquiv _ 𝒢.jac.sch).symm
        ((x ≫ abelEmbedding 𝒥 z ≫ (jacSelfIso 𝒥).hom) ≫ 𝒢.jac.generic.inv)
    rw [Category.assoc, ← adj.homEquiv_naturality_right_symm, Category.assoc, habel]
    simp only [Category.assoc]
  let j : specOver f ⟶ specOver (integralMap hW) :=
    specOverMap (algebraMap W Ω) (algebraMap_comp_integralMap hW)
  let v := (𝒢.jac.integralPointEquiv hW).symm (𝒢.jac.genericPoint u)
  have hv : j ≫ Additive.toMul v = Additive.toMul (𝒢.jac.genericPoint u) :=
    congrArg Additive.toMul ((𝒢.jac.integralPointEquiv hW).apply_symm_apply _)
  constructor
  · rintro ⟨x, hx⟩
    have hp : ValuativeCriterion 𝒢.curve.sch.hom := by
      have h : IsProper 𝒢.curve.sch.hom := inferInstance
      rw [IsProper.eq_valuativeCriterion] at h
      exact h.1.1.1
    let sq : ValuativeCommSq 𝒢.curve.sch.hom :=
      { R := W
        K := Ω
        i₁ := (e x).left
        i₂ := (specOver (integralMap hW)).hom
        commSq := ⟨(Over.w (e x)).trans (Over.w j).symm⟩ }
    obtain ⟨t', hgeneric, hbase⟩ := (hp.existence sq).exists_lift
    let t : specOver (integralMap hW) ⟶ 𝒢.curve.sch := Over.homMk t' hbase
    have ht : j ≫ t = e x := Over.OverMorphism.ext hgeneric
    refine ⟨t, ?_⟩
    apply Additive.ofMul.injective
    apply (𝒢.jac.bijective_restrictGeneric hW).injective
    change Additive.ofMul (j ≫ t ≫ 𝒢.abel) = Additive.ofMul (j ≫ Additive.toMul v)
    rw [← Category.assoc, ht, hv, he, hx]
    rfl
  · rintro ⟨t, ht⟩
    obtain ⟨x, hx⟩ := e.surjective (j ≫ t)
    refine ⟨x, 𝒢.jac.bijective_genericPoint.injective ?_⟩
    rw [← he, hx, Category.assoc, ht, hv]
    rfl

end Integral

end SectionConjecture.SplitLocal

namespace SectionConjecture.LocalCover

open AlgebraicGeometry CategoryTheory Filter CpExt

variable (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
  [Algebra k ℂ_[p]] [IsScalarTower ℚ_[p] k ℂ_[p]]
  {X : SmoothProjCurve k} (𝒥 : X.AbelJacobiSystem) (z : X.Point k)

/-! ### A diagonal subsequence -/

/-- If each of countably many sequences eventually takes values in a finite set, some
subsequence makes all of them eventually constant. -/
theorem exists_subseq_eventually_eq {β : ℕ → Type*} (f : ∀ l, ℕ → β l)
    (h : ∀ l, ∃ F : Finset (β l), ∀ᶠ n in atTop, f l n ∈ F) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : ∀ l, β l, ∀ l, ∀ᶠ i in atTop, f l (φ i) = v l := by
  classical
  choose F hF using h
  let _ : ∀ l, TopologicalSpace (Option (F l)) := fun _ => ⊥
  have _ : ∀ l, DiscreteTopology (Option (F l)) := fun _ => ⟨rfl⟩
  let g : ℕ → ∀ l, Option (F l) := fun n l => if hn : f l n ∈ F l then some ⟨f l n, hn⟩ else none
  obtain ⟨a, -, φ, hφ, hlim⟩ :=
    (isCompact_univ (X := ∀ l, Option (F l))).tendsto_subseq (x := g) (fun _ => trivial)
  refine ⟨φ, hφ, fun l => (a l).elim (f l 0) Subtype.val, fun l => ?_⟩
  have h1 : ∀ᶠ i in atTop, g (φ i) l = a l := by
    have := (continuous_apply l).continuousAt.tendsto.comp hlim
    rw [nhds_discrete, tendsto_pure] at this
    exact this
  filter_upwards [h1, hφ.tendsto_atTop.eventually (hF l)] with i hi hi'
  rw [← hi]
  simp [g, hi']

/-! ### Properties of the good model used in the proof of Lemma 2.5 -/

section Model

variable {A : SAV.AbVar k} (𝒜 : A.GoodModel (placeSubring p (algebraMap k ℂ_[p])))

omit [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] [IsScalarTower ℚ_[p] k ℂ_[p]] in
/-- **Multiplication by `p` on the formal group** (draft §2 l.418–420). For `a ≥ 1`, a point of
`A(ℂ_p)` that is `0` modulo `p^a` becomes `0` modulo `p^{a+1}` after multiplication by `p`.

Such a point of `𝒜(O_{ℂ_p})` lies in the formal group of `𝒜` at the origin, with coordinates in
`p^a O_{ℂ_p}`. The series `[p]` has linear term `p X`, and modulo `p` it is a series in the
`X_i^p`, because `[p]` kills the invariant differentials of the special fibre; hence it maps the
`p^a`-ball into the `p^{a+1}`-ball. -/
theorem reductionMod_nsmul_p_eq_zero {a : ℕ} (ha : 1 ≤ a) {x : A.Point ℂ_[p]}
    (hx : 𝒜.reductionMod (comap_padicComplexInt p)
      (Ideal.span {(p : PadicComplexInt p) ^ a}) x = 0) :
    𝒜.reductionMod (comap_padicComplexInt p)
      (Ideal.span {(p : PadicComplexInt p) ^ (a + 1)}) (p • x) = 0 := by
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  rw [map_nsmul]
  have hle : Ideal.span {(p : PadicComplexInt p) ^ (b + 1 + 1)} ≤
      Ideal.span {(p : PadicComplexInt p) ^ (b + 1)} :=
    Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow _ (Nat.le_succ _))
  -- the kernel of `O/p^{a+1} → O/p^a` is `p^a O/p^{a+1}`
  have hker (s) (hs : Ideal.Quotient.factor hle s = 0) :
      ∃ w, s = Ideal.Quotient.mk _ ((p : PadicComplexInt p) ^ (b + 1) * w) := by
    obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective s
    rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_span_singleton] at hs
    obtain ⟨w, rfl⟩ := hs
    exact ⟨w, rfl⟩
  refine 𝒜.nsmul_eq_zero_of_pointMap_eq_zero (Ideal.Quotient.factor hle) _
    (Ideal.Quotient.factor_surjective hle) (fun s t hs ht => ?_) (fun s hs => ?_)
    ((reductionMod_factor 𝒜 _ hle x).trans hx)
  · obtain ⟨w, rfl⟩ := hker s hs
    obtain ⟨w', rfl⟩ := hker t ht
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact ⟨(p : PadicComplexInt p) ^ b * w * w', by ring⟩
  · obtain ⟨w, rfl⟩ := hker s hs
    rw [← map_natCast (Ideal.Quotient.mk _), ← map_mul, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_span_singleton]
    exact ⟨w, by ring⟩

/-- **Two unramified points with the same reduction agree modulo `p`** (draft §2 l.426–427). Let
`k/ℚ_p` be unramified. The ring of integers of `\widehat{k^{ur}}` has maximal ideal `p O`, so a
point of `A(\widehat{k^{ur}})` whose reduction is `0` is `0` modulo `p`: its extension to `𝒜(O)`
has formal coordinates in `p O`. -/
theorem reductionMod_p_eq_zero_of_reduction_eq_zero
    (hk : ∀ x : k, x ≠ 0 → ∃ m : ℤ, ‖algebraMap k ℂ_[p] x‖ = (p : ℝ) ^ m)
    {y : A.Point (unramifiedCompletion p k)}
    (hy : 𝒜.reduction (comap_padicComplexInt p) (A.map (unramifiedCompletion p k).val y) = 0) :
    𝒜.reductionMod (comap_padicComplexInt p) (Ideal.span {(p : PadicComplexInt p)})
      (A.map (unramifiedCompletion p k).val y) = 0 :=
  reductionMod_natCast_eq_zero_of_reduction_eq_zero p 𝒜 hk hy

/-- **The `p`-parts of `𝒜₀(F_q)` have bounded exponent when `v_p([L₀ : k])` is bounded** (draft
§2 l.433–441). There is `E` such that for every finite `L/k` with `v_p([L₀ : k]) ≤ H'` and every
`u ∈ A(L₀)`, the reduction of `u` is killed by `p^E m` for some `m` prime to `p`.

The reduction lies in `𝒜₀(F_q)` with `[F_q : F_k] = [L₀ : k]`. If `φ` is the Frobenius of `F_k`,
its action on `𝒜₀[p^j]` has order `d p^{h_j}` with `d` prime to `p` independent of `j`, so a
`p`-power torsion point fixed by `φ^f` with `v_p(f) ≤ H'` is fixed by `φ^{d p^{H'}}`. These points
form the finite group `𝒜₀(F_{q'})[p^∞]`, `q' = #F_k^{d p^{H'}}`. -/
theorem exists_pow_mul_nsmul_reduction_eq_zero (H' : ℕ) :
    ∃ E : ℕ, ∀ L : IntermediateField k ℂ_[p], FiniteDimensional k L →
      padicValNat p (Module.finrank k (maxUnramified p k L)) ≤ H' →
        ∀ u : A.Point (maxUnramified p k L), ∃ m : ℕ, 0 < m ∧ m.Coprime p ∧
          (p ^ E * m) • 𝒜.reduction (comap_padicComplexInt p)
            (A.map (maxUnramified p k L).val u) = 0 := by
  obtain ⟨τ, hτ, ⟨q, hq, hfrob⟩, hfix⟩ := Standard.exists_frobeniusLift p k
  have hres : ∀ y, residueAut τ hτ y = y ^ q := by
    intro y
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
    rw [IsLocalRing.ResidueField.map_residue]
    exact hfrob x _ rfl
  obtain ⟨E, hE⟩ := 𝒜.exists_pow_mul_nsmul_reduction_eq_zero_of_frobenius
    (comap_padicComplexInt p) p τ hτ hq hres H'
  refine ⟨E, fun L hL hv u => hE _ ?_ hv _ ?_⟩
  · have hle : maxUnramified p k L ≤ L :=
      IntermediateField.adjoin_le_iff.mpr Set.inter_subset_left
    have : FiniteDimensional k (maxUnramified p k L) :=
      FiniteDimensional.of_injective (IntermediateField.inclusion hle).toLinearMap
        (IntermediateField.inclusion hle).toRingHom.injective
    exact Module.finrank_pos
  · rw [← SAV.AbVar.map_comp]
    exact congrArg (fun g => A.map g u)
      (AlgHom.ext fun x : maxUnramified p k L => hfix L hL x x.2)

/-- **Prime-to-`p` torsion of the reduction lifts to `L₀`** (draft §2 l.26–27 and l.443–444). For
`m` prime to `p`, `𝒜[m]` is finite étale over `O_k`, and `O_{L₀}` is henselian, so every point of
`𝒜[m]` over the residue field of `L₀` lifts to `A(L₀)[m]`. In particular, if the reduction of
`u ∈ A(L₀)` is killed by `m`, it is the reduction of some `t ∈ A(L₀)` with `m t = 0`. -/
theorem exists_nsmul_eq_zero_reduction_eq (L : IntermediateField k ℂ_[p])
    (hL : FiniteDimensional k L) (u : A.Point (maxUnramified p k L)) {m : ℕ} (hm : 0 < m)
    (hmp : m.Coprime p)
    (hu : m • 𝒜.reduction (comap_padicComplexInt p) (A.map (maxUnramified p k L).val u) = 0) :
    ∃ t : A.Point (maxUnramified p k L), m • t = 0 ∧
      𝒜.reduction (comap_padicComplexInt p) (A.map (maxUnramified p k L).val t) =
        𝒜.reduction (comap_padicComplexInt p) (A.map (maxUnramified p k L).val u) := by
  have hW := comap_padicComplexInt (k := k) p
  have hunit : IsUnit (m : placeSubring p (algebraMap k ℂ_[p])) := by
    have hm0 : (m : k) ≠ 0 := fun h => by
      have h' := congrArg (algebraMap k ℂ_[p]) h
      rw [map_natCast, map_zero, Nat.cast_eq_zero] at h'
      omega
    have hv : Valued.v (m : ℂ_[p]) = 1 := by
      rw [← PadicComplex.coe_natCast, PadicComplex.valuation_extends, PadicAlgCl.valuation_def,
        ← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), ← NNReal.coe_eq_one, coe_nnnorm]
      exact (PadicAlgCl.norm_extends p _).trans
        (Padic.norm_natCast_eq_one_iff.mpr ((Nat.coprime_comm).mp hmp))
    have hinv : algebraMap k ℂ_[p] (m : k)⁻¹ ∈ PadicComplexInt p := by
      rw [map_inv₀, map_natCast]
      exact (Valuation.mem_valuationSubring_iff _ _).mpr (by rw [map_inv₀, hv, inv_one])
    exact IsUnit.of_mul_eq_one ⟨(m : k)⁻¹, hinv⟩ (Subtype.ext (by simp [hm0]))
  -- lift the reduction to a point of `A(ℂ_p)[m]`
  obtain ⟨t', ht'm, ht'r⟩ := 𝒜.exists_nsmul_eq_zero_reduction_eq hW hm _ hu
  -- the lift is fixed by every automorphism of `ℂ_p` over `L₀`, since reduction is injective
  -- on `A(ℂ_p)[m]`
  have hfix : ∀ σ : ℂ_[p] ≃ₐ[k] ℂ_[p], (∀ y, σ y ∈ PadicComplexInt p ↔ y ∈ PadicComplexInt p) →
      (∀ y ∈ maxUnramified p k L, σ y = y) → A.map (σ : ℂ_[p] →ₐ[k] ℂ_[p]) t' = t' := by
    intro σ hσ hσE
    have hu' : A.map (σ : ℂ_[p] →ₐ[k] ℂ_[p]) (A.map (maxUnramified p k L).val u) =
        A.map (maxUnramified p k L).val u := by
      rw [← SAV.AbVar.map_comp]
      exact congrArg (fun g => A.map g u)
        (AlgHom.ext fun x : maxUnramified p k L => hσE x x.2)
    rw [← sub_eq_zero]
    apply 𝒜.eq_zero_of_nsmul_eq_zero_of_reduction_eq_zero hW hunit
    · rw [smul_sub, ← map_nsmul, ht'm, map_zero, sub_zero]
    · rw [map_sub, 𝒜.reduction_map hW σ hσ, ht'r, ← 𝒜.reduction_map hW σ hσ, hu', sub_self]
  have hle : maxUnramified p k L ≤ L :=
    IntermediateField.adjoin_le_iff.mpr Set.inter_subset_left
  have : FiniteDimensional k (maxUnramified p k L) :=
    FiniteDimensional.of_injective (IntermediateField.inclusion hle).toLinearMap
      (IntermediateField.inclusion hle).toRingHom.injective
  obtain ⟨t, ht⟩ := Standard.exists_map_val_eq_of_forall_map_eq p k _ A t' hfix
  refine ⟨t, ?_, by rw [ht, ht'r]⟩
  apply LogBound.Equations.injective A (maxUnramified p k L).toSubalgebra
  change A.map (maxUnramified p k L).val (m • t) = A.map (maxUnramified p k L).val 0
  rw [map_nsmul, ht, ht'm, map_zero]

omit [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] [IsScalarTower ℚ_[p] k ℂ_[p]] in
/-- **Reduction is injective on prime-to-`p` torsion** (draft §2 l.24–26, "injectivity of
specialization on prime-to-`p` torsion"). For `m` prime to `p`, `𝒜[m]` is finite étale over
`O_k`, and `O_{ℂ_p}` is henselian, so `A(ℂ_p)[m] → 𝒜(F̄_p)[m]` is bijective (J.-P. Serre,
J. Tate, *Good reduction of abelian varieties*, Ann. of Math. 88 (1968), 492–517, §1). -/
theorem eq_zero_of_nsmul_eq_zero_of_reduction_eq_zero {x : A.Point ℂ_[p]} {m : ℕ} (hm : 0 < m)
    (hmp : m.Coprime p) (hx : m • x = 0)
    (hred : 𝒜.reduction (comap_padicComplexInt p) x = 0) : x = 0 := by
  refine 𝒜.eq_zero_of_nsmul_eq_zero_of_reduction_eq_zero (comap_padicComplexInt p) ?_ hx hred
  have hm0 : (m : k) ≠ 0 := fun h => by
    have h' := congrArg (algebraMap k ℂ_[p]) h
    rw [map_natCast, map_zero, Nat.cast_eq_zero] at h'
    omega
  have hv : Valued.v (m : ℂ_[p]) = 1 := by
    rw [← PadicComplex.coe_natCast, PadicComplex.valuation_extends, PadicAlgCl.valuation_def,
      ← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), ← NNReal.coe_eq_one, coe_nnnorm]
    exact (PadicAlgCl.norm_extends p _).trans
      (Padic.norm_natCast_eq_one_iff.mpr ((Nat.coprime_comm).mp hmp))
  have hinv : algebraMap k ℂ_[p] (m : k)⁻¹ ∈ PadicComplexInt p := by
    rw [map_inv₀, map_natCast]
    exact (Valuation.mem_valuationSubring_iff _ _).mpr (by rw [map_inv₀, hv, inv_one])
  exact IsUnit.of_mul_eq_one ⟨(m : k)⁻¹, hinv⟩ (Subtype.ext (by simp [hm0]))

omit [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] [IsScalarTower ℚ_[p] k ℂ_[p]] in
/-- **The `p`-adic topology on `A(ℂ_p)` is separated** (used in draft §2 l.427–450, where limits
are unique). A point of `𝒜(O_{ℂ_p})` that is `0` modulo every `p^m` is `0`: its values on an affine
neighbourhood of the origin of the special fibre agree with those of `0` modulo every `p^m`, and
`⋂ p^m O_{ℂ_p} = 0`. -/
theorem eq_zero_of_forall_reductionMod_eq_zero {x : A.Point ℂ_[p]}
    (hx : ∀ m : ℕ, 𝒜.reductionMod (comap_padicComplexInt p)
      (Ideal.span {(p : PadicComplexInt p) ^ m}) x = 0) : x = 0 := by
  refine 𝒜.eq_of_forall_reductionMod_eq (comap_padicComplexInt p) _
    (PadicComplexInt.iInf_span_natCast_pow_eq_bot p) fun m => ?_
  rw [hx m, map_zero]

omit [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] [IsScalarTower ℚ_[p] k ℂ_[p]] in
/-- **`A(\widehat{k^{ur}})` is `p`-adically complete** (draft §2 l.427–429, "convergence of
`U_b(ϖ)` to an unramified limit in the completion"). A sequence `y_l` of points of
`A(\widehat{k^{ur}})` with `y_{l+1} ≡ y_l (mod p^{l+1})` has a limit `y` with
`y ≡ y_l (mod p^{l+1})` for all `l`.

The congruences hold over `O = O_{\widehat{k^{ur}}}`, because `O/p^m → O_{ℂ_p}/p^m` is injective.
All `y_l` reduce to the same point of the special fibre, so they lie in one affine open of `𝒜`,
and `O` is `p`-adically complete. -/
theorem exists_limit_unramifiedCompletion (y : ℕ → A.Point (unramifiedCompletion p k))
    (hy : ∀ l, 𝒜.reductionMod (comap_padicComplexInt p)
        (Ideal.span {(p : PadicComplexInt p) ^ (l + 1)})
        (A.map (unramifiedCompletion p k).val (y (l + 1))) =
      𝒜.reductionMod (comap_padicComplexInt p) (Ideal.span {(p : PadicComplexInt p) ^ (l + 1)})
        (A.map (unramifiedCompletion p k).val (y l))) :
    ∃ y' : A.Point (unramifiedCompletion p k), ∀ l,
      𝒜.reductionMod (comap_padicComplexInt p) (Ideal.span {(p : PadicComplexInt p) ^ (l + 1)})
          (A.map (unramifiedCompletion p k).val y') =
        𝒜.reductionMod (comap_padicComplexInt p) (Ideal.span {(p : PadicComplexInt p) ^ (l + 1)})
          (A.map (unramifiedCompletion p k).val (y l)) := by
  let E := IntermediateField.adjoin k (primeToPRootsOfUnity p)
  have he : E.toSubalgebra = Algebra.adjoin k (primeToPRootsOfUnity p) := by
    refine IntermediateField.adjoin_toSubalgebra_of_isAlgebraic ?_
    rintro x ⟨m, hm, -, hx⟩
    exact ⟨Polynomial.X ^ m - 1, Polynomial.X_pow_sub_C_ne_zero hm 1, by simp [hx]⟩
  let L : IntermediateField k ℂ_[p] :=
    { toSubalgebra := unramifiedCompletion p k
      inv_mem' := by
        intro x hx
        unfold unramifiedCompletion at hx ⊢
        rw [← he] at hx ⊢
        exact E.toSubfield.topologicalClosure.inv_mem hx }
  have hL : IsClosed (L : Set ℂ_[p]) :=
    isClosed_closure (s := (Algebra.adjoin k (primeToPRootsOfUnity p) : Set ℂ_[p]))
  have hV : (intSubring p L).comap (algebraMap k L) =
      placeSubring p (algebraMap k ℂ_[p]) := rfl
  let I (i : ℕ) := Ideal.span {(p : PadicComplexInt p) ^ (i + 1)}
  let : ∀ i, IsLocalRing (PadicComplexInt p ⧸ I i) :=
    isLocalRing_padicComplexInt_mod p (natCast_mem_maximalIdeal p)
  let F (x : A.Point L) := (𝒜.integralPointEquiv hV).symm (𝒜.genericPoint x)
  let f (x : A.Point L) := (Additive.toMul (F x)).left
  have hr (i : ℕ) (x : A.Point L) :
      (Additive.toMul (𝒜.reductionMod (comap_padicComplexInt p) (I i) (A.map L.val x))).left =
        Spec.map (CommRingCat.ofHom (intSubringReduction p L i)) ≫ f x :=
    𝒜.reductionMod_map_extension hV (comap_padicComplexInt p) L.val
      (intSubringToPadicComplexInt p L) (fun _ ↦ rfl) (I i) x
  have hs (i : ℕ) : Spec.map (CommRingCat.ofHom (intSubringReduction p L i)) ≫ f (y (i + 1)) =
      Spec.map (CommRingCat.ofHom (intSubringReduction p L i)) ≫ f (y i) := by
    rw [← hr, ← hr]
    exact congrArg (fun z ↦ (Additive.toMul z).left) (hy i)
  obtain ⟨g, hg, heq⟩ := exists_limit_congruent (intSubringReduction p L)
    (existsUnique_intSubringReduction_limit p L hL)
    (isLocalHom_intSubringReduction p L (natCast_mem_maximalIdeal p))
    𝒜.sch.hom (specOver (integralMap hV)).hom (fun i ↦ f (y i))
    (fun i ↦ Over.w (Additive.toMul (F (y i)))) hs
  let t : 𝒜.PointOf (integralMap hV) := Additive.ofMul (Over.homMk g hg)
  obtain ⟨x, hx⟩ := (𝒜.bijective_genericPoint (Ω := L)).surjective (𝒜.integralPointEquiv hV t)
  have hxt : F x = t := by
    unfold F
    rw [hx, AddEquiv.symm_apply_apply]
  refine ⟨x, fun i ↦ Additive.toMul.injective (Over.OverMorphism.ext ?_)⟩
  change (Additive.toMul (𝒜.reductionMod (comap_padicComplexInt p) (I i) (A.map L.val x))).left =
    (Additive.toMul (𝒜.reductionMod (comap_padicComplexInt p) (I i) (A.map L.val (y i)))).left
  rw [hr, hr]
  change Spec.map _ ≫ (Additive.toMul (F x)).left = _
  rw [hxt]
  exact heq i

end Model

omit [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] [IsScalarTower ℚ_[p] k ℂ_[p]] in
/-- **`C_b` is closed in `A` for the `p`-adic topology** (draft §2 l.429–431, "Since `C_b` embeds
as the inverse image of the closed curve under `[M p^b]`"). If a point `y ∈ A(\widehat{k^{ur}})`
is, modulo every `p^m`, congruent to the second coordinate of some point of `C_b(ℂ_p)`, then `y`
is the second coordinate of a point of `C_b(\widehat{k^{ur}})`.

The Jacobian projection has closed image by properness. Extend that closed set to the
good model and pull it back along the integral point. Its ideal vanishes modulo every
power of `p`, hence vanishes. In positive genus the projection is universally injective
and the lift is defined over the same field. In genus zero the base point suffices. -/
theorem exists_level_of_forall_reductionMod (𝒜 : (ofTC 𝒥.J).GoodModel
      (placeSubring p (algebraMap k ℂ_[p]))) (M b : ℕ)
    (y : (ofTC 𝒥.J).Point (unramifiedCompletion p k))
    (hy : ∀ m : ℕ, ∃ P : SAV.spec k ℂ_[p] ⟶ level 𝒥 z M p b,
      𝒜.reductionMod (comap_padicComplexInt p) (Ideal.span {(p : PadicComplexInt p) ^ m})
          (jacCoord 𝒥 z P) =
        𝒜.reductionMod (comap_padicComplexInt p) (Ideal.span {(p : PadicComplexInt p) ^ m})
          ((ofTC 𝒥.J).map (unramifiedCompletion p k).val y)) :
    ∃ Q : SAV.spec k (unramifiedCompletion p k) ⟶ level 𝒥 z M p b, jacCoord 𝒥 z Q = y := by
  have : CharZero k := ⟨fun m n h ↦ Nat.cast_injective (R := ℂ_[p])
    (by simpa only [map_natCast] using congrArg (algebraMap k ℂ_[p]) h)⟩
  obtain ⟨F, _, _, ξ, hF, hflat, hmono⟩ := X.exists_curveFunctionField
  let E := IntermediateField.adjoin k (primeToPRootsOfUnity p)
  have he : E.toSubalgebra = Algebra.adjoin k (primeToPRootsOfUnity p) := by
    refine IntermediateField.adjoin_toSubalgebra_of_isAlgebraic ?_
    rintro x ⟨m, hm, -, hx⟩
    exact ⟨Polynomial.X ^ m - 1, Polynomial.X_pow_sub_C_ne_zero hm 1, by simp [hx]⟩
  let L : IntermediateField k ℂ_[p] :=
    { toSubalgebra := unramifiedCompletion p k
      inv_mem' := by
        intro x hx
        unfold unramifiedCompletion at hx ⊢
        rw [← he] at hx ⊢
        exact E.toSubfield.topologicalClosure.inv_mem hx }
  let y' : (ofTC 𝒥.J).Point L := y
  by_cases hg : genus k F = 0
  · have hJ := JacobianGenus.dimNat_eq_genus hF X ξ ⟨hflat, hmono⟩ 𝒥
    have := AV.subsingleton_point_of_dimNat_eq_zero (L := L)
      (ofTC 𝒥.J) (hJ.trans hg)
    exact ⟨CartesianMonoidalCategory.toUnit _ ≫ basePoint 𝒥 z (M * p ^ b), Subsingleton.elim _ _⟩
  refine exists_jacCoord_of_mem_range 𝒥 z (N := M * p ^ b)
    (abelEmbedding_injective 𝒥 z hF ξ hflat hmono hg) y' ?_
  rw [← AV.image_map L.val]
  apply image_mem_of_forall_reductionMod p 𝒜 (comap_padicComplexInt p) _
    (isClosed_range_toJac 𝒥 z (M * p ^ b))
  intro m
  obtain ⟨P, hP⟩ := hy m
  exact ⟨jacCoord 𝒥 z P, ⟨P.left (default : PrimeSpectrum ℂ_[p]), rfl⟩, hP⟩

omit [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] [IsScalarTower ℚ_[p] k ℂ_[p]] in
/-- Iterating `reductionMod_nsmul_p_eq_zero`: congruence modulo `p` becomes congruence modulo
`p^{l+1}` after multiplication by `p^l`. -/
theorem reductionMod_pow_nsmul_eq {A : SAV.AbVar k}
    (𝒜 : A.GoodModel (placeSubring p (algebraMap k ℂ_[p]))) (l : ℕ) {x y : A.Point ℂ_[p]}
    (h : 𝒜.reductionMod (comap_padicComplexInt p) (Ideal.span {(p : PadicComplexInt p)}) x =
      𝒜.reductionMod (comap_padicComplexInt p) (Ideal.span {(p : PadicComplexInt p)}) y) :
    𝒜.reductionMod (comap_padicComplexInt p) (Ideal.span {(p : PadicComplexInt p) ^ (l + 1)})
        (p ^ l • x) =
      𝒜.reductionMod (comap_padicComplexInt p) (Ideal.span {(p : PadicComplexInt p) ^ (l + 1)})
        (p ^ l • y) := by
  rw [← sub_eq_zero, ← map_sub, ← smul_sub]
  rw [← sub_eq_zero, ← map_sub] at h
  induction l with
  | zero =>
    rw [zero_add, pow_one, pow_zero, one_smul]
    exact h
  | succ l ih =>
    rw [show p ^ (l + 1) • (x - y) = p • (p ^ l • (x - y)) by rw [pow_succ', mul_smul]]
    exact reductionMod_nsmul_p_eq_zero p 𝒜 (by omega) ih

omit [Fact p.Prime] [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] [IsScalarTower ℚ_[p] k ℂ_[p]]
  in
omit [Fact p.Prime] [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] [IsScalarTower ℚ_[p] k ℂ_[p]]
  in
theorem pow_smul_pow_smul {G : Type*} [AddCommGroup G] (a c : ℕ) (x : G) :
    p ^ a • p ^ c • x = p ^ (a + c) • x := by
  rw [smul_smul, ← pow_add]

omit [Fact p.Prime] [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] [IsScalarTower ℚ_[p] k ℂ_[p]]
  in
/-- With `c e + d m = 1` and `(e m) r = 0`, the element `(c e) r` is killed by `m` and
`r - (c e) r` by `e`. -/
theorem smul_aux {G : Type*} [AddCommGroup G] {r : G} {e m : ℕ} {c d : ℤ}
    (hcd : c * e + d * m = 1) (hr : (e * m) • r = 0) :
    m • ((c * e) • r) = 0 ∧ e • (r - (c * e) • r) = 0 := by
  have hr' : ((e * m : ℕ) : ℤ) • r = 0 := by rw [natCast_zsmul]; exact hr
  constructor
  · rw [← natCast_zsmul, smul_smul,
      show (m : ℤ) * (c * e) = c * ((e * m : ℕ) : ℤ) by push_cast; ring, mul_smul, hr', smul_zero]
  · have h : r - (c * e) • r = (d * m) • r := by
      rw [show d * (m : ℤ) = 1 - c * e by linarith, sub_smul, one_smul]
    rw [h, ← natCast_zsmul, smul_smul,
      show (e : ℤ) * (d * m) = d * ((e * m : ℕ) : ℤ) by push_cast; ring, mul_smul, hr', smul_zero]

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
  have hd : 0 < M * p ^ r := by
    have hp' := (Fact.out : p.Prime).one_lt
    have hm : M ≠ 0 := by
      rintro rfl
      simp only [Nat.coprime_zero_left] at hM
      omega
    positivity
  obtain ⟨ι⟩ := nonempty_residue_embedding p
  obtain ⟨θ, hθ⟩ := exists_compatible_witt_lift p hk ι
  obtain ⟨S, c, hc⟩ := firstJet_arc p 𝒥 z hp hk hg 𝒢 θ _ hd
  obtain ⟨T, hT⟩ := exists_finite_reductions p 𝒢.jac (comap_padicComplexInt p) ι S
  obtain ⟨n₀, hn₀⟩ := exists_eisenstein_coeff_bound (k := k) p H (c + 1)
  refine ⟨T, max n₀ (r + 1), fun n hn L hL hH P ↦ ?_⟩
  let E := maxUnramified p k L
  let hC := comap_padicComplexInt p (k := k)
  obtain ⟨hfin, hE, v, F, U, hv, hF, hU⟩ :=
    exists_arc_of_different_le p 𝒢.jac hC hk L hL H hH (jacCoord 𝒥 z P)
  obtain ⟨τ, hτ, ht⟩ := hθ L
  have hvC (b : intSubring p E) : (v (PowerSeries.C b) : ℂ_[p]) = ((b : E) : ℂ_[p]) :=
    congrArg (fun x : PadicComplexInt p ↦ (x : ℂ_[p])) (RingHom.congr_fun hv b)
  -- The value at the uniformizer of [M p^n]U lies on the curve.
  have h := SplitLocal.abelValue_toCurve 𝒥 z (M * p ^ n) (SAV.specMap L.val ≫ P)
  rw [← map_jacCoord] at h
  obtain ⟨x, hx⟩ := (SplitLocal.exists_abelEmbedding_eq_iff_exists_integral_abel 𝒢 hC _).mp
    ⟨_, h⟩
  have hx' : x.left ≫ 𝒢.abel.left = Spec.map (CommRingCat.ofHom v) ≫
      (Additive.toMul (p ^ n • M • U)).left := by
    rw [smul_comm (p ^ n) M, ← mul_smul, hU, ← Over.comp_left, hx]
  -- The Eisenstein estimate now puts its Witt jet on the curve as well.
  have := GoodModels.isClosedImmersion_abel 𝒥 z hg 𝒢
  obtain ⟨y, hy⟩ := exists_witt_factor_of_eisenstein p 𝒢.jac _ τ v n _
    (hn₀ n (by omega) E hfin hE v hvC F hF) 𝒢.abel.left (M • U) x.left hx'
  rw [smul_comm (p ^ n) M, ← mul_smul, level_eq M p (show r ≤ n by omega), mul_smul] at hy
  -- Apply the finite pullback along [M p^r] at precision (c + 1)e, then evaluate
  -- the resulting constant jet of length e at the uniformizer and at zero.
  obtain ⟨s, hs, he⟩ := hc _ _ τ hτ _ F.natDegree le_rfl U (p ^ (n - r))
    (dvd_pow_self _ (by omega)) ⟨y, hy⟩
  obtain ⟨u, hu, hmod⟩ := exists_point_of_constant_jet p 𝒢.jac hC ι E hE τ ht v hv hF.positive
    (hF.norm_pow p hE).le _ _ (hU _) s he
  exact ⟨u, hT _ (hu.symm ▸ hs), hmod⟩


/-- Draft §2 l.417–427: for each `l`, modulo `p^{l+1}` the points `π(P_n)` of Lemma 2.5
eventually take values in a finite set, and each value is that of an unramified point. -/
theorem bounded_different_finite_mod (hp : p ≠ 2)
    (hk : ∀ x : k, x ≠ 0 → ∃ m : ℤ, ‖algebraMap k ℂ_[p] x‖ = (p : ℝ) ^ m)
    (hg : 2 ≤ (ofTC 𝒥.J).dimNat) (𝒢 : GoodModels 𝒥 z (placeSubring p (algebraMap k ℂ_[p])))
    {M : ℕ} (hM : M.Coprime p) (b : ℕ) (H : ℝ) (L : ℕ → IntermediateField k ℂ_[p])
    (hL : ∀ n, FiniteDimensional k (L n)) (hH : ∀ n, different p k (L n) ≤ H)
    (P : ∀ n, SAV.spec k (L n) ⟶ level 𝒥 z M p (b + n)) (l : ℕ) :
    (∃ F : Finset (𝒢.jac.PointOf ((Ideal.Quotient.mk
        (Ideal.span {(p : PadicComplexInt p) ^ (l + 1)})).comp
          (integralMap (comap_padicComplexInt p)))), ∀ᶠ n in atTop,
      𝒢.jac.reductionMod (comap_padicComplexInt p) (Ideal.span {(p : PadicComplexInt p) ^ (l + 1)})
        ((ofTC 𝒥.J).map (L n).val
          (jacCoord 𝒥 z (P n ≫ levelMap 𝒥 z M p (Nat.le_add_right b n)))) ∈ F) ∧
    ∀ᶠ n in atTop, ∃ y : (ofTC 𝒥.J).Point (unramifiedCompletion p k),
      𝒢.jac.reductionMod (comap_padicComplexInt p) (Ideal.span {(p : PadicComplexInt p) ^ (l + 1)})
          ((ofTC 𝒥.J).map (L n).val
            (jacCoord 𝒥 z (P n ≫ levelMap 𝒥 z M p (Nat.le_add_right b n)))) =
        𝒢.jac.reductionMod (comap_padicComplexInt p)
          (Ideal.span {(p : PadicComplexInt p) ^ (l + 1)})
          ((ofTC 𝒥.J).map (unramifiedCompletion p k).val y) := by
  classical
  obtain ⟨S, n₀, hS⟩ := unrclose p 𝒥 z hp hk hg 𝒢 hM (b + l) H
  have key : ∀ n ≥ n₀ + l, ∃ y : (ofTC 𝒥.J).Point (unramifiedCompletion p k),
      𝒢.jac.reduction (comap_padicComplexInt p)
          ((ofTC 𝒥.J).map (unramifiedCompletion p k).val y) ∈ S ∧
        𝒢.jac.reductionMod (comap_padicComplexInt p)
            (Ideal.span {(p : PadicComplexInt p) ^ (l + 1)})
            ((ofTC 𝒥.J).map (L n).val
              (jacCoord 𝒥 z (P n ≫ levelMap 𝒥 z M p (Nat.le_add_right b n)))) =
          𝒢.jac.reductionMod (comap_padicComplexInt p)
            (Ideal.span {(p : PadicComplexInt p) ^ (l + 1)})
            (p ^ l • (ofTC 𝒥.J).map (unramifiedCompletion p k).val y) := by
    intro n hn
    obtain ⟨u', hu'S, hu'⟩ := hS (b + n) (by omega) (L n) (hL n) (hH n) (P n)
    refine ⟨(ofTC 𝒥.J).map (toUnramifiedCompletion p (L n)) u', ?_, ?_⟩
    · rwa [← map_maxUnramified_val]
    · have e : p ^ l • p ^ (b + n - (b + l)) • (ofTC 𝒥.J).map (L n).val (jacCoord 𝒥 z (P n)) =
          (ofTC 𝒥.J).map (L n).val
            (jacCoord 𝒥 z (P n ≫ levelMap 𝒥 z M p (Nat.le_add_right b n))) := by
        rw [pow_smul_pow_smul, jacCoord_levelMap, map_nsmul, Nat.add_sub_cancel_left]
        congr 2
        omega
      rw [← e, ← map_maxUnramified_val]
      exact reductionMod_pow_nsmul_eq p 𝒢.jac l hu'
  let rep : 𝒢.jac.PointOf (residueMap (comap_padicComplexInt p)) →
      𝒢.jac.PointOf ((Ideal.Quotient.mk (Ideal.span {(p : PadicComplexInt p) ^ (l + 1)})).comp
        (integralMap (comap_padicComplexInt p))) := fun s =>
    if h : ∃ y : (ofTC 𝒥.J).Point (unramifiedCompletion p k), 𝒢.jac.reduction
        (comap_padicComplexInt p) ((ofTC 𝒥.J).map (unramifiedCompletion p k).val y) = s then
      𝒢.jac.reductionMod (comap_padicComplexInt p)
        (Ideal.span {(p : PadicComplexInt p) ^ (l + 1)})
        (p ^ l • (ofTC 𝒥.J).map (unramifiedCompletion p k).val h.choose)
    else 0
  refine ⟨⟨S.image rep, ?_⟩, ?_⟩
  · filter_upwards [eventually_ge_atTop (n₀ + l)] with n hn
    obtain ⟨y, hyS, hy⟩ := key n hn
    rw [Finset.mem_image]
    refine ⟨_, hyS, ?_⟩
    have hex : ∃ y' : (ofTC 𝒥.J).Point (unramifiedCompletion p k),
        𝒢.jac.reduction (comap_padicComplexInt p)
            ((ofTC 𝒥.J).map (unramifiedCompletion p k).val y') =
          𝒢.jac.reduction (comap_padicComplexInt p)
            ((ofTC 𝒥.J).map (unramifiedCompletion p k).val y) := ⟨y, rfl⟩
    simp only [rep]
    rw [dite_eq_left_of_eq_true (eq_true hex), hy]
    apply reductionMod_pow_nsmul_eq p 𝒢.jac l
    rw [← sub_eq_zero, ← map_sub, ← map_sub]
    apply reductionMod_p_eq_zero_of_reduction_eq_zero p 𝒢.jac hk
    rw [map_sub, map_sub, hex.choose_spec, sub_self]
  · filter_upwards [eventually_ge_atTop (n₀ + l)] with n hn
    obtain ⟨y, -, hy⟩ := key n hn
    exact ⟨p ^ l • y, by
      rw [hy, map_nsmul ((ofTC 𝒥.J).map (unramifiedCompletion p k).val)]⟩

omit [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] [IsScalarTower ℚ_[p] k ℂ_[p]] in
/-- Draft §2 l.427–429: if, modulo each `p^{l+1}`, a sequence in `A(ℂ_p)` eventually takes
finitely many values, each that of a point of `A(\widehat{k^{ur}})`, then a subsequence converges
`p`-adically to a point of `A(\widehat{k^{ur}})` (a diagonal subsequence). -/
theorem exists_subseq_tendsto_unramified {A : SAV.AbVar k}
    (𝒜 : A.GoodModel (placeSubring p (algebraMap k ℂ_[p]))) (x : ℕ → A.Point ℂ_[p])
    (hx : ∀ l, (∃ F : Finset (𝒜.PointOf ((Ideal.Quotient.mk
        (Ideal.span {(p : PadicComplexInt p) ^ (l + 1)})).comp
          (integralMap (comap_padicComplexInt p)))), ∀ᶠ n in atTop,
      𝒜.reductionMod (comap_padicComplexInt p) (Ideal.span {(p : PadicComplexInt p) ^ (l + 1)})
        (x n) ∈ F) ∧
      ∀ᶠ n in atTop, ∃ y : A.Point (unramifiedCompletion p k),
        𝒜.reductionMod (comap_padicComplexInt p) (Ideal.span {(p : PadicComplexInt p) ^ (l + 1)})
            (x n) =
          𝒜.reductionMod (comap_padicComplexInt p)
            (Ideal.span {(p : PadicComplexInt p) ^ (l + 1)})
            (A.map (unramifiedCompletion p k).val y)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ y' : A.Point (unramifiedCompletion p k), ∀ m, ∀ᶠ i in atTop,
      𝒜.reductionMod (comap_padicComplexInt p) (Ideal.span {(p : PadicComplexInt p) ^ m})
          (x (φ i)) =
        𝒜.reductionMod (comap_padicComplexInt p) (Ideal.span {(p : PadicComplexInt p) ^ m})
          (A.map (unramifiedCompletion p k).val y') := by
  obtain ⟨φ, hφ, v, hv⟩ := exists_subseq_eventually_eq (fun l n =>
    𝒜.reductionMod (comap_padicComplexInt p) (Ideal.span {(p : PadicComplexInt p) ^ (l + 1)})
      (x n)) (fun l => (hx l).1)
  have hrep : ∀ l, ∃ y : A.Point (unramifiedCompletion p k),
      𝒜.reductionMod (comap_padicComplexInt p) (Ideal.span {(p : PadicComplexInt p) ^ (l + 1)})
        (A.map (unramifiedCompletion p k).val y) = v l := by
    intro l
    obtain ⟨i, hi1, y, hy⟩ := ((hv l).and (hφ.tendsto_atTop.eventually (hx l).2)).exists
    exact ⟨y, hy.symm.trans hi1⟩
  choose y hy using hrep
  have hcompat : ∀ l, 𝒜.reductionMod (comap_padicComplexInt p)
        (Ideal.span {(p : PadicComplexInt p) ^ (l + 1)})
        (A.map (unramifiedCompletion p k).val (y (l + 1))) =
      𝒜.reductionMod (comap_padicComplexInt p) (Ideal.span {(p : PadicComplexInt p) ^ (l + 1)})
        (A.map (unramifiedCompletion p k).val (y l)) := by
    intro l
    obtain ⟨i, hi1, hi2⟩ := ((hv l).and (hv (l + 1))).exists
    rw [hy l, ← hi1]
    exact reductionMod_pow_eq_of_le p 𝒜 (by omega) ((hy (l + 1)).trans hi2.symm)
  obtain ⟨y', hy'⟩ := exists_limit_unramifiedCompletion p 𝒜 y hcompat
  refine ⟨φ, hφ, y', fun m => ?_⟩
  filter_upwards [hv m] with i hi
  exact reductionMod_pow_eq_of_le p 𝒜 (by omega) (hi.trans ((hy' m).trans (hy m)).symm)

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
  obtain ⟨φ, hφ, y', hlim⟩ := exists_subseq_tendsto_unramified p 𝒢.jac _
    (bounded_different_finite_mod p 𝒥 z hp hk hg 𝒢 hM b H L hL hH P)
  -- Draft l.429–431: the limit lies on `C_b`.
  obtain ⟨Q, hQ⟩ := exists_level_of_forall_reductionMod p 𝒥 z 𝒢.jac M b y' (fun m => by
    obtain ⟨i, hi⟩ := (hlim m).exists
    refine ⟨SAV.specMap (L (φ i)).val ≫ P (φ i) ≫ levelMap 𝒥 z M p (Nat.le_add_right b (φ i)),
      ?_⟩
    rw [← map_jacCoord]
    exact hi)
  refine ⟨φ, hφ, Q, fun m => ?_⟩
  rw [hQ]
  exact hlim m


/-- Draft §2 l.443–447: if the reduction of `u ∈ A(L₀)` is killed by `p^E m` with `m` prime to
`p`, then `u` is congruent to an `m`-torsion point `t ∈ A(L₀)` modulo every `p^{l+1}` after
multiplication by `p^{l+E}`. The prime-to-`p` part of the reduction lifts to `t`, the difference
`u - t` becomes `0` modulo `p` after multiplication by `p^E`, and then by `p^l` it becomes `0`
modulo `p^{l+1}`. -/
theorem exists_torsion_congr (hk : ∀ x : k, x ≠ 0 → ∃ m : ℤ, ‖algebraMap k ℂ_[p] x‖ = (p : ℝ) ^ m)
    {A : SAV.AbVar k} (𝒜 : A.GoodModel (placeSubring p (algebraMap k ℂ_[p])))
    (L : IntermediateField k ℂ_[p]) (hL : FiniteDimensional k L)
    (u : A.Point (maxUnramified p k L)) {E m : ℕ} (hm : 0 < m) (hmp : m.Coprime p)
    (hred : (p ^ E * m) • 𝒜.reduction (comap_padicComplexInt p)
      (A.map (maxUnramified p k L).val u) = 0) :
    ∃ t : A.Point (maxUnramified p k L), m • t = 0 ∧ ∀ l : ℕ,
      𝒜.reductionMod (comap_padicComplexInt p) (Ideal.span {(p : PadicComplexInt p) ^ (l + 1)})
          (p ^ (l + E) • A.map (maxUnramified p k L).val u) =
        𝒜.reductionMod (comap_padicComplexInt p) (Ideal.span {(p : PadicComplexInt p) ^ (l + 1)})
          (p ^ (l + E) • A.map (maxUnramified p k L).val t) := by
  obtain ⟨c, d, hcd⟩ := Nat.isCoprime_iff_coprime.mpr (Nat.Coprime.pow_left E hmp.symm)
  obtain ⟨hw, hdiff⟩ := smul_aux hcd hred
  rw [← map_zsmul, ← map_zsmul] at hw
  obtain ⟨t, ht, htw⟩ := exists_nsmul_eq_zero_reduction_eq p 𝒜 L hL
    ((c * ((p ^ E : ℕ) : ℤ)) • u) hm hmp hw
  refine ⟨t, ht, fun l => ?_⟩
  have h1 : 𝒜.reduction (comap_padicComplexInt p)
      (A.map (maxUnramified p k L).val (p ^ E • (u - t))) = 0 := by
    rw [map_nsmul, map_nsmul, map_sub, map_sub, htw, map_zsmul, map_zsmul]
    exact hdiff
  rw [map_maxUnramified_val] at h1
  have h2 := reductionMod_p_eq_zero_of_reduction_eq_zero p 𝒜 hk h1
  rw [← map_maxUnramified_val] at h2
  have e2 : A.map (maxUnramified p k L).val (p ^ E • (u - t)) =
      p ^ E • A.map (maxUnramified p k L).val u - p ^ E • A.map (maxUnramified p k L).val t := by
    rw [map_nsmul, map_sub, smul_sub]
  rw [e2, map_sub, sub_eq_zero] at h2
  have h3 := reductionMod_pow_nsmul_eq p 𝒜 l h2
  rwa [pow_smul_pow_smul, pow_smul_pow_smul] at h3

/-- Draft §2 l.443–448: under the hypotheses of `bounded_different_torsion`, modulo each `p^{l+1}`
the limit `Q` is congruent to a prime-to-`p` torsion point. -/
theorem bounded_different_torsion_mod (hp : p ≠ 2)
    (hk : ∀ x : k, x ≠ 0 → ∃ m : ℤ, ‖algebraMap k ℂ_[p] x‖ = (p : ℝ) ^ m)
    (hg : 2 ≤ (ofTC 𝒥.J).dimNat) (𝒢 : GoodModels 𝒥 z (placeSubring p (algebraMap k ℂ_[p])))
    {M : ℕ} (hM : M.Coprime p) (b : ℕ) (H : ℝ) (L : ℕ → IntermediateField k ℂ_[p])
    (hL : ∀ n, FiniteDimensional k (L n)) (hH : ∀ n, different p k (L n) ≤ H) (H' : ℕ)
    (hH' : ∀ n, padicValNat p (Module.finrank k (maxUnramified p k (L n))) ≤ H')
    (P : ∀ n, SAV.spec k (L n) ⟶ level 𝒥 z M p (b + n)) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (Q : SAV.spec k ℂ_[p] ⟶ level 𝒥 z M p b)
    (hQ : ∀ m : ℕ, ∀ᶠ i in atTop,
      𝒢.jac.reductionMod (comap_padicComplexInt p) (Ideal.span {(p : PadicComplexInt p) ^ m})
          ((ofTC 𝒥.J).map (L (φ i)).val
            (jacCoord 𝒥 z (P (φ i) ≫ levelMap 𝒥 z M p (Nat.le_add_right b (φ i))))) =
        𝒢.jac.reductionMod (comap_padicComplexInt p) (Ideal.span {(p : PadicComplexInt p) ^ m})
          (jacCoord 𝒥 z Q)) (l : ℕ) :
    ∃ τ : (ofTC 𝒥.J).Point ℂ_[p], ∃ m : ℕ, 0 < m ∧ m.Coprime p ∧ m • τ = 0 ∧
      𝒢.jac.reductionMod (comap_padicComplexInt p) (Ideal.span {(p : PadicComplexInt p) ^ (l + 1)})
          (jacCoord 𝒥 z Q) =
        𝒢.jac.reductionMod (comap_padicComplexInt p)
          (Ideal.span {(p : PadicComplexInt p) ^ (l + 1)}) τ := by
  obtain ⟨E, hE⟩ := exists_pow_mul_nsmul_reduction_eq_zero p 𝒢.jac H'
  obtain ⟨S, n₀, hS⟩ := unrclose p 𝒥 z hp hk hg 𝒢 hM (b + (l + E)) H
  obtain ⟨i, hi, hi'⟩ := ((hQ (l + 1)).and
    (hφ.tendsto_atTop.eventually (eventually_ge_atTop (n₀ + (l + E))))).exists
  obtain ⟨u', -, hu'⟩ := hS (b + φ i) (by omega) (L (φ i)) (hL (φ i)) (hH (φ i)) (P (φ i))
  obtain ⟨m, hm, hmp, hred⟩ := hE (L (φ i)) (hL (φ i)) (hH' (φ i)) u'
  obtain ⟨t, ht, h3⟩ := exists_torsion_congr p hk 𝒢.jac (L (φ i)) (hL (φ i)) u' hm hmp hred
  specialize h3 l
  have e4 : p ^ (l + E) • p ^ (b + φ i - (b + (l + E))) •
        (ofTC 𝒥.J).map (L (φ i)).val (jacCoord 𝒥 z (P (φ i))) =
      (ofTC 𝒥.J).map (L (φ i)).val
        (jacCoord 𝒥 z (P (φ i) ≫ levelMap 𝒥 z M p (Nat.le_add_right b (φ i)))) := by
    rw [pow_smul_pow_smul, jacCoord_levelMap, map_nsmul, Nat.add_sub_cancel_left]
    congr 2
    omega
  have h4 := reductionMod_pow_nsmul_eq p 𝒢.jac (l + E) hu'
  rw [e4] at h4
  refine ⟨p ^ (l + E) • (ofTC 𝒥.J).map (maxUnramified p k (L (φ i))).val t, m, hm, hmp, ?_, ?_⟩
  · rw [smul_comm, ← map_nsmul, ht, map_zero, smul_zero]
  · exact hi.symm.trans ((reductionMod_pow_eq_of_le p 𝒢.jac (by omega) h4).trans h3)

omit [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] [IsScalarTower ℚ_[p] k ℂ_[p]] in
/-- Draft §2 l.448–450: a point of `A(ℂ_p)` congruent modulo every `p^{l+1}` to a prime-to-`p`
torsion point is itself prime-to-`p` torsion, since such torsion points congruent modulo `p` are
equal. -/
theorem exists_nsmul_eq_zero_of_forall_reductionMod {A : SAV.AbVar k}
    (𝒜 : A.GoodModel (placeSubring p (algebraMap k ℂ_[p]))) (q : A.Point ℂ_[p])
    (h : ∀ l : ℕ, ∃ τ : A.Point ℂ_[p], ∃ m : ℕ, 0 < m ∧ m.Coprime p ∧ m • τ = 0 ∧
      𝒜.reductionMod (comap_padicComplexInt p) (Ideal.span {(p : PadicComplexInt p) ^ (l + 1)}) q =
        𝒜.reductionMod (comap_padicComplexInt p)
          (Ideal.span {(p : PadicComplexInt p) ^ (l + 1)}) τ) :
    ∃ m : ℕ, 0 < m ∧ m.Coprime p ∧ m • q = 0 := by
  choose τ m hm hmp hmτ hτQ using h
  have hτeq : ∀ l, τ l = τ 0 := by
    intro l
    rw [← sub_eq_zero]
    refine eq_zero_of_nsmul_eq_zero_of_reduction_eq_zero p 𝒜 (m := m l * m 0)
      (Nat.mul_pos (hm l) (hm 0)) (Nat.Coprime.mul_left (hmp l) (hmp 0)) ?_ ?_
    · have e1 : (m l * m 0) • τ l = 0 := by rw [mul_comm, mul_smul, hmτ l, smul_zero]
      have e2 : (m l * m 0) • τ 0 = 0 := by rw [mul_smul, hmτ 0, smul_zero]
      rw [smul_sub, e1, e2, sub_zero]
    · rw [map_sub, sub_eq_zero]
      refine reduction_eq_of_reductionMod_eq 𝒜 _
        (I := Ideal.span {(p : PadicComplexInt p) ^ 1}) ?_ ?_
      · rw [pow_one, Ideal.span_singleton_le_iff_mem]
        exact natCast_mem_maximalIdeal p
      · exact (reductionMod_pow_eq_of_le p 𝒜 (m := 1) (by omega) (hτQ l)).symm.trans
          (reductionMod_pow_eq_of_le p 𝒜 (m := 1) (by omega) (hτQ 0))
  have hq : q = τ 0 := by
    rw [← sub_eq_zero]
    apply eq_zero_of_forall_reductionMod_eq_zero p 𝒜
    intro j
    rw [map_sub, sub_eq_zero]
    rcases j with _ | j
    · exact reductionMod_pow_eq_of_le p 𝒜 (Nat.zero_le _) (hτQ 0)
    · exact (hτQ j).trans (congrArg _ (hτeq j))
  exact ⟨m 0, hm 0, hmp 0, by rw [hq, hmτ 0]⟩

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
  obtain ⟨H', hH'⟩ := hL₀
  obtain ⟨m, hm, hmp, hq⟩ := exists_nsmul_eq_zero_of_forall_reductionMod p 𝒢.jac _
    (bounded_different_torsion_mod p 𝒥 z hp hk hg 𝒢 hM b H L hL hH H' hH' P φ hφ Q hQ)
  open scoped CategoryTheory.MonObj in
  have hpow : (Q ≫ toJac 𝒥 z (M * p ^ b)) ^ m = 1 := by
    apply pow_eq_one_of_comp_jacSelfIso 𝒥
    apply Additive.ofMul.injective
    rw [ofMul_pow, Category.assoc]
    exact hq
  open scoped CategoryTheory.MonObj in
  have hdvd := orderOf_dvd_of_pow_eq_one hpow
  exact ⟨(Nat.pos_of_dvd_of_pos hdvd hm).ne', Nat.Coprime.coprime_dvd_left hdvd hmp⟩

end SectionConjecture.LocalCover
