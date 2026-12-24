import SectionConjecture.PartI.SplitNear.SmoothLifting
import SectionConjecture.PartI.JetSchemes
import SectionConjecture.PartI.BoundedDifferent

/-!
# Lifting a congruence on the Abel image

Draft §4, `splitlocal.tex` l.229–247. A reduction in the Abel image over the integers
of `ℂ_p` descends to the corresponding quotient over a finite extension `L`. Lift
on the smooth curve and return to the generic fibre by properness. The two
identities for `C_N` express the condition on its coordinates in the Jacobian.
-/

noncomputable section

namespace SectionConjecture.LocalCover

open CpExt

variable (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [Algebra k ℂ_[p]]
  (E : IntermediateField k ℂ_[p])

/-- The kernel of reduction inside `𝒪_{ℂ_p}` is the same principal ideal in `𝒪_E`. -/
theorem ker_intSubringReduction (i : ℕ) :
    RingHom.ker (intSubringReduction p E i) = Ideal.span {(p : intSubring p E) ^ (i + 1)} := by
  ext x
  rw [RingHom.mem_ker, intSubringReduction, RingHom.comp_apply,
    Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨y, hy⟩
    have hp : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    have hy' : E.val (x : E) = (p : ℂ_[p]) ^ (i + 1) * (y : ℂ_[p]) := by
      change ((intSubringToPadicComplexInt p E x) : ℂ_[p]) = _
      simpa using congrArg (algebraMap (PadicComplexInt p) ℂ_[p]) hy
    have hw : E.val ((x : E) / (p : E) ^ (i + 1)) = (y : ℂ_[p]) := by
      rw [map_div₀, map_pow, map_natCast, div_eq_iff (pow_ne_zero _ hp), mul_comm]
      exact hy'
    have hw' : (x : E) / (p : E) ^ (i + 1) ∈ intSubring p E := by
      change E.val ((x : E) / (p : E) ^ (i + 1)) ∈ PadicComplexInt p
      rw [hw]
      exact y.property
    refine ⟨⟨_, hw'⟩, Subtype.ext (E.val.injective ?_)⟩
    change E.val (x : E) = E.val ((p : E) ^ (i + 1) * ((x : E) / (p : E) ^ (i + 1)))
    rw [map_mul, map_pow, map_natCast, hw]
    exact hy'
  · intro hx
    simpa using map_dvd (intSubringToPadicComplexInt p E) hx

/-- The integers of a closed subfield of `ℂ_p` are adically complete for each positive
power of `p`, by the existence and uniqueness of the limit of compatible reductions. -/
theorem isAdicComplete_intSubring (hE : IsClosed (E : Set ℂ_[p])) (i : ℕ) :
    IsAdicComplete (Ideal.span {(p : intSubring p E) ^ (i + 1)}) (intSubring p E) := by
  let I : Ideal (intSubring p E) := Ideal.span {(p : intSubring p E) ^ (i + 1)}
  let J : Ideal (intSubring p E) := Ideal.span {(p : intSubring p E)}
  have hpow (n : ℕ) : I ^ n = J ^ ((i + 1) * n) := by
    dsimp only [I, J]
    rw [pow_mul, Ideal.span_singleton_pow (p : intSubring p E) (i + 1)]
  have hmod {n : ℕ} {a b : intSubring p E} :
      a ≡ b [SMOD (I ^ n • ⊤ : Submodule (intSubring p E) (intSubring p E))] ↔
        a - b ∈ J ^ ((i + 1) * n) := by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, hpow]
  have hred (n : ℕ) {a b : intSubring p E} :
      intSubringReduction p E n a = intSubringReduction p E n b ↔ a - b ∈ J ^ (n + 1) := by
    dsimp only [J]
    rw [← RingHom.sub_mem_ker_iff, ker_intSubringReduction, Ideal.span_singleton_pow]
  have hle (n : ℕ) : n ≤ (i + 1) * n := by
    calc
      n = 1 * n := (one_mul n).symm
      _ ≤ (i + 1) * n := Nat.mul_le_mul_right n (Nat.succ_le_succ (Nat.zero_le i))
  change IsAdicComplete I (intSubring p E)
  refine { haus' := ?_, prec' := ?_ }
  · intro x hx
    obtain ⟨a, _, huniq⟩ := existsUnique_intSubringReduction_limit p E hE (fun _ => 0) fun _ => rfl
    have hxa : x = a := huniq x fun n => (hred n).mpr <|
      Ideal.pow_le_pow_right (hle (n + 1)) (hmod.mp (hx (n + 1)))
    exact hxa.trans (huniq 0 (fun _ => rfl)).symm
  · intro f hf
    let s (n : ℕ) := f (n + 1)
    have hs (n : ℕ) : intSubringReduction p E n (s (n + 1)) = intSubringReduction p E n (s n) :=
      (hred n).mpr <| Ideal.pow_le_pow_right (hle (n + 1)) <|
        hmod.mp (hf (Nat.le_succ (n + 1))).symm
    obtain ⟨a, ha, _⟩ := existsUnique_intSubringReduction_limit p E hE s hs
    refine ⟨a, fun n => hmod.mpr ?_⟩
    let m := (i + 1) * n
    have hfm : f n - s m ∈ J ^ m :=
      hmod.mp (hf ((hle n).trans (Nat.le_succ m)))
    have hma : s m - a ∈ J ^ m :=
      Ideal.pow_le_pow_right (Nat.le_succ m) ((hred m).mp (ha m).symm)
    simpa only [sub_add_sub_cancel] using (J ^ m).add_mem hfm hma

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

/-- A point `x ∈ X(R)` whose Abel value is `N • v` lifts to a point `(x, v)` of `C_N(R)` whose
second coordinate is `v`. -/
theorem exists_jacCoord_eq_of_abelValue_eq (x : SAV.spec k R ⟶ X.baseChange k)
    (v : (ofTC 𝒥.J).Point R) (h : abelValue 𝒥 z x = N • v) :
    ∃ P : SAV.spec k R ⟶ cover 𝒥 z N, jacCoord 𝒥 z P = v := by
  obtain ⟨w, rfl⟩ : ∃ w : SAV.spec k R ⟶ (ofTC 𝒥.J).sch, Additive.ofMul w = v :=
    ⟨Additive.toMul v, rfl⟩
  change Additive.ofMul (x ≫ abelEmbedding 𝒥 z ≫ (jacSelfIso 𝒥).hom) =
    Additive.ofMul (w ^ N) at h
  have h₁ : x ≫ abelEmbedding 𝒥 z ≫ (jacSelfIso 𝒥).hom = w ^ N :=
    Additive.ofMul.injective h
  have h₂ : x ≫ abelEmbedding 𝒥 z = (w ≫ (jacSelfIso 𝒥).inv) ≫ mulMap 𝒥 k N := by
    rw [comp_mulMap', ← cancel_mono (jacSelfIso 𝒥).hom, pow_comp_jacSelfIso]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact h₁
  obtain ⟨P, hP⟩ : ∃ P : SAV.spec k R ⟶ cover 𝒥 z N,
      P ≫ toJac 𝒥 z N = w ≫ (jacSelfIso 𝒥).inv :=
    ⟨CategoryTheory.Limits.pullback.lift x (w ≫ (jacSelfIso 𝒥).inv) h₂,
      CategoryTheory.Limits.pullback.lift_snd x (w ≫ (jacSelfIso 𝒥).inv) h₂⟩
  refine ⟨P, ?_⟩
  change Additive.ofMul (P ≫ toJac 𝒥 z N ≫ (jacSelfIso 𝒥).hom) = Additive.ofMul w
  rw [← Category.assoc, hP, Category.assoc, Iso.inv_hom_id, Category.comp_id]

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

variable (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [Algebra ℚ_[p] k]
  [FiniteDimensional ℚ_[p] k] [Algebra k ℂ_[p]] [IsScalarTower ℚ_[p] k ℂ_[p]]
  {X : SmoothProjCurve k} (𝒥 : X.AbelJacobiSystem) (z : X.Point k)

/-- If the reduction of an `L`-point lies on the Abel image after extension to `ℂ_p`,
then it agrees with the reduction of an Abel image over `L` (draft §4, l.229–234). -/
theorem exists_congruent_abel_image (hg : 2 ≤ (ofTC 𝒥.J).dimNat)
    (𝒢 : GoodModels 𝒥 z (placeSubring p (algebraMap k ℂ_[p])))
    (L : IntermediateField k ℂ_[p]) (hL : FiniteDimensional k L) (n : ℕ)
    (v : (ofTC 𝒥.J).Point L) (w : (ofTC 𝒥.J).Point ℂ_[p])
    (hw : ∃ x : SAV.spec k ℂ_[p] ⟶ X.baseChange k,
      Additive.ofMul (x ≫ abelEmbedding 𝒥 z ≫ (jacSelfIso 𝒥).hom) = w)
    (h : 𝒢.jac.reductionMod (comap_padicComplexInt p)
        (Ideal.span {(p : PadicComplexInt p) ^ (n + 1)}) w =
      𝒢.jac.reductionMod (comap_padicComplexInt p)
        (Ideal.span {(p : PadicComplexInt p) ^ (n + 1)}) ((ofTC 𝒥.J).map L.val v)) :
    ∃ x : SAV.spec k L ⟶ X.baseChange k,
      𝒢.jac.reductionMod (comap_padicComplexInt p)
          (Ideal.span {(p : PadicComplexInt p) ^ (n + 1)})
          ((ofTC 𝒥.J).map L.val (Additive.ofMul (x ≫ abelEmbedding 𝒥 z ≫ (jacSelfIso 𝒥).hom))) =
        𝒢.jac.reductionMod (comap_padicComplexInt p)
          (Ideal.span {(p : PadicComplexInt p) ^ (n + 1)}) ((ofTC 𝒥.J).map L.val v) := by
  let I := Ideal.span {(p : intSubring p L) ^ (n + 1)}
  let J := Ideal.span {(p : PadicComplexInt p) ^ (n + 1)}
  let j := intSubringReduction p L n
  have hc : IsClosed (L : Set ℂ_[p]) := by
    let V : Submodule ℚ_[p] ℂ_[p] := L.toSubalgebra.toSubmodule.restrictScalars ℚ_[p]
    let : FiniteDimensional ℚ_[p] L := Module.Finite.trans (R := ℚ_[p]) (A := k) (M := L)
    let : FiniteDimensional ℚ_[p] V := inferInstanceAs (FiniteDimensional ℚ_[p] L)
    exact V.closed_of_finiteDimensional
  have hj : RingHom.ker j = I := ker_intSubringReduction p L n
  let : IsAdicComplete I (intSubring p L) := isAdicComplete_intSubring p L hc n
  let : IsLocalRing (PadicComplexInt p ⧸ J) :=
    isLocalRing_padicComplexInt_mod p (natCast_mem_maximalIdeal p) n
  let : Nontrivial (intSubring p L ⧸ I) :=
    Ideal.Quotient.nontrivial_iff.mpr (hj ▸ RingHom.ker_ne_top j)
  let : IsLocalRing (intSubring p L ⧸ I) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  let : IsClosedImmersion 𝒢.abel.left := GoodModels.isClosedImmersion_abel 𝒥 z hg 𝒢
  have hV : (intSubring p L).comap (algebraMap k L) =
      placeSubring p (algebraMap k ℂ_[p]) := rfl
  let e := (𝒢.jac.genericPoint (Ω := L))
  let a (u : (ofTC 𝒥.J).Point L) :=
    Additive.toMul ((𝒢.jac.integralPointEquiv hV).symm (e u))
  have hr (u : (ofTC 𝒥.J).Point L) :
      (Additive.toMul (𝒢.jac.reductionMod (comap_padicComplexInt p) J
        ((ofTC 𝒥.J).map L.val u))).left = Spec.map (CommRingCat.ofHom j) ≫ (a u).left :=
    𝒢.jac.reductionMod_map_extension hV (comap_padicComplexInt p) L.val
      (intSubringToPadicComplexInt p L) (fun _ ↦ rfl) J u
  obtain ⟨t, ht⟩ :=
    (exists_abelEmbedding_eq_iff_exists_integral_abel 𝒢 (comap_padicComplexInt p) w).mp hw
  have ht' : (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) ≫ t.left) ≫ 𝒢.abel.left =
      Spec.map (CommRingCat.ofHom j) ≫ (a v).left := by
    rw [Category.assoc, ← Over.comp_left, ht, ← hr, ← h]
    rfl
  obtain ⟨t', ht'⟩ := exists_congr_of_smooth_closedImmersion
    (integralMap hV) j I hj 𝒢.abel (a v) _ ht'
  let v' := (𝒢.jac.integralPointEquiv hV) (Additive.ofMul (t' ≫ 𝒢.abel))
  obtain ⟨u', hu'⟩ := 𝒢.jac.bijective_genericPoint.surjective v'
  have hu : t' ≫ 𝒢.abel = a u' := by
    unfold a e
    rw [hu']
    exact congrArg Additive.toMul ((𝒢.jac.integralPointEquiv hV).symm_apply_apply
      (Additive.ofMul (t' ≫ 𝒢.abel))).symm
  obtain ⟨x, hx⟩ :=
    (exists_abelEmbedding_eq_iff_exists_integral_abel 𝒢 hV u').mpr ⟨t', hu⟩
  refine ⟨x, ?_⟩
  rw [hx]
  apply Additive.toMul.injective
  apply Over.OverMorphism.ext
  rw [hr, hr, ← hu, Over.comp_left]
  exact ht'

end SectionConjecture.SplitLocal
