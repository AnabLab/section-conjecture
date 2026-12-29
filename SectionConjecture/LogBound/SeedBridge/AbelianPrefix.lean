import SectionConjecture.LogBound.SeedBridge.MarkedLevel
import SectionConjecture.LogBound.CurveAnchor.ChartAnchors
import SectionConjecture.LogBound.TorusCharts.JointDesk

/-!
# The abelian data of the prefix on the Kummer chart

For #2120 and #3672 (piece IV of the prefix input). Trperiod 1092–1157, trmark 95–119.
Fix the actual scalar open `U` and the generic field `K`, embedded in `ℂ` compatibly with
`k`. Over one charted base, with the Kummer opens taken before the plane fibre, we
construct every input of `marked_sector_tests` that does not involve the spread:

* the number field of constants, containing `Complex.I` and a prescribed lower bound;
* the chart `S`, with the torus coordinates `y` as étale coordinates over the constants and
  over `ℚ`, no coordinate equal to `1`, and a prescribed finite family of functions of `U`
  on the chart (for the later spread; units are made by principal shrinking);
* the descended abelian variety, its universal vector extension and the section `Z` over the
  chart, a Betti basis, a continuous logarithm `L` and the adapted panel `Standard`;
* the generic desk with its bijective pass, the comparison with the generic point of `U`, and
  the flag data `t` over the generic desk with its jet comparison to `U.flagData`;
* continuous logarithms of the coordinates and the Kummer anchors at the identity pass.

The chart is read in `K` by an injective map that sends the coordinates to `U.coords K`;
the generic desk reads the chart through the same map. The data are bundled in the
structure `AbelianPrefix`; they pull back along every étale map of charts over the same
constants, also when the generic field grows (`AbelianPrefix.pull`, for the branch covers of
the plane pieces and the final common shrink), and the anchors are taken last
(`AbelianPrefix.anchors`).
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedBridge

open OAI.AlgebraicGeometry.ZilberPink Availability Period Nonstandard
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems
open AlgebraicGeometry Cell Module PlaneAnchor
open FlagGeneration FlagRealization Jacobi.PeriodGeneration KummerPanel
open FlagInterpolation GeometricDetection SeedEstimates.CircleSeed.GeometricTree
open Ordinary SeedCategory
open CategoryTheory Matrix MvPolynomial AGp SAV GeometricFamilies
open PeriodFlags TorusCharts Vertical AbelianPanel

variable [Tangent.Current]
variable {k K : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
    {Gav : AbVar k} {n : ℕ} {V : Universal Gav n} (U : ScalarOpen V.family)
    [Field K] [CharZero K] [Algebra k K] [Algebra K ℂ] [Algebra k ℂ] [IsScalarTower k K ℂ]
    [Algebra (MvPolynomial (Fin n) U.C.R) K] [IsScalarTower k (MvPolynomial (Fin n) U.C.R) K]
    [Algebra.IsAlgebraic (MvPolynomial (Fin n) U.C.R) K]

local notation "h₀" => n + AGp.dim (model Gav)

section Charted

attribute [local instance] MvPolynomial.algebraMvPolynomial

omit [Tangent.Current] in
/-- Coordinates that are étale over `ℚ` are étale over every number field of constants
(cancellation of the étale map `ℚ[X] → E[X]`). -/
theorem charted_of_rat {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {A : Type}
    [CommRing A] [Algebra E A] [Algebra ℚ A] [IsScalarTower ℚ E A] {ι : Type} (z : ι → A)
    (h : Jacobi.Charted ℚ z) : Jacobi.Charted E z := by
  classical
  let := (MvPolynomial.aeval (R := ℚ) z).toRingHom.toAlgebra
  let := (MvPolynomial.aeval (R := E) z).toRingHom.toAlgebra
  have he : Algebra.Etale ℚ E := ⟨Algebra.FormallyEtale.of_isSeparable _ _,
    Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩
  have hpoly : (algebraMap (MvPolynomial ι ℚ) (MvPolynomial ι E)).Etale :=
    RingHom.Etale.isStableUnderBaseChange ℚ E (MvPolynomial ι ℚ) (MvPolynomial ι E)
      (RingHom.etale_algebraMap.mpr he)
  have : Algebra.Etale (MvPolynomial ι ℚ) (MvPolynomial ι E) :=
    RingHom.etale_algebraMap.mp hpoly
  have : Algebra.Etale (MvPolynomial ι ℚ) A := h
  have : IsScalarTower (MvPolynomial ι ℚ) (MvPolynomial ι E) A :=
    IsScalarTower.of_algebraMap_eq fun q => by
      change MvPolynomial.aeval z q = MvPolynomial.aeval z (algebraMap _ _ q)
      rw [MvPolynomial.algebraMap_def, MvPolynomial.aeval_map_algebraMap]
  exact Algebra.Etale.of_restrictScalars (MvPolynomial ι ℚ) (MvPolynomial ι E) A

end Charted

/-- **The abelian data of the prefix on one chart** (piece IV of the prefix input). The torus
coordinates `y` of `S`, read in `K` by the injective `ι` as `U.coords K`, are étale coordinates
over the constants and over `ℚ`, and none of them is `1`. The descended abelian variety `G`,
its universal extension `Ev`, the descent `ι₀` of the constants and the base changes `cartG`
of the model and `cart` of the universal extension of `U` are fixed over the constants
(the parameters; JointDesk lines 57–63), so they stay along pullbacks. Over `S.H` there are
the section `Z` of `Ev`, a Betti basis `a`, a logarithm `L` of `Z` and the adapted panel `A`;
the generic desk `D₀` reads `S` through `ι`, `Z` is the generic point of `U` at its mark, and
`t` is the flag data on it with the jet comparison `orig` to the flag data of `U` in the
descended Lie basis. These are the inputs of `marked_sector_tests` on lines 46–64 at
`H := S.H`, with `α := RingEquiv.refl _` and
`φ := aeval y`. Trperiod 1092–1157, trmark 95–119. -/
structure AbelianPrefix (hh : U.h ≠ 0)
    (hinj : Function.Injective (algebraMap (MvPolynomial (Fin n) U.C.R) K))
    {E₀ : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E₀] (S : Jacobi.AffineChart E₀)
    (G : AGp (Sp S.H.E)) (Ev : G.VecExt) (ι₀ : Sp k ⟶ Sp S.H.E) (cartG : Cart ι₀ (model Gav) G)
    (cart : Cart ι₀ V.E.total Ev.total) where
  /-- The torus coordinates on the chart. -/
  y : Fin h₀ → S.Aˣ
  /-- The chart read in the generic field. -/
  ι : S.A →+* K
  /-- The reading is injective. -/
  inj : Function.Injective ι
  /-- The coordinates are read as the torus coordinates of `U`. -/
  coord : ∀ j, ι (y j) = U.coords K j
  /-- No coordinate is `1`. -/
  ne_one : ∀ j, y j ≠ 1
  /-- The coordinates are étale over the constants. -/
  charted : Jacobi.Charted E₀ (fun j => (y j : S.A))
  /-- The coordinates are étale over `ℚ`. -/
  charted_rat : Jacobi.Charted ℚ (fun j => (y j : S.A))
  /-- The descended group is an abelian variety. -/
  abVar : G.AbVar
  /-- The extension is universal. -/
  universal : Ev.Universal
  /-- The section over the chart. -/
  Z : Ev.total.pt (Sp.pt (algebraMap S.H.E S.H.A))
  /-- A continuous logarithm of the section. -/
  L : C(S.H.Mark, Ev.total.Lie (base S.H))
  /-- The Betti basis. -/
  a : Basis (Fin h₀) ℚ ((single G.alg).HB (base S.H) ℚ 1)
  /-- The adapted abelian panel. -/
  A : Standard Ev Z a L
  /-- `L` is a logarithm of the section at every marking. -/
  hL : ∀ v, Ev.total.exp (base S.H) (L v) = atMark Ev.total Z v
  /-- The descent of the constants respects the complex points. -/
  e : ι₀.pt (Sp.pt (algebraMap k ℂ)) = Sp.pt (algebraMap S.H.E ℂ)
  /-- The two base changes are compatible with the projections of the extensions. -/
  comm : cart.Comm cartG V.E.p Ev.p
  /-- The field of the generic desk. -/
  F₀ : IntermediateField ℚ ℂ
  /-- The generic desk. -/
  D₀ : Desk F₀
  /-- Its pass to the chart. -/
  p₀ : Pass D₀ S.H
  /-- The pass is bijective. -/
  bij : Function.Bijective p₀.ψ
  /-- The field of the desk is the fraction field of its ring. -/
  frac : letI := D₀.val.toAlgebra; IsFractionRing D₀.A F₀
  /-- At the mark of the generic desk the section is the generic point of `U`. -/
  hgen : atMark Ev.total Z (p₀.lift D₀.zero) =
    cart.pt e (V.E.total.map (algebraMap K ℂ)
      (by simp [IsScalarTower.algebraMap_eq k K ℂ]) (U.generic K))
  /-- The flag data on the generic desk. -/
  t : FlagData F₀ h₀
  /-- The generic desk read in the generic field. -/
  σ : F₀ →+* K
  /-- The jet comparison with the flag data of `U` in the descended Lie basis. -/
  orig : JetOver σ t (U.flagData hh hinj (cart.liftBasis A.b))
  /-- The reading of the desk is compatible with the embeddings into `ℂ`. -/
  hσ : ∀ w : F₀, algebraMap K ℂ (σ w) = w.val
  /-- The generic desk reads the chart through `ι`. -/
  read : ∀ r, σ (D₀.val (p₀.ψ r)) = ι r
  /-- The coordinates of the flag data are those of the chart. -/
  ht : ∀ j, t.y j = D₀.val (p₀.ψ (y j))


variable {hh : U.h ≠ 0} {hinj : Function.Injective (algebraMap (MvPolynomial (Fin n) U.C.R) K)}
    {E₀ : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E₀] {S : Jacobi.AffineChart E₀}
    {G : AGp (Sp S.H.E)} {Ev : G.VecExt} {ι₀ : Sp k ⟶ Sp S.H.E} {cartG : Cart ι₀ (model Gav) G}
    {cart : Cart ι₀ V.E.total Ev.total}

omit [Tangent.Current] in
/-- The structure point of a chart moves along every map of charts over the same constants. -/
theorem chart_pt_map {S' : Jacobi.AffineChart E₀} (c : MarkedSystems.Hom S'.H S.H) :
    (Sp.pt (algebraMap E₀ S.A)).map c.ψ = Sp.pt (algebraMap E₀ S'.A) := by
  have hc₀ (r : E₀) : c.ψ (algebraMap E₀ S.A r) = algebraMap E₀ S'.A r :=
    (c.comm r).trans (congrArg _ (Subtype.ext rfl))
  rw [Sp.pt_map]
  congr 1
  exact RingHom.ext hc₀

omit [Tangent.Current] [CharZero k] [Algebra.IsAlgebraic ℚ k] [CharZero K] [Algebra K ℂ]
  [Algebra k ℂ] [IsScalarTower k K ℂ] [Algebra.IsAlgebraic (MvPolynomial (Fin n) U.C.R) K] in
/-- The generic point of `U` moves along every map of generic fields over the functions of
`U`. -/
private theorem generic_change {K' : Type} [Field K'] [Algebra k K']
    [Algebra (MvPolynomial (Fin n) U.C.R) K'] [IsScalarTower k (MvPolynomial (Fin n) U.C.R) K']
    (f : K →ₐ[k] K')
    (hf : ∀ r, f (algebraMap (MvPolynomial (Fin n) U.C.R) K r) =
      algebraMap (MvPolynomial (Fin n) U.C.R) K' r) :
    U.generic K' = V.family.map f (U.generic K) := by
  have e : U.chartHom K' = f.comp (U.chartHom K) := AlgHom.ext fun r => (hf _).symm
  unfold ScalarOpen.generic
  rw [map_add, V.family.comp, V.family.vector, ← e]
  congr 2
  funext i
  exact (hf _).symm

variable {U}

omit [Tangent.Current] in
/-- **Pulling the prefix back along an étale map of charts.** Let `c` be an étale map from a
chart `S'` over the same constants to `S`, and let `S'` be read injectively in a field `K'`
over `K` (with the same structure over the functions of `U` and over `ℂ`) compatibly with the
reading of `S` in `K`. Then the abelian data of the prefix pull back to `S'`, with the
coordinates `c.ψ ∘ y` and the reading `ι'`: the descended abelian variety, its universal
extension and the descent of the constants stay; the section, the generic desk and the flag
data are those of `S'` (trperiod 1092–1157, trmark 95–119, applied to `S'`). -/
theorem AbelianPrefix.pull (P : AbelianPrefix U hh hinj S G Ev ι₀ cartG cart)
    {S' : Jacobi.AffineChart E₀}
    (c : MarkedSystems.Hom S'.H S.H) (hc : c.ψ.Etale)
    {K' : Type} [Field K'] [CharZero K'] [Algebra k K'] [Algebra K' ℂ] [IsScalarTower k K' ℂ]
    [Algebra (MvPolynomial (Fin n) U.C.R) K'] [IsScalarTower k (MvPolynomial (Fin n) U.C.R) K']
    [Algebra.IsAlgebraic (MvPolynomial (Fin n) U.C.R) K'] [Algebra K K']
    [IsScalarTower (MvPolynomial (Fin n) U.C.R) K K'] [IsScalarTower K K' ℂ]
    (hinj' : Function.Injective (algebraMap (MvPolynomial (Fin n) U.C.R) K'))
    (ι' : S'.A →+* K') (inj' : Function.Injective ι')
    (comm : ∀ r, ι' (c.ψ r) = algebraMap K K' (P.ι r)) :
    ∃ P' : AbelianPrefix (K := K') U hh hinj' S' G Ev ι₀ cartG cart,
      (∀ j, (P'.y j : S'.A) = c.ψ (P.y j)) ∧ P'.ι = ι' ∧
        P'.Z = Ev.total.map c.ψ (chart_pt_map c) P.Z := by
  classical
  let R₀ := MvPolynomial (Fin n) U.C.R
  have hf (r : R₀) : algebraMap K K' (algebraMap R₀ K r) = algebraMap R₀ K' r :=
    (IsScalarTower.algebraMap_apply R₀ K K' r).symm
  let f : K →ₐ[k] K' :=
    { algebraMap K K' with
      commutes' := fun r => by
        change algebraMap K K' (algebraMap k K r) = algebraMap k K' r
        rw [IsScalarTower.algebraMap_apply k R₀ K, hf,
          ← IsScalarTower.algebraMap_apply k R₀ K'] }
  -- the chart map over the constants
  have hc₀ (r : E₀) : c.ψ (algebraMap E₀ S.A r) = algebraMap E₀ S'.A r :=
    (c.comm r).trans (congrArg _ (Subtype.ext rfl))
  let cE : S.A →ₐ[E₀] S'.A := { c.ψ with commutes' := hc₀ }
  let y' : Fin h₀ → S'.Aˣ := fun j => Units.map c.ψ.toMonoidHom (P.y j)
  have hy' (j : Fin h₀) : (y' j : S'.A) = c.ψ (P.y j) := rfl
  have charted : Jacobi.Charted E₀ (fun j => (y' j : S'.A)) := by
    have e : (MvPolynomial.aeval (R := E₀) fun j => (y' j : S'.A)) =
        cE.comp (MvPolynomial.aeval fun j => (P.y j : S.A)) :=
      MvPolynomial.algHom_ext fun j => by simp [cE, y']
    unfold Jacobi.Charted
    rw [e]
    exact RingHom.Etale.stableUnderComposition _ _ P.charted hc
  have charted_rat : Jacobi.Charted ℚ (fun j => (y' j : S'.A)) := by
    have e : (MvPolynomial.aeval (R := ℚ) fun j => (y' j : S'.A)) =
        c.ψ.toRatAlgHom.comp (MvPolynomial.aeval fun j => (P.y j : S.A)) :=
      MvPolynomial.algHom_ext fun j => by simp [y']
    unfold Jacobi.Charted
    rw [e]
    exact RingHom.Etale.stableUnderComposition _ _ P.charted_rat hc
  -- the section over the new chart
  let Z' := Ev.total.map c.ψ (chart_pt_map c) P.Z
  -- the generic desk of the new chart
  have eval₀ :
      (algebraMap P.F₀ ℂ).comp (P.D₀.val.comp P.p₀.ψ) = S.H.eval (P.p₀.lift P.D₀.zero) := by
    rw [P.p₀.eval_lift, ← P.D₀.embed_comp]
    rfl
  have read₀ (r : S.A) : algebraMap K ℂ (P.ι r) = S.H.eval (P.p₀.lift P.D₀.zero) r := by
    rw [← P.read, P.hσ, ← eval₀]
    rfl
  have he (a : E₀) : algebraMap K' ℂ (ι' (algebraMap E₀ S'.A a)) = a.val := by
    rw [← hc₀, comm, ← IsScalarTower.algebraMap_apply, read₀]
    exact (S.H.loc _).commutes' a
  obtain ⟨F₀', D₀', σ', p₀', bij', frac', read', hσ'⟩ :=
    generic_desk S'.H ι' inj' (algebraMap K' ℂ) he
  have eval₁ : (algebraMap F₀' ℂ).comp (D₀'.val.comp p₀'.ψ) = S'.H.eval (p₀'.lift D₀'.zero) := by
    rw [p₀'.eval_lift, ← D₀'.embed_comp]
    rfl
  have read₁ (r : S'.A) : algebraMap K' ℂ (ι' r) = S'.H.eval (p₀'.lift D₀'.zero) r := by
    rw [← read', hσ', ← eval₁]
    rfl
  have marks : (S'.H.eval (p₀'.lift D₀'.zero)).comp c.ψ = S.H.eval (P.p₀.lift P.D₀.zero) := by
    ext r
    rw [RingHom.comp_apply, ← read₁, comm, ← IsScalarTower.algebraMap_apply, read₀]
  have step : atMark (H := S'.H) Ev.total Z' (p₀'.lift D₀'.zero) =
      atMark (H := S.H) Ev.total P.Z (P.p₀.lift P.D₀.zero) := by
    unfold atMark
    refine Subtype.ext ((P.Z.val.map_map c.ψ (S'.H.eval (p₀'.lift D₀'.zero))).trans ?_)
    rw [marks]
    rfl
  have hgen : atMark (H := S'.H) Ev.total Z' (p₀'.lift D₀'.zero) =
      cart.pt P.e (V.E.total.map (algebraMap K' ℂ)
        (by simp [IsScalarTower.algebraMap_eq k K' ℂ]) (U.generic K')) := by
    rw [step, P.hgen]
    congr 1
    rw [generic_change U f hf]
    refine ((AGp.map_map (G := V.E.total) f.toRingHom _ (algebraMap K' ℂ) _
      (U.generic K)).trans ?_).symm
    exact DFunLike.congr_fun (AGp.map_congr
      (RingHom.ext fun x => (IsScalarTower.algebraMap_apply K K' ℂ x).symm)) _
  -- the logarithm and the adapted panel
  obtain ⟨⟨c₀, hc₀'⟩, hlog⟩ := marked_standard (H := S'.H) P.abVar P.universal Z' P.a
  obtain ⟨L', -, hL', ⟨A'⟩⟩ := hlog c₀ hc₀'
  -- the flag data on the new desk
  let Y'' : Fin h₀ → F₀' := fun j => D₀'.val (p₀'.ψ (y' j))
  have coord (j : Fin h₀) : ι' (y' j) = U.coords K' j := by
    rw [hy', comm, P.coord]
    exact hf _
  have coordσ (j : Fin h₀) : σ' (Y'' j) = U.coords K' j := (read' _).trans (coord j)
  have ind : AlgebraicIndependent ℚ Y'' := by
    apply AlgebraicIndependent.of_comp σ'.toRatAlgHom
    rw [show σ'.toRatAlgHom ∘ Y'' = U.coords K' from funext coordσ]
    exact U.coords_independent hh hinj'
  have rig (d : Derivation ℚ F₀' F₀') (hd : ∀ j, d (Y'' j) = 0) : d = 0 := by
    have hz (a : D₀'.A) : d (D₀'.val a) = 0 := by
      obtain ⟨r, rfl⟩ := bij'.2 a
      refine deriv_eq_zero_of_etale charted_rat (D₀'.val.comp p₀'.ψ) d (fun x => ?_) r
      let := ((D₀'.val.comp p₀'.ψ).comp
        (MvPolynomial.aeval (R := ℚ) fun j => (y' j : S'.A)).toRingHom).toAlgebra
      have : IsScalarTower ℚ (MvPolynomial (Fin h₀) ℚ) F₀' :=
        .of_algebraMap_eq' (RingHom.ext_rat _ _)
      exact MvPolynomial.derivation_eq_zero_of_forall_mem_vars
        (D := d.compAlgebraMap (MvPolynomial (Fin h₀) ℚ)) (f := x) fun j _ => by
          have e : algebraMap (MvPolynomial (Fin h₀) ℚ) F₀' (X j) = Y'' j := by
            change D₀'.val (p₀'.ψ (MvPolynomial.aeval (fun j => (y' j : S'.A)) (X j))) = _
            rw [MvPolynomial.aeval_X]
          change d (algebraMap (MvPolynomial (Fin h₀) ℚ) F₀' (X j)) = 0
          rw [e]
          exact hd j
    let := D₀'.val.toAlgebra
    have : IsFractionRing D₀'.A F₀' := frac'
    exact Derivation.eq_zero_of_isLocalization (nonZeroDivisors D₀'.A) F₀' d hz
  let T := FlagData.ofCoordinates Y'' ind rig 0
  obtain ⟨t', ht', orig'⟩ :=
    A'.scalar_jets U hL' D₀' p₀' cart P.e hgen hh hinj' T σ' coordσ hσ'
  have ne_one (j : Fin h₀) : y' j ≠ 1 := by
    intro h
    apply P.ne_one j
    apply Units.ext
    apply P.inj
    apply (algebraMap K K').injective
    rw [← comm, ← hy', h]
    simp
  exact ⟨⟨y', ι', inj', coord, ne_one, charted, charted_rat, P.abVar, P.universal,
    Z', L', P.a, A', hL', P.e, P.comm, F₀', D₀', p₀', bij', frac', hgen, t', σ', orig',
    hσ', read', fun j => congrFun ht' j⟩, fun j => rfl, rfl, rfl⟩

omit [Tangent.Current] in
/-- **Principal shrinking of the prefix.** The abelian data of the prefix restrict to every
principal open of the chart, with the same coordinates and the same reading in `K`. This is
the final common shrink of the later prefix pieces, taken before the Kummer anchors; it is
the case `K' := K` of `AbelianPrefix.pull`. -/
theorem AbelianPrefix.away (P : AbelianPrefix U hh hinj S G Ev ι₀ cartG cart) {f : S.A}
    (W : Jacobi.AffineChart.Away S f) :
    ∃ P' : AbelianPrefix U hh hinj W.U G Ev ι₀ cartG cart,
      (∀ j, (P'.y j : W.U.A) = W.loc.ψ (P.y j)) ∧ (∀ r, P'.ι (W.loc.ψ r) = P.ι r) ∧
        P'.Z = Ev.total.map W.loc.ψ (chart_pt_map W.loc) P.Z := by
  classical
  let := W.loc.ψ.toAlgebra
  have hloc : IsLocalization.Away f W.U.A := W.inlet.away
  have hc : W.loc.ψ.Etale := Algebra.Etale.of_isLocalizationAway f
  have hf : IsUnit (P.ι f) := by
    refine isUnit_iff_ne_zero.mpr fun h0 => ?_
    have hf0 : f = 0 := P.inj (h0.trans (map_zero _).symm)
    have hu : IsUnit (W.loc.ψ f) := IsLocalization.Away.algebraMap_isUnit f
    rw [(congrArg W.loc.ψ hf0).trans (map_zero _)] at hu
    exact not_isUnit_zero hu
  let ι' : W.U.A →+* K := IsLocalization.Away.lift f hf
  have comm (r : S.A) : ι' (W.loc.ψ r) = algebraMap K K (P.ι r) :=
    IsLocalization.Away.lift_eq f hf r
  have inj' : Function.Injective ι' := by
    unfold ι' IsLocalization.Away.lift
    rw [IsLocalization.lift_injective_iff]
    intro x y
    constructor
    · intro h
      have e := congrArg ι' h
      rwa [IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq] at e
    · intro h
      rw [P.inj h]
  obtain ⟨P', hy, hι, hZ⟩ := P.pull W.loc hc (K' := K) hinj ι' inj' comm
  refine ⟨P', hy, fun r => ?_, hZ⟩
  rw [hι]
  simpa using comm r

omit [Tangent.Current] in
/-- **The first chart of the prefix.** For a point `o` of `U` there are a number field `F₂`
and a model `Y₂` over it of the abelian variety, with its vector extension `E₂`, such that the
following holds. For every number field `F₁` and every finite family `cs` of regular functions
on `U` there are a number field `E₀ ⊇ F₁` containing `Complex.I`, an affine chart `S` over it
and the abelian data of the prefix on `S`, with every function of `cs` a function on `S` and
every function on `S` rational on `U`. The model `G` on `S` is the base change of `Y₂`: the carts
of `G` and `Ev` factor through carts `c` and `cE` to `Y₂` and `E₂` over `F₂ ≤ E₀`.

So `Y₂` is fixed before `F₁` and `cs`, which may depend on it (trperiod 1145–1155, trmark
95–107). The family is fixed on `U` before the chart is chosen, so `E₀` contains the constants
it needs (`TorusCharts.ScalarOpen.joint_desk`). Functions that must become units are inverted
afterwards by `AbelianPrefix.away`; later charts keep the coordinates `y` by pullback
(`AbelianPrefix.pull`, `AbelianPrefix.away`, `AbelianPrefix.cover`) and the abelian data by
type. Trperiod 1092–1157, trmark 95–119. -/
theorem exists_abelianPrefix [IsAlgClosed k] {T : V.family.B k} (o : U.At T) (hh : U.h ≠ 0)
    (hinj : Function.Injective (algebraMap (MvPolynomial (Fin n) U.C.R) K)) (hp : 0 < h₀) :
    ∃ (F₂ : IntermediateField ℚ ℂ) (_ : NumberField F₂) (u₂ : Sp k ⟶ Sp F₂)
      (Y₂ : AGp (Sp F₂)) (E₂ : Y₂.VecExt) (a₂ : Cart u₂ (model Gav) Y₂)
      (b₂ : Cart u₂ V.E.total E₂.total),
      u₂.pt (Vertical.base k ℂ) = Vertical.base F₂ ℂ ∧ Y₂.AbVar ∧
      ∀ (F₁ : IntermediateField ℚ ℂ) [FiniteDimensional ℚ F₁]
        (cs : Finset (Localization.Away U.h)),
      ∃ (E₀ : IntermediateField ℚ ℂ) (_ : FiniteDimensional ℚ E₀) (S : Jacobi.AffineChart E₀)
        (G : AGp (Sp S.H.E)) (Ev : G.VecExt) (ι₀ : Sp k ⟶ Sp S.H.E)
        (cartG : Cart ι₀ (model Gav) G) (cart : Cart ι₀ V.E.total Ev.total)
        (P : AbelianPrefix U hh hinj S G Ev ι₀ cartG cart),
        F₁ ≤ E₀ ∧ Complex.I ∈ E₀ ∧ (∀ c ∈ cs, ∃ v : S.A, P.ι v = U.toField hh hinj c) ∧
        (∀ v : S.A, ∃ b : Localization.Away U.h, P.ι v = U.toField hh hinj b) ∧
        ∃ (h : F₂ ≤ S.H.E) (c : Cart (Sp.map (IntermediateField.inclusion h).toRingHom) G Y₂)
          (cE : Cart (Sp.map (IntermediateField.inclusion h).toRingHom) Ev.total E₂.total),
          cartG.alg.hom ≫ c.alg.hom = a₂.alg.hom ∧ cart.alg.hom ≫ cE.alg.hom = b₂.alg.hom := by
  classical
  let R₀ := MvPolynomial (Fin n) U.C.R
  -- the fraction field of the open, embedded compatibly into `K` and `ℂ`
  have := U.domain o
  let K₀ := FractionRing R₀
  have hR : Function.Injective ((algebraMap K ℂ).comp (algebraMap R₀ K)) :=
    (algebraMap K ℂ).injective.comp hinj
  let : Algebra K₀ ℂ := (IsFractionRing.lift (K := K₀) hR).toAlgebra
  let : Algebra K₀ K := (IsFractionRing.lift (K := K₀) hinj).toAlgebra
  have : CharZero K₀ := charZero_of_injective_algebraMap (algebraMap k K₀).injective
  have : IsScalarTower k K₀ ℂ := IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap k ℂ c = IsFractionRing.lift (K := K₀) hR (algebraMap k K₀ c)
    rw [IsScalarTower.algebraMap_apply k R₀ K₀, IsFractionRing.lift_algebraMap,
      RingHom.comp_apply, ← IsScalarTower.algebraMap_apply k R₀ K c,
      ← IsScalarTower.algebraMap_apply k K ℂ c]
  have : IsScalarTower R₀ K₀ K :=
    IsScalarTower.of_algebraMap_eq fun r => (IsFractionRing.lift_algebraMap (K := K₀) hinj r).symm
  have : IsScalarTower K₀ K ℂ := IsScalarTower.of_algebraMap_eq fun x => by
    have h := IsLocalization.ringHom_ext (nonZeroDivisors R₀)
      (j := IsFractionRing.lift (K := K₀) hR)
      (k := (algebraMap K ℂ).comp (IsFractionRing.lift (K := K₀) hinj))
      (RingHom.ext fun r => by
        simp only [RingHom.comp_apply, IsFractionRing.lift_algebraMap]
        exact (congrArg _ (IsFractionRing.lift_algebraMap (K := K₀) hinj r)).symm)
    exact RingHom.congr_fun h x
  have : Algebra.IsAlgebraic R₀ K₀ :=
    IsFractionRing.comap_isAlgebraic_iff.mpr (Algebra.IsAlgebraic.of_finite K₀ K₀)
  have hinj₀ : Function.Injective (algebraMap R₀ K₀) := IsFractionRing.injective R₀ K₀
  -- the model over a number field, fixed first
  obtain ⟨K₂, hK₂, u₂, Y₂, E₂, a₂, b₂, hu₂, hY₂, desk⟩ := U.joint_desk K₀ o hp
  refine ⟨K₂, hK₂, u₂, Y₂, E₂, a₂, b₂, hu₂, hY₂, fun F₁ _ cs => ?_⟩
  -- the constants and the joint chart
  have : NumberField F₁ := {}
  obtain ⟨F₀, hF₀, hF₁⟩ := AbelianPanel.retain_constants (algebraMap k ℂ) F₁
  have := hF₀
  obtain ⟨A, hA, H, e, hit, hE, -, y, hy, hi, ey, ay, -, F, D, σ, p, bij, frac, agree, val,
      u, Y, B, a, b, eu, Z, hY, hB, hcomm, hgen, hfix, ⟨α⟩, ⟨c₀, hc₀⟩, rest⟩ :=
    desk F₀ (cs : Set (Localization.Away U.h)) cs.finite_toSet
  obtain ⟨L, -, log, std, t, ht, orig⟩ := rest α c₀ hc₀
  let S : Jacobi.AffineChart H.E := { A := H.A, geometric := H.geometric, a := H.a }
  -- the coordinates
  have charted_rat : Jacobi.Charted ℚ (fun j => (y j : S.A)) := by
    have eq : (MvPolynomial.aeval (R := ℚ) fun j => (y j : S.A)).toRingHom =
        e.symm.toRingHom.comp A.chart := by
      apply MvPolynomial.ringHom_ext
      · intro r
        exact RingHom.congr_fun (Subsingleton.elim
          ((MvPolynomial.aeval (R := ℚ) fun j => (y j : S.A)).toRingHom.comp MvPolynomial.C)
          ((e.symm.toRingHom.comp A.chart).comp MvPolynomial.C)) r
      · intro j
        simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X,
          RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
        exact (e.symm_apply_eq.mpr (ey j).symm).symm
    unfold Jacobi.Charted
    rw [eq]
    exact RingHom.Etale.stableUnderComposition _ _ A.etale
      (RingHom.Etale.of_bijective e.symm.bijective)
  let ι₀ : S.A →+* K₀ := (U.toField hh hinj₀).comp (A.incl.comp e.toRingHom)
  have coord (j : Fin h₀) : ι₀ (y j) = U.coords K₀ j := by
    change U.toField hh hinj₀ (A.incl (e (y j))) = _
    rw [ay j, ScalarOpen.atCentre_unit, ScalarOpen.toField_algebraMap]
    rfl
  let P₀ : AbelianPrefix (K := K₀) U hh hinj₀ S Y B u a b :=
    ⟨y, ι₀, (U.toField_injective (E := K₀) hh).comp (A.inj.comp e.injective), coord, hy,
      charted_of_rat _ charted_rat, charted_rat, hY, hB, Z, L, α, std, log, eu, hcomm,
      F, D, p, bij, frac, hgen, t, σ, orig, val, agree, ht⟩
  -- the given generic field
  let cid : MarkedSystems.Hom S.H S.H := ⟨RingHom.id _, le_rfl, fun _ => rfl⟩
  obtain ⟨P, -, hPι, -⟩ := P₀.pull cid (RingHom.Etale.of_bijective Function.bijective_id)
    (K' := K) hinj ((algebraMap K₀ K).comp ι₀) ((algebraMap K₀ K).injective.comp P₀.inj)
    (fun _ => rfl)
  have field : (algebraMap K₀ K).comp (U.toField hh hinj₀) = U.toField hh hinj :=
    IsLocalization.ringHom_ext (Submonoid.powers U.h) (RingHom.ext fun r => by
      simp only [RingHom.comp_apply, ScalarOpen.toField_algebraMap]
      exact (IsScalarTower.algebraMap_apply R₀ K₀ K r).symm)
  refine ⟨H.E, inferInstance, S, Y, B, u, a, b, P, ?_, hi, fun c hc => ?_,
    fun v => ⟨A.incl (e v), ?_⟩, hfix⟩
  · rw [hE]
    exact hF₁.trans (IntermediateField.map_mono _ hA)
  · obtain ⟨r, hr⟩ := hit (Finset.mem_coe.mpr hc)
    refine ⟨e.symm r, ?_⟩
    rw [hPι, ← field]
    change algebraMap K₀ K (U.toField hh hinj₀ (A.incl (e (e.symm r)))) = _
    rw [RingEquiv.apply_symm_apply, hr]
    rfl
  · rw [hPι, ← field]
    rfl

/-- **The Kummer anchors of the prefix**, at the identity pass of the chart (the inputs of
`marked_sector_tests` on lines 72–75 at `S := H`, `p := Pass.id H`). The chart is charted
by the coordinates, so no shrinking is needed (`KummerPanel.chart_anchors`). -/
theorem AbelianPrefix.anchors (P : AbelianPrefix U hh hinj S G Ev ι₀ cartG cart)
    (hi : Complex.I ∈ E₀) :
    ∃ (z : Fin h₀ → C(S.H.Mark, ℂ)) (hz : ∀ j s, Complex.exp (z j s) = S.H.eval s (P.y j)),
      ∀ j, CurveDetection.Anchor ((kummerPanel (hz j)).pull (Pass.id S.H)) := by
  exact chart_anchors (H := S.H) P.y P.ne_one hi P.charted

/-- **The Kummer anchors of the prefix along a principal open.** Let `p : Pass J S.H` be the
inclusion of a principal open `J = D(r)` of the chart, with any mark of `J`, for instance the
generic mark of the prefix (`Pass.inlet_mark`). Then the logarithms of the coordinates `y` on
the chart have Kummer panels whose pullbacks along `p` have anchors (the inputs of
`marked_sector_tests` on lines 72–75 at `S := J`). The coordinates stay étale on `J`, so no
further shrinking is needed (`KummerPanel.pass_anchors`). Trperiod 1098–1102 and 1145–1155. -/
theorem AbelianPrefix.anchors_along (P : AbelianPrefix U hh hinj S G Ev ι₀ cartG cart)
    (hi : Complex.I ∈ E₀)
    {J : MarkedSystems.Hall} (p : Pass J S.H) {r : S.A} (hp : p.Inlet r) :
    ∃ (z : Fin h₀ → C(S.H.Mark, ℂ)) (hz : ∀ j s, Complex.exp (z j s) = S.H.eval s (P.y j)),
      ∀ j, CurveDetection.Anchor ((kummerPanel (hz j)).pull p) := by
  let := p.ψ.toAlgebra
  have hloc : IsLocalization.Away r J.A := hp.away
  have hinjp : Function.Injective p.ψ :=
    IsLocalization.injective (M := Submonoid.powers r) J.A
      (powers_le_nonZeroDivisors_of_noZeroDivisors hp.ne)
  have hc : p.ψ.Etale := Algebra.Etale.of_isLocalizationAway r
  have charted_rat : Jacobi.Charted ℚ (fun j => p.ψ (P.y j : S.A)) := by
    have e : (MvPolynomial.aeval (R := ℚ) fun j => p.ψ (P.y j : S.A)) =
        p.ψ.toRatAlgHom.comp (MvPolynomial.aeval fun j => (P.y j : S.A)) :=
      MvPolynomial.algHom_ext fun j => by simp
    unfold Jacobi.Charted
    rw [e]
    exact RingHom.Etale.stableUnderComposition _ _ P.charted_rat hc
  exact pass_anchors (H := S.H) P.y p
    (fun j h => P.ne_one j (Units.ext (hinjp (h.trans (map_one p.ψ).symm)))) hi
    (charted_of_rat _ charted_rat)

end SectionConjecture.LogBound.SeedBridge
