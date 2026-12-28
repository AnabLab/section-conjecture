import SectionConjecture.LogBound.SeedBridge.AbelianPrefix
import SectionConjecture.LogBound.TorusCharts.SpreadRoot
import SectionConjecture.LogBound.MarkedCharts.ChartHall
import Mathlib.RingTheory.Etale.StandardEtale

/-!
# A monogenic étale cover of the prefix chart

For #2120 (piece IV of the prefix input, for the branch splitting of piece I). Trperiod
1129–1153, trmark 95–119. Let `P` be the abelian data of the prefix on a chart `S`, whose
functions are rational on `U`. Let `x` be a primitive element of a finite extension of the
function field `k(U)`, with monic minimal polynomial `f₀` over the functions of `U`, and let
`f` be a polynomial on `S` reading as `f₀`, separable up to a function `g` with `g(x) ≠ 0`.
Then the standard étale algebra `S[T]_g/(f)` is again a chart over the same constants, the
abelian data pull back to it, read in a field `L` containing `x`, and `T` is read as `x`
(`AbelianPrefix.cover`). Every function on the cover is `p(T)/g(T)^m` with `p` a polynomial
on `S`.

The cover is geometrically integral: `k ⊗ S` maps injectively into the generic field, since it
is a domain integral over `S` (incomparability), so its image lies in `k(U)` and `f` stays the
minimal polynomial of `x` over it; then `k ⊗ S[T]_g/(f) = (k ⊗ S)[T]_g/(f)` embeds into `L`.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedBridge

open OAI.AlgebraicGeometry.ZilberPink Availability Period Nonstandard
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems
open AlgebraicGeometry Cell Module PlaneAnchor
open FlagGeneration FlagRealization Jacobi.PeriodGeneration KummerPanel
open CategoryTheory AGp SAV GeometricFamilies
open PeriodFlags TorusCharts Vertical AbelianPanel
open scoped Polynomial TensorProduct

/-- **Geometric integrality of a monogenic étale cover.** Let `A` be an algebra over a field `E`
with `A ⊗[E] k` a domain for an algebraic extension `k` of `E`, and let `A` embed into a field
`K₀` over `E` that also receives `k`. If the monic `f` of a standard étale pair `(f, g)` over `A`
becomes the minimal polynomial over `K₀` of an element `x` of an extension `L` with `g(x) ≠ 0`,
then `A[T]_g/(f) ⊗[E] k` is a domain: `A ⊗[E] k` embeds into `K₀`, being a domain integral
over `A` (incomparability), so `(A ⊗[E] k)[T]_g/(f)` embeds into `L` (trperiod 1129–1153). -/
theorem StandardEtalePair.isDomain_tensor_of_minpoly {E A k K₀ L : Type} [Field E] [CommRing A]
    [Algebra E A] [Field k] [Algebra E k] [Algebra.IsAlgebraic E k] [IsDomain (A ⊗[E] k)]
    [Field K₀] [Algebra E K₀] [Field L] [Algebra K₀ L] (Q : StandardEtalePair A)
    [Algebra E Q.Ring] [IsScalarTower E A Q.Ring]
    (fA : A →ₐ[E] K₀) (hfA : Function.Injective fA) (gk : k →ₐ[E] K₀) (x : L)
    (hmin : Q.f.map fA.toRingHom = minpoly K₀ x)
    (hg : Polynomial.aeval x (Q.g.map fA.toRingHom) ≠ 0) : IsDomain (Q.Ring ⊗[E] k) := by
  classical
  have : Nontrivial A := fA.toRingHom.domain_nontrivial
  let fD : A ⊗[E] k →ₐ[E] K₀ := Algebra.TensorProduct.lift fA gk fun _ _ => .all _ _
  let φD := algebraMap A (A ⊗[E] k)
  have fD_left : fD.toRingHom.comp φD = fA.toRingHom :=
    RingHom.ext fun a => by
      change fD (a ⊗ₜ 1) = fA a
      rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
  have fD_inj : Function.Injective fD := by
    have hker : RingHom.ker fD.toRingHom = ⊥ := by
      refine Ideal.eq_bot_of_under_eq_bot (R := A) ?_
      change (RingHom.ker fD.toRingHom).comap φD = ⊥
      rw [RingHom.comap_ker, fD_left]
      exact (RingHom.injective_iff_ker_eq_bot _).mp hfA
    exact (RingHom.injective_iff_ker_eq_bot fD.toRingHom).mpr hker
  let QD := Q.map φD
  have hmD : QD.f.map fD.toRingHom = minpoly K₀ x := by
    change (Q.f.map φD).map fD.toRingHom = _
    rw [Polynomial.map_map, fD_left]
    exact hmin
  obtain ⟨eD, eD_inj, -, -, eD_mk⟩ :=
    Spread.embed fD.toRingHom fD_inj (show QD.f.Monic from Q.monic_f.map φD) x hmD
  have : IsDomain (AdjoinRoot QD.f) := eD_inj.isDomain _
  have hgD : AdjoinRoot.mk QD.f QD.g ≠ 0 := by
    intro h0
    have h := congrArg eD h0
    rw [eD_mk, map_zero] at h
    change Polynomial.aeval x ((Q.g.map φD).map fD.toRingHom) = 0 at h
    rw [Polynomial.map_map, fD_left] at h
    exact hg h
  have : IsDomain (Localization.Away (AdjoinRoot.mk QD.f QD.g)) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hgD)
  have hQD : IsDomain QD.Ring := QD.equivAwayAdjoinRoot.toMulEquiv.isDomain _
  let Pr : StandardEtalePresentation A Q.Ring :=
    ⟨Q, Q.X, Q.hasMap_X, by simpa [StandardEtalePair.lift_X_left] using Function.bijective_id⟩
  have : IsDomain ((A ⊗[E] k) ⊗[A] Q.Ring) := by
    have : IsDomain (Pr.baseChange (T := A ⊗[E] k)).P.Ring := hQD
    exact (Pr.baseChange (T := A ⊗[E] k)).equivRing.toMulEquiv.isDomain _
  have : IsDomain (Q.Ring ⊗[A] (A ⊗[E] k)) :=
    (Algebra.TensorProduct.comm A Q.Ring (A ⊗[E] k)).toMulEquiv.isDomain _
  exact (Algebra.TensorProduct.cancelBaseChange E A A Q.Ring k).symm.toMulEquiv.isDomain _

variable [Tangent.Current]
variable {k K : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
    {Gav : AbVar k} {n : ℕ} {V : Universal Gav n} {U : ScalarOpen V.family}
    [Field K] [CharZero K] [Algebra k K] [Algebra K ℂ] [Algebra k ℂ] [IsScalarTower k K ℂ]
    [Algebra (MvPolynomial (Fin n) U.C.R) K] [IsScalarTower k (MvPolynomial (Fin n) U.C.R) K]
    [Algebra.IsAlgebraic (MvPolynomial (Fin n) U.C.R) K]
    {hh : U.h ≠ 0} {hinj : Function.Injective (algebraMap (MvPolynomial (Fin n) U.C.R) K)}
    {E₀ : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E₀] {S : Jacobi.AffineChart E₀}
    {G : AGp (Sp S.H.E)} {Ev : G.VecExt} {ι₀ : Sp k ⟶ Sp S.H.E} {cartG : Cart ι₀ (model Gav) G}
    {cart : Cart ι₀ V.E.total Ev.total}

local notation "h₀" => n + AGp.dim (model Gav)

omit [Tangent.Current] in
/-- The number field of constants embeds into `k` over `ℂ`. -/
private theorem constants_into [IsAlgClosed k] :
    ∃ j : E₀ →ₐ[ℚ] k, (algebraMap k ℂ).comp j.toRingHom = algebraMap E₀ ℂ := by
  have : NumberField E₀ := {}
  let g := (qbarEmbeddingEquiv k (algebraMap k ℂ)).toRatAlgHom
  have hg := Algebra.IsAlgebraic.algHom_bijective₂ g (IsAlgClosed.lift : qbar →ₐ[ℚ] k)
  let e := AlgEquiv.ofBijective g hg.1
  let j := e.symm.toAlgHom.comp (inclQbar E₀)
  exact ⟨j, RingHom.ext fun y =>
    congrArg (fun a : qbar => (a : ℂ)) (e.apply_symm_apply (inclQbar E₀ y))⟩

omit [Tangent.Current] [CharZero k] [Algebra.IsAlgebraic ℚ k] [CharZero K] [Algebra k K]
  [Algebra K ℂ] [Algebra k ℂ] [IsScalarTower k K ℂ] [IsScalarTower k (MvPolynomial (Fin n) U.C.R) K]
  [Algebra.IsAlgebraic (MvPolynomial (Fin n) U.C.R) K] in
/-- The reading of the functions of `U` in a field over them is injective. -/
private theorem toField_injective' : Function.Injective (U.toField hh hinj) := by
  rw [IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers U.h)]
  intro a b
  constructor
  · exact congrArg _
  · rw [U.toField_algebraMap, U.toField_algebraMap]
    exact fun e => congrArg _ (hinj e)

omit [Tangent.Current] [CharZero k] [Algebra.IsAlgebraic ℚ k] [CharZero K] [Algebra K ℂ]
  [Algebra k ℂ] [IsScalarTower k K ℂ] [Algebra.IsAlgebraic (MvPolynomial (Fin n) U.C.R) K] in
/-- The reading of the functions of `U` is a map over the constants `k`. -/
private theorem toField_algebraMap_k (c : k) :
    U.toField hh hinj (algebraMap k (Localization.Away U.h) c) = algebraMap k K c := by
  rw [IsScalarTower.algebraMap_apply k (MvPolynomial (Fin n) U.C.R) (Localization.Away U.h),
    U.toField_algebraMap, ← IsScalarTower.algebraMap_apply k (MvPolynomial (Fin n) U.C.R) K]

omit [Tangent.Current] in
/-- The constants of the chart are read in `K` as complex numbers. -/
theorem AbelianPrefix.read_const (P : AbelianPrefix U hh hinj S G Ev ι₀ cartG cart) (a : E₀) :
    algebraMap K ℂ (P.ι (algebraMap E₀ S.A a)) = a.val := by
  have eval₀ :
      (algebraMap P.F₀ ℂ).comp (P.D₀.val.comp P.p₀.ψ) = S.H.eval (P.p₀.lift P.D₀.zero) := by
    rw [P.p₀.eval_lift, ← P.D₀.embed_comp]
    rfl
  have read₀ (r : S.A) : algebraMap K ℂ (P.ι r) = S.H.eval (P.p₀.lift P.D₀.zero) r := by
    rw [← P.read, P.hσ, ← eval₀]
    rfl
  rw [read₀]
  exact (S.H.loc _).commutes' a

omit [Tangent.Current] in
set_option maxHeartbeats 400000 in
/-- **A monogenic étale cover of the prefix chart** (trperiod 1129–1153, trmark 95–119). Let
the functions of `S` be rational on `U` (`hB`), let `f₀` be a monic polynomial over the
functions of `U`, irreducible over `k(U)`, and let `f`, `g` be polynomials on `S` with `f` read
as `f₀` and `g` a power of `f` and `f'` modulo `(f, f')`. Let `L` be a field over `K` (with the
same structure over the functions of `U` and over `ℂ`) and `x` a root of `f` in `L` with
`g(x) ≠ 0`. Then there are a chart `S'` over the same constants with an étale map `c` to `S`
and a function `r` on `S'`, with the abelian data pulled back to `S'` and read in `L`, such
that `r` is read as `x`, `f(r) = 0`, `g(r)` is a unit and every function on `S'` is `p(r)` over
a power of `g(r)`. The chart `S'` is the standard étale algebra `S[T]_g/(f)`, anchored at its
generic point `T ↦ x`. -/
theorem AbelianPrefix.cover [IsAlgClosed k] (P : AbelianPrefix U hh hinj S G Ev ι₀ cartG cart)
    (hB : ∀ v : S.A, ∃ b : Localization.Away U.h, P.ι v = U.toField hh hinj b)
    (f₀ : (Localization.Away U.h)[X]) (hf₀ : f₀.Monic)
    (hirr : Irreducible (f₀.map (algebraMap (Localization.Away U.h)
      (FractionRing (Localization.Away U.h)))))
    (f g : S.A[X]) (hf : f.map P.ι = f₀.map (U.toField hh hinj))
    (hsep : ∃ (a b : S.A[X]) (m : ℕ), a * f + b * Polynomial.derivative f = g ^ m)
    {L : Type} [Field L] [CharZero L] [Algebra k L] [Algebra L ℂ] [IsScalarTower k L ℂ]
    [Algebra (MvPolynomial (Fin n) U.C.R) L] [IsScalarTower k (MvPolynomial (Fin n) U.C.R) L]
    [Algebra.IsAlgebraic (MvPolynomial (Fin n) U.C.R) L] [Algebra K L]
    [IsScalarTower (MvPolynomial (Fin n) U.C.R) K L] [IsScalarTower K L ℂ]
    (hinjL : Function.Injective (algebraMap (MvPolynomial (Fin n) U.C.R) L))
    (x : L) (hx : Polynomial.aeval x (f.map P.ι) = 0)
    (hg : Polynomial.aeval x (g.map P.ι) ≠ 0) :
    ∃ (S' : Jacobi.AffineChart E₀) (c : MarkedSystems.Hom S'.H S.H) (_ : c.ψ.Etale) (r : S'.A)
      (P' : AbelianPrefix (K := L) U hh hinjL S' G Ev ι₀ cartG cart),
      (∀ j, (P'.y j : S'.A) = c.ψ (P.y j)) ∧ (∀ a, P'.ι (c.ψ a) = algebraMap K L (P.ι a)) ∧
      P'.Z = Ev.total.map c.ψ (chart_pt_map c) P.Z ∧ P'.ι r = x ∧
      f.eval₂ c.ψ r = 0 ∧ IsUnit (g.eval₂ c.ψ r) ∧
      ∀ s : S'.A, ∃ (p : S.A[X]) (m : ℕ), s * g.eval₂ c.ψ r ^ m = p.eval₂ c.ψ r := by
  classical
  -- the constants inside `k`
  obtain ⟨j, hj⟩ := constants_into (k := k) (E₀ := E₀)
  let : Algebra E₀ k := j.toRingHom.toAlgebra
  have hιk (a : E₀) : P.ι (algebraMap E₀ S.A a) = algebraMap k K (j a) := by
    apply (algebraMap K ℂ).injective
    rw [P.read_const, ← IsScalarTower.algebraMap_apply k K ℂ]
    exact (RingHom.congr_fun hj a).symm
  -- the functions of the chart as functions on `U`
  have hT : Function.Injective (U.toField hh hinj) := toField_injective'
  have : IsDomain (Localization.Away U.h) := hT.isDomain _
  have hrange (v : S.A) : P.ι v ∈ (U.toField hh hinj).range :=
    (hB v).elim fun b hb => ⟨b, hb.symm⟩
  let e₁ := RingEquiv.ofBijective (U.toField hh hinj).rangeRestrict
    ⟨fun a b h => hT (congrArg Subtype.val h), (U.toField hh hinj).rangeRestrict_surjective⟩
  let ιB : S.A →+* Localization.Away U.h :=
    e₁.symm.toRingHom.comp (P.ι.codRestrict _ hrange)
  have hιB (v : S.A) : U.toField hh hinj (ιB v) = P.ι v :=
    congrArg Subtype.val (e₁.apply_symm_apply ⟨P.ι v, hrange v⟩)
  have ιB_inj : Function.Injective ιB := fun a b h => P.inj (by rw [← hιB, ← hιB, h])
  have hιBk (a : E₀) : ιB (algebraMap E₀ S.A a) = algebraMap k _ (j a) :=
    hT (by rw [hιB, hιk, toField_algebraMap_k])
  -- the polynomial over `U`
  have hfB : f.map ιB = f₀ := by
    apply Polynomial.map_injective _ hT
    rw [Polynomial.map_map, show (U.toField hh hinj).comp ιB = P.ι from RingHom.ext hιB, hf]
  have hfm : f.Monic := Polynomial.monic_of_injective ιB_inj (hfB ▸ hf₀)
  -- the field `k(U)` inside `L`
  let K₀ := FractionRing (Localization.Away U.h)
  have hBL : Function.Injective ((algebraMap K L).comp (U.toField hh hinj)) :=
    (algebraMap K L).injective.comp hT
  let : Algebra K₀ L := (IsFractionRing.lift (K := K₀) hBL).toAlgebra
  have hK₀L (b : Localization.Away U.h) :
      algebraMap K₀ L (algebraMap _ K₀ b) = algebraMap K L (U.toField hh hinj b) :=
    IsFractionRing.lift_algebraMap _ _
  let fA : S.A →+* K₀ := (algebraMap _ K₀).comp ιB
  have fA_inj : Function.Injective fA := (IsFractionRing.injective _ K₀).comp ιB_inj
  have hread : (algebraMap K₀ L).comp fA = (algebraMap K L).comp P.ι :=
    RingHom.ext fun v => by
      change algebraMap K₀ L (algebraMap _ K₀ (ιB v)) = _
      rw [hK₀L, hιB]
      rfl
  have haeval (q : S.A[X]) :
      Polynomial.aeval x (q.map fA) = Polynomial.aeval x (q.map P.ι) := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hread, ← Polynomial.eval₂_map,
      ← Polynomial.aeval_def]
  have hmin : f.map fA = minpoly K₀ x := by
    have hx₀ : Polynomial.aeval x (f₀.map (algebraMap _ K₀)) = 0 := by
      rw [← hfB, Polynomial.map_map]
      change Polynomial.aeval x (f.map fA) = 0
      rw [haeval]
      exact hx
    rw [← minpoly.eq_of_irreducible_of_monic hirr hx₀ (hf₀.map _), ← hfB, Polynomial.map_map]
  -- the standard étale cover
  obtain ⟨a₁, b₁, m₁, hab⟩ := hsep
  let Q : StandardEtalePair S.A := ⟨f, hfm, g, b₁, a₁, m₁, by
    rw [mul_comm _ b₁, mul_comm f a₁, add_comm]
    exact hab⟩
  -- its reading in `L`
  obtain ⟨e₀, e₀_inj, e₀_alg, e₀_root, e₀_mk⟩ := Spread.embed fA fA_inj hfm x hmin
  have hu : IsUnit (e₀ (AdjoinRoot.mk f g)) := by
    rw [e₀_mk, haeval]
    exact isUnit_iff_ne_zero.mpr hg
  let ℓ : Localization.Away (AdjoinRoot.mk f g) →+* L :=
    IsLocalization.Away.lift (AdjoinRoot.mk f g) hu
  have ℓ_inj : Function.Injective ℓ := by
    unfold ℓ IsLocalization.Away.lift
    rw [IsLocalization.lift_injective_iff]
    intro a b
    constructor
    · intro h
      have e := congrArg ℓ h
      rwa [IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq] at e
    · intro h
      rw [e₀_inj h]
  let ι' : Q.Ring →+* L := ℓ.comp Q.equivAwayAdjoinRoot.toRingEquiv.toRingHom
  have ι'_inj : Function.Injective ι' := ℓ_inj.comp Q.equivAwayAdjoinRoot.injective
  have ι'_alg (a : S.A) : ι' (algebraMap S.A Q.Ring a) = algebraMap K L (P.ι a) := by
    change ℓ (Q.equivAwayAdjoinRoot (algebraMap S.A Q.Ring a)) = _
    rw [AlgEquiv.commutes, IsScalarTower.algebraMap_apply S.A (AdjoinRoot f)
      (Localization.Away (AdjoinRoot.mk f g)), IsLocalization.Away.lift_eq, e₀_alg]
    exact RingHom.congr_fun hread a
  have ι'_X : ι' Q.X = x := by
    change ℓ (Q.equivAwayAdjoinRoot Q.X) = x
    have hm : Q.HasMap (algebraMap (AdjoinRoot Q.f) (Localization.Away (AdjoinRoot.mk Q.f Q.g))
        (AdjoinRoot.root Q.f)) := by
      constructor
      · rw [Polynomial.aeval_algebraMap_apply, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, map_zero]
      · rw [Polynomial.aeval_algebraMap_apply, AdjoinRoot.aeval_eq]
        exact IsLocalization.Away.algebraMap_isUnit _
    have h : Q.equivAwayAdjoinRoot Q.X = algebraMap (AdjoinRoot f) _ (AdjoinRoot.root f) :=
      Q.lift_X _ hm
    rw [h, IsLocalization.Away.lift_eq, e₀_root]
  -- the cover as a chart over the constants
  let : Algebra E₀ Q.Ring := ((algebraMap S.A Q.Ring).comp (algebraMap E₀ S.A)).toAlgebra
  have : IsScalarTower E₀ S.A Q.Ring := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : Algebra ℚ Q.Ring := ((algebraMap S.A Q.Ring).comp (algebraMap ℚ S.A)).toAlgebra
  have hsm : Algebra.Smooth E₀ Q.Ring :=
    RingHom.smooth_algebraMap.mp (RingHom.Smooth.stableUnderComposition _ _
      (RingHom.smooth_algebraMap.mpr (inferInstance : Algebra.Smooth E₀ S.A))
      (RingHom.smooth_algebraMap.mpr (inferInstance : Algebra.Smooth S.A Q.Ring)))
  -- geometric integrality: `S ⊗ k` embeds into `k(U)`
  let : Algebra E₀ K₀ := (fA.comp (algebraMap E₀ S.A)).toAlgebra
  let fAₐ : S.A →ₐ[E₀] K₀ := { fA with commutes' := fun _ => rfl }
  let gₐ : k →ₐ[E₀] K₀ :=
    { algebraMap k K₀ with
      commutes' := fun a => by
        change algebraMap k K₀ (j a) = algebraMap _ K₀ (ιB (algebraMap E₀ S.A a))
        rw [hιBk, ← IsScalarTower.algebraMap_apply] }
  have : IsDomain (S.A ⊗[E₀] k) := S.geometric k
  have : IsScalarTower ℚ E₀ k := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have : Algebra.IsAlgebraic E₀ k := Algebra.IsAlgebraic.tower_top (K := ℚ) E₀
  have : IsDomain (Q.Ring ⊗[E₀] k) :=
    StandardEtalePair.isDomain_tensor_of_minpoly Q fAₐ fA_inj gₐ x hmin (by
      change Polynomial.aeval x (g.map fA) ≠ 0
      rw [haeval]
      exact hg)
  have : IsDomain (k ⊗[E₀] Q.Ring) :=
    (Algebra.TensorProduct.comm E₀ k Q.Ring).toMulEquiv.isDomain _
  have geo (F : Type) [Field F] [Algebra E₀ F] : IsDomain (Q.Ring ⊗[E₀] F) :=
    MarkedCharts.isDomain_tensor_of_injective (AlgHom.id k (k ⊗[E₀] Q.Ring))
      Function.injective_id
      (fun Ω _ _ => MarkedCharts.isDomain_tensor_of_isAlgClosed (R := k ⊗[E₀] Q.Ring) Ω) F
  -- the generic anchor
  have hpt (a : E₀) : (algebraMap L ℂ).comp ι' (algebraMap E₀ Q.Ring a) = algebraMap E₀ ℂ a := by
    change algebraMap L ℂ (ι' (algebraMap S.A Q.Ring (algebraMap E₀ S.A a))) = _
    rw [ι'_alg, ← IsScalarTower.algebraMap_apply K L ℂ, P.read_const]
    rfl
  let S' : Jacobi.AffineChart E₀ :=
    { A := Q.Ring, smooth := hsm, geometric := geo, a := ⟨(algebraMap L ℂ).comp ι', hpt⟩ }
  let c : MarkedSystems.Hom S'.H S.H :=
    ⟨algebraMap S.A Q.Ring, le_rfl, fun r =>
      congrArg (algebraMap E₀ Q.Ring) (Subtype.ext rfl : r = IntermediateField.inclusion le_rfl r)⟩
  have hc : c.ψ.Etale := RingHom.etale_algebraMap.mpr (inferInstance : Algebra.Etale S.A Q.Ring)
  obtain ⟨P', hy, hι, hZ⟩ := P.pull (S' := S') c hc (K' := L) hinjL ι' ι'_inj ι'_alg
  refine ⟨S', c, hc, Q.X, P', hy, fun a => ?_, hZ, ?_, ?_, ?_, fun s => ?_⟩
  · rw [hι]
    exact ι'_alg a
  · rw [hι]
    exact ι'_X
  · change Polynomial.eval₂ (algebraMap S.A Q.Ring) Q.X f = 0
    rw [← Polynomial.aeval_def]
    exact Q.hasMap_X.1
  · change IsUnit (Polynomial.eval₂ (algebraMap S.A Q.Ring) Q.X g)
    rw [← Polynomial.aeval_def]
    exact Q.hasMap_X.2
  · let Pr : StandardEtalePresentation S.A Q.Ring :=
      ⟨Q, Q.X, Q.hasMap_X, by simpa [StandardEtalePair.lift_X_left] using Function.bijective_id⟩
    obtain ⟨p, m, hp⟩ := Pr.exists_mul_aeval_x_g_pow_eq_aeval_x s
    refine ⟨p, m, ?_⟩
    change s * Polynomial.eval₂ (algebraMap S.A Q.Ring) Q.X g ^ m =
      Polynomial.eval₂ (algebraMap S.A Q.Ring) Q.X p
    rw [← Polynomial.aeval_def, ← Polynomial.aeval_def]
    exact hp

end SectionConjecture.LogBound.SeedBridge
