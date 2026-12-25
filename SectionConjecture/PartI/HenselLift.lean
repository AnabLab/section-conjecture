import Mathlib.NumberTheory.Padics.Complex
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# Hensel lifting for the residue disks of a smooth model (step D3.8 of #869)

The residue disks of a smooth model `𝒳` of a curve over `𝒪_{ℂ_p}` (`exists_modelDisks`,
`PartI/ModelDisks.lean`) come from a standard étale chart `A` of `𝒳` over `𝒪_{ℂ_p}[t]` near a
closed point `x` of the special fibre (Mathlib's
`Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial`), and two lifting problems:
* `x` is an `𝒪_{ℂ_p}[t]`-algebra map `A → κ = 𝒪_{ℂ_p}/𝔪`. It lifts to an `𝒪_{ℂ_p}`-point of
  `𝒳` through `x`, since `𝒪_{ℂ_p}` is Henselian.
* After recentring `t` there, that point is an `𝒪_{ℂ_p}[t]`-algebra map `A → 𝒪_{ℂ_p}[[T]]/(T)`
  with `t ↦ T`. It lifts to `A → 𝒪_{ℂ_p}[[T]]`, the expansion in `t`, since `(𝒪_{ℂ_p}[[T]], (T))`
  is a Henselian pair (Mathlib: `IsAdicComplete.henselianRing`).

This file proves the two lifting statements:
* `exists_lift_standardEtale`: for a Henselian pair `(T, I)`, every map from a standard étale
  algebra to `T ⧸ I` lifts to `T` (`exists_lift_of_isStandardEtale` for algebras with
  `Algebra.IsStandardEtale`);
* `exists_expansion_of_isStandardEtale`: both lifts together, the expansion `S → O[[T]]` of a
  standard étale chart over `O[t]` around a `κ`-point;
* `ValuationSubring.henselianLocalRing`: a valuation ring of an algebraically closed field is
  Henselian. So `𝒪_{ℂ_p}` is.
-/

open Polynomial IsLocalRing

namespace SectionConjecture

/-- **Maps out of a standard étale algebra lift along a Henselian pair.** Let `(T, I)` be a
Henselian pair over `R` and `A = R[X]_g/(f)` a standard étale `R`-algebra. Every `R`-algebra map
`A → T ⧸ I` lifts to an `R`-algebra map `A → T`.

The map sends `X` to a root `x̄` of `f` with `g(x̄)` a unit. Since `f' p₁ + f p₂ = g^n`, `f'(x̄)` is
a unit too, so Hensel's lemma lifts `x̄` to a root `x` of `f`. Then `g(x)` is a unit, as `I` lies
in the Jacobson radical. -/
theorem exists_lift_standardEtale {R T : Type*} [CommRing R] [CommRing T] [Algebra R T]
    (P : StandardEtalePair R) (I : Ideal T) [HenselianRing T I]
    (φ : P.Ring →ₐ[R] T ⧸ I) :
    ∃ ψ : P.Ring →ₐ[R] T, (Ideal.Quotient.mkₐ R I).comp ψ = φ := by
  have hφ : P.HasMap (φ P.X) := P.hasMap_X.map φ
  obtain ⟨x₀, hx₀⟩ := Ideal.Quotient.mk_surjective (φ P.X)
  have hmk (y : T) (q : R[X]) :
      Ideal.Quotient.mk I (aeval y q) = aeval (Ideal.Quotient.mk I y) q := by
    rw [← Ideal.Quotient.mkₐ_eq_mk R, Polynomial.aeval_algHom_apply]
  -- `f(x₀) ∈ I`, and `f'(x₀)` is a unit modulo `I`
  have hf : (P.f.map (algebraMap R T)).eval x₀ ∈ I := by
    rw [eval_map_algebraMap, ← Ideal.Quotient.eq_zero_iff_mem, hmk, hx₀, hφ.1]
  have hf' : IsUnit (Ideal.Quotient.mk I ((P.f.map (algebraMap R T)).derivative.eval x₀)) := by
    rw [derivative_map, eval_map_algebraMap, hmk, hx₀]
    exact hφ.isUnit_derivative_f
  obtain ⟨x, hx, hxx₀⟩ := HenselianRing.is_henselian _ (P.monic_f.map _) x₀ hf hf'
  have hxI : Ideal.Quotient.mk I x = φ P.X := by
    rw [← hx₀]
    exact Ideal.Quotient.eq.mpr hxx₀
  have hx' : P.HasMap x := by
    refine ⟨by rwa [IsRoot, eval_map_algebraMap] at hx, ?_⟩
    have := isLocalHom_of_le_jacobson_bot I HenselianRing.jac
    refine isUnit_of_map_unit (Ideal.Quotient.mk I) _ ?_
    rw [hmk, hxI]
    exact hφ.2
  refine ⟨P.lift x hx', P.hom_ext ?_⟩
  rw [AlgHom.comp_apply, P.lift_X, Ideal.Quotient.mkₐ_eq_mk, hxI]

/-- **Maps out of a standard étale algebra lift along a Henselian pair**, for an algebra `S`
that is standard étale over `R` (`Algebra.IsStandardEtale`), as the charts of
`Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial` are: `exists_lift_standardEtale`
through a presentation `S ≃ R[X]_g/(f)`. -/
theorem exists_lift_of_isStandardEtale {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] [Algebra.IsStandardEtale R S] (I : Ideal T) [HenselianRing T I]
    (φ : S →ₐ[R] T ⧸ I) : ∃ ψ : S →ₐ[R] T, (Ideal.Quotient.mkₐ R I).comp ψ = φ := by
  let Q := (Algebra.IsStandardEtale.nonempty_standardEtalePresentation (R := R) (S := S)).some
  obtain ⟨ψ, hψ⟩ := exists_lift_standardEtale Q.P I (φ.comp Q.equivRing.symm.toAlgHom)
  refine ⟨ψ.comp Q.equivRing.toAlgHom, ?_⟩
  rw [← AlgHom.comp_assoc, hψ, AlgHom.comp_assoc]
  ext s
  simp

open PowerSeries in
/-- **The expansion of a standard étale chart around a residual point.** Let `O` be a Henselian
local ring with residue field `κ`, and `S` standard étale over `O[t]` (here
`MvPolynomial (Fin 1) O`, as in `Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial`). Let
`ψ : S → κ` be an `O`-algebra map, a `κ`-point of the chart, and `c ∈ O` a lift of `ψ(t)`. Then
there is an `O`-algebra map `e : S → O[[T]]` with `e(t) = c + T` whose constant coefficient
reduces to `ψ`: the expansion of the chart in `t − c` around a point over `ψ`.

Proof: lift `ψ` to an `O`-point `σ` with `σ(t) = c` along `(O, 𝔪)`, then lift `σ`, seen as a
map to `O[[T]]/(T)`, along `(O[[T]], (T))` (`exists_lift_of_isStandardEtale` twice; the second
pair is Henselian by `IsAdicComplete.henselianRing`). -/
theorem exists_expansion_of_isStandardEtale {O S : Type*} [CommRing O] [HenselianLocalRing O]
    [CommRing S] [Algebra O S] [Algebra (MvPolynomial (Fin 1) O) S]
    [IsScalarTower O (MvPolynomial (Fin 1) O) S]
    [Algebra.IsStandardEtale (MvPolynomial (Fin 1) O) S]
    (ψ : S →ₐ[O] ResidueField O) (c : O)
    (hc : ψ (algebraMap (MvPolynomial (Fin 1) O) S (MvPolynomial.X 0)) = residue O c) :
    ∃ e : S →ₐ[O] (PowerSeries O),
      e (algebraMap (MvPolynomial (Fin 1) O) S (MvPolynomial.X 0)) =
        PowerSeries.C c + PowerSeries.X ∧
      ∀ s, residue O (PowerSeries.constantCoeff (e s)) = ψ s := by
  let R := MvPolynomial (Fin 1) O
  -- Step 1: an `O`-point `σ` over `ψ` with `σ(t) = c`
  let _ : Algebra R O := (MvPolynomial.aeval fun _ => c).toRingHom.toAlgebra
  have hR (q : R) : algebraMap R O q = MvPolynomial.aeval (fun _ => c) q := rfl
  have hψ (q : R) : ψ (algebraMap R S q) = residue O (algebraMap R O q) := by
    have h := MvPolynomial.algHom_ext (f := ψ.comp (IsScalarTower.toAlgHom O R S))
      (g := (Algebra.ofId O (ResidueField O)).comp (MvPolynomial.aeval fun _ => c)) (fun i => by
        rw [Subsingleton.elim i 0, AlgHom.comp_apply, AlgHom.comp_apply,
          IsScalarTower.toAlgHom_apply, MvPolynomial.aeval_X, hc, Algebra.ofId_apply,
          ResidueField.algebraMap_eq])
    rw [hR]
    simpa only [AlgHom.comp_apply, IsScalarTower.toAlgHom_apply, Algebra.ofId_apply,
      ResidueField.algebraMap_eq] using DFunLike.congr_fun h q
  let φ₁ : S →ₐ[R] O ⧸ maximalIdeal O :=
    { (ψ : S →+* ResidueField O) with commutes' := hψ }
  obtain ⟨σ, hσ⟩ := exists_lift_of_isStandardEtale (maximalIdeal O) φ₁
  have hσres (s : S) : residue O (σ s) = ψ s := DFunLike.congr_fun hσ s
  -- Step 2: lift `σ` to `O[[T]]`, with `t ↦ c + T`
  let _ : Algebra R (PowerSeries O) :=
    (MvPolynomial.aeval fun _ => PowerSeries.C c + PowerSeries.X).toRingHom.toAlgebra
  have hR' (q : R) : algebraMap R (PowerSeries O) q =
      MvPolynomial.aeval (fun _ => PowerSeries.C c + PowerSeries.X) q :=
    rfl
  have : IsScalarTower O R (PowerSeries O) := IsScalarTower.of_algebraMap_eq fun a => by
    rw [hR', MvPolynomial.algebraMap_eq, MvPolynomial.aeval_C]
  -- modulo `T`, `c + T` is `c`
  have hJ (q : R) : Ideal.Quotient.mk (Ideal.span {PowerSeries.X})
      (PowerSeries.C (MvPolynomial.aeval (fun _ : Fin 1 => c) q)) =
        Ideal.Quotient.mk (Ideal.span {PowerSeries.X})
          (MvPolynomial.aeval (fun _ : Fin 1 => PowerSeries.C c + PowerSeries.X) q) := by
    have h := MvPolynomial.algHom_ext
      (f := (Ideal.Quotient.mkₐ O (Ideal.span {PowerSeries.X})).comp
        ((Algebra.ofId O (PowerSeries O)).comp (MvPolynomial.aeval fun _ : Fin 1 => c)))
      (g := (Ideal.Quotient.mkₐ O (Ideal.span {PowerSeries.X})).comp
        (MvPolynomial.aeval fun _ : Fin 1 => PowerSeries.C c + PowerSeries.X)) (fun i => by
        simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, Algebra.ofId_apply,
          Ideal.Quotient.mkₐ_eq_mk]
        refine Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr ⟨-1, ?_⟩)
        rw [PowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
        ring)
    simpa only [AlgHom.comp_apply, Algebra.ofId_apply, Ideal.Quotient.mkₐ_eq_mk,
      PowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply] using
      DFunLike.congr_fun h q
  let φ₂ : S →ₐ[R] PowerSeries O ⧸ Ideal.span {PowerSeries.X} :=
    { (Ideal.Quotient.mk (Ideal.span {PowerSeries.X})).comp (PowerSeries.C.comp (σ : S →+* O)) with
      commutes' := fun q => by
        show Ideal.Quotient.mk _ (PowerSeries.C (σ (algebraMap R S q))) =
          Ideal.Quotient.mk _ (algebraMap R (PowerSeries O) q)
        rw [σ.commutes, hR, hR']
        exact hJ q }
  obtain ⟨e, he⟩ := exists_lift_of_isStandardEtale (Ideal.span {PowerSeries.X}) φ₂
  refine ⟨e.restrictScalars O, ?_, fun s => ?_⟩
  · rw [AlgHom.restrictScalars_apply, e.commutes, hR', MvPolynomial.aeval_X]
  · have h1 : Ideal.Quotient.mk (Ideal.span {PowerSeries.X}) (e s) =
        Ideal.Quotient.mk _ (PowerSeries.C (σ s)) := DFunLike.congr_fun he s
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp h1)
    have h2 : PowerSeries.constantCoeff (e s) = σ s := by
      have := congrArg PowerSeries.constantCoeff hd
      rwa [map_sub, map_mul, PowerSeries.constantCoeff_X, zero_mul, PowerSeries.constantCoeff_C,
        sub_eq_zero] at this
    rw [AlgHom.restrictScalars_apply, h2, hσres]

/-- **A valuation ring of an algebraically closed field is Henselian.** Let `O` be a valuation
subring of an algebraically closed field `K`, and `f ∈ O[X]` monic with `f(a₀) ∈ 𝔪`. Over `K`,
`f = Π (X − r)`, and every root `r` is integral over `O`, so lies in `O`. As
`v(f(a₀)) = Π v(a₀ − r) < 1` and each factor is at most `1`, some root has `v(a₀ − r) < 1`.
(The condition on `f'(a₀)` is not needed.) -/
theorem ValuationSubring.henselianLocalRing {K : Type*} [Field K] [IsAlgClosed K]
    (O : ValuationSubring K) : HenselianLocalRing O where
  is_henselian f hf a₀ h₁ _ := by
    set g := f.map (algebraMap O K) with hg
    have hgm : g.Monic := hf.map _
    -- every root of `g` lies in `O`
    have hroot : ∀ r ∈ g.roots, r ∈ O := by
      intro r hr
      have hint : IsIntegral O r := ⟨f, hf, by rw [← eval_map]; exact isRoot_of_mem_roots hr⟩
      obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
      exact y.2
    have heval : ((f.eval a₀ : O) : K) = (g.roots.map (fun r => (a₀ : K) - r)).prod := by
      rw [← (IsAlgClosed.splits g).eval_eq_prod_roots_of_monic hgm, hg, eval_map]
      exact (eval₂_at_apply (p := f) (algebraMap O K) a₀).symm
    have hlt : O.valuation (g.roots.map (fun r => (a₀ : K) - r)).prod < 1 := by
      rw [← heval]
      exact (ValuationSubring.valuation_lt_one_iff O _).mp h₁
    rw [map_multiset_prod, Multiset.map_map] at hlt
    -- some factor `a₀ − r` has valuation `< 1`
    obtain ⟨r, hr, hr1⟩ : ∃ r ∈ g.roots, O.valuation ((a₀ : K) - r) < 1 := by
      by_contra! h
      have h1 : ∀ r ∈ g.roots, O.valuation ((a₀ : K) - r) = 1 := fun r hr =>
        le_antisymm (O.valuation_le_one ⟨_, sub_mem a₀.2 (hroot r hr)⟩) (h r hr)
      rw [Multiset.prod_eq_one fun x hx => by
        obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hx
        exact h1 r hr] at hlt
      exact lt_irrefl _ hlt
    refine ⟨⟨r, hroot r hr⟩, ?_, ?_⟩
    · show f.eval _ = 0
      apply Subtype.ext
      have h := eval₂_at_apply (p := f) (algebraMap O K) (⟨r, hroot r hr⟩ : O)
      rw [← eval_map, ← hg] at h
      exact h.symm.trans (isRoot_of_mem_roots hr)
    · rw [ValuationSubring.valuation_lt_one_iff]
      show O.valuation (r - (a₀ : K)) < 1
      rw [Valuation.map_sub_swap]
      exact hr1

/-- **`𝒪_{ℂ_p}` is Henselian**, since `ℂ_p` is algebraically closed. -/
instance (p : ℕ) [Fact p.Prime] : HenselianLocalRing (PadicComplexInt p) :=
  ValuationSubring.henselianLocalRing _

end SectionConjecture
