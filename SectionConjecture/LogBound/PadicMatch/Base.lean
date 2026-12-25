import SectionConjecture.LogBound.PadicMatch.Taylor
import SectionConjecture.LogBound.PadicMatch.Compare

/-!
# Comparing the two calculations on the base, and then on the level

trmark l.136–141: at `p`, after `t = t*` and the deep errors, the base arguments of the arc and
the common calculation coincide, so the two calculations agree on the small `Δ` polydisk. Here
both base calculations are ring maps from the chart to Puiseux series with nonnegative exponents
over a field `W` such as `ℂ_[p]` (the arc one after specialization, the common one after the
coefficient map). Since the chart is étale over the coordinates, such maps are determined by
their values on the coordinates and their constant terms (`puiseux_ext`).

Combined with `existsUnique_push_eq`, two marking systems whose base parts agree in this sense
and which agree on the line coordinate differ by one group element (`existsUnique_push_eq_of_base`).
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PadicMatch

noncomputable section

open OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems HodgeBounds MarkedCharts VolumeComparison MvPowerSeries

variable {S : Bottom} (U : Coords S) {B W : Type} [Fintype B] [Field W]

/-- A ring map into Puiseux series with nonnegative exponents comes from power series. -/
theorem exists_sew_comp {R : Type*} [Ring R] (g : R →+* Puiseux B W)
    (hg : ∀ a, ∀ i ∈ (g a).support, 0 ≤ i) :
    ∃ g₀ : R →+* MvPowerSeries B W, (sew B W).comp g₀ = g := by
  let e := RingEquiv.ofBijective (sew B W).rangeRestrict
    ⟨fun x y h => sew_injective (congrArg Subtype.val h), RingHom.rangeRestrict_surjective _⟩
  refine ⟨e.symm.toRingHom.comp (g.codRestrict (sew B W).range fun a => exists_sew (g a) (hg a)),
    RingHom.ext fun a => ?_⟩
  exact congrArg Subtype.val (e.apply_symm_apply ⟨g a, exists_sew (g a) (hg a)⟩)

/-- **Étale uniqueness for Puiseux series with nonnegative exponents.** Two ring maps from the
chart to Puiseux series with nonnegative exponents are equal if they agree on the coordinates
and on constant terms. -/
theorem puiseux_ext {f f' : S.A →+* Puiseux B W}
    (hf : ∀ a, ∀ i ∈ (f a).support, 0 ≤ i) (hf' : ∀ a, ∀ i ∈ (f' a).support, 0 ≤ i)
    (hu : ∀ i, f (U.u i) = f' (U.u i)) (hc : ∀ a, (f a).coeff 0 = (f' a).coeff 0) :
    f = f' := by
  classical
  let _ : LinearOrder B :=
    LinearOrder.lift' (Fintype.equivFin B) (Fintype.equivFin B).injective
  obtain ⟨f₀, rfl⟩ := exists_sew_comp f hf
  obtain ⟨f₀', rfl⟩ := exists_sew_comp f' hf'
  have hcoeff : ∀ x : MvPowerSeries B W, (sew B W x).coeff 0 = constantCoeff x := fun x => by
    have h := coeff_sew x 0
    rwa [map_zero, MvPowerSeries.coeff_zero_eq_constantCoeff_apply] at h
  let I : Ideal (MvPowerSeries B W) := Ideal.span (Set.range X)
  have hI : ⨅ i, I ^ i = ⊥ := by
    simpa using (inferInstance : IsHausdorff I (MvPowerSeries B W)).iInf_pow_smul
  have : f₀ = f₀' := etale_ext U I hI (fun i => sew_injective (hu i)) fun a => by
    rw [PowerSeriesIdeal.mk_eq_iff, ← hcoeff, ← hcoeff]
    exact hc a
  rw [this]

omit [Fintype B] [Field W] in
/-- **Étale uniqueness over any base.** If `A'` is formally unramified over `R₀`, two ring maps
from `A'` into a ring Hausdorff for an ideal `I` are equal if they agree on `R₀` and modulo `I`. -/
theorem ext_of_formallyUnramified {R₀ A' R : Type*} [CommRing R₀] [CommRing A'] [CommRing R]
    [Algebra R₀ A'] [Algebra.FormallyUnramified R₀ A'] (I : Ideal R) (hI : ⨅ n, I ^ n = ⊥)
    {f f' : A' →+* R} (h₀ : f.comp (algebraMap R₀ A') = f'.comp (algebraMap R₀ A'))
    (hc : ∀ a, Ideal.Quotient.mk I (f a) = Ideal.Quotient.mk I (f' a)) : f = f' := by
  let _ : Algebra R₀ R := (f.comp (algebraMap R₀ A')).toAlgebra
  let g : A' →ₐ[R₀] R := { f with commutes' := fun _ => rfl }
  let g' : A' →ₐ[R₀] R := { f' with commutes' := fun r => (RingHom.congr_fun h₀ r).symm }
  have := Algebra.FormallyUnramified.ext_of_iInf I hI (g₁ := g) (g₂ := g') hc
  exact RingHom.ext fun a => AlgHom.congr_fun this a

/-- **Étale uniqueness for Puiseux series over any base** (trmark l.136–141, "the image of `q_b`
determines `q_a` uniquely by the local inverse"). If `A'` is formally unramified over `R₀` (for
the chart, `R₀` the coordinate ring of `A⁰` times the `σ`-line), two ring maps from `A'` to
Puiseux series with nonnegative exponents are equal if they agree on `R₀` and on constant
terms. -/
theorem puiseux_ext_of {R₀ A' : Type*} [CommRing R₀] [CommRing A'] [Algebra R₀ A']
    [Algebra.FormallyUnramified R₀ A'] {f f' : A' →+* Puiseux B W}
    (hf : ∀ a, ∀ i ∈ (f a).support, 0 ≤ i) (hf' : ∀ a, ∀ i ∈ (f' a).support, 0 ≤ i)
    (h₀ : f.comp (algebraMap R₀ A') = f'.comp (algebraMap R₀ A'))
    (hc : ∀ a, (f a).coeff 0 = (f' a).coeff 0) : f = f' := by
  classical
  let _ : LinearOrder B :=
    LinearOrder.lift' (Fintype.equivFin B) (Fintype.equivFin B).injective
  obtain ⟨f₀, rfl⟩ := exists_sew_comp f hf
  obtain ⟨f₀', rfl⟩ := exists_sew_comp f' hf'
  have hcoeff : ∀ x : MvPowerSeries B W, (sew B W x).coeff 0 = constantCoeff x := fun x => by
    have h := coeff_sew x 0
    rwa [map_zero, MvPowerSeries.coeff_zero_eq_constantCoeff_apply] at h
  let I : Ideal (MvPowerSeries B W) := Ideal.span (Set.range X)
  have hI : ⨅ i, I ^ i = ⊥ := by
    simpa using (inferInstance : IsHausdorff I (MvPowerSeries B W)).iInf_pow_smul
  have : f₀ = f₀' := ext_of_formallyUnramified I hI
    (RingHom.ext fun r => sew_injective (RingHom.congr_fun h₀ r)) fun a => by
      rw [PowerSeriesIdeal.mk_eq_iff, ← hcoeff, ← hcoeff]
      exact hc a
  rw [this]

/-- **Two marking systems differ by one group element**, from agreement on the base in the
sense of `puiseux_ext` and on the line coordinate. -/
theorem existsUnique_push_eq_of_base (M : MarkedChart S) {y z : M.F.A →+* Puiseux B W}
    (hy : ∀ a : S.A, ∀ i ∈ (y (algebraMap S.C.B M.F.A (algebraMap S.A S.C.B a))).support, 0 ≤ i)
    (hz : ∀ a : S.A, ∀ i ∈ (z (algebraMap S.C.B M.F.A (algebraMap S.A S.C.B a))).support, 0 ≤ i)
    (hu : ∀ i, y (algebraMap S.C.B M.F.A (algebraMap S.A S.C.B (U.u i))) =
      z (algebraMap S.C.B M.F.A (algebraMap S.A S.C.B (U.u i))))
    (hc : ∀ a : S.A, (y (algebraMap S.C.B M.F.A (algebraMap S.A S.C.B a))).coeff 0 =
      (z (algebraMap S.C.B M.F.A (algebraMap S.A S.C.B a))).coeff 0)
    (hw : y (algebraMap S.C.B M.F.A S.C.w) = z (algebraMap S.C.B M.F.A S.C.w)) :
    ∃! g : M.G, M.F.push g y = z := by
  have := CompositeHeights.coreDomain B W
  let ι : S.A →+* M.F.A := (algebraMap S.C.B M.F.A).comp (algebraMap S.A S.C.B)
  have hb := puiseux_ext U (f := y.comp ι) (f' := z.comp ι) hy hz hu hc
  exact existsUnique_push_eq M (fun x => RingHom.congr_fun hb x) hw

end

end SectionConjecture.LogBound.PadicMatch
