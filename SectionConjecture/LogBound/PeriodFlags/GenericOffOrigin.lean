import SectionConjecture.LogBound.PeriodFlags.ChartFlag
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# The generic point of a scalar open does not lie over the origin

For piece I of #2721 (C2.16): the origin and the generic point of the scalar open on which
the étale torus chart `y'` is chosen (trperiod 1098–1102) are two different marks on the
abelian variety, once its dimension is positive. If the generic point were over the origin,
the chart ring would be read through a `k`-point, so the `n + dim` torus coordinates would be
algebraically independent in a polynomial ring in `n` variables over `k`.
-/

set_option autoImplicit false

open SAV OAI.NumberTheory.Transcendence MvPolynomial

namespace SectionConjecture.LogBound.TorusCharts.ScalarOpen

noncomputable section

open AV Vertical PeriodFlags

variable {k : Type} [Field k] {G : AbVar k} {n : ℕ} {V : Universal G n}
  (U : ScalarOpen V.family)
  {E : Type} [Field E] [Algebra k E] [Algebra (MvPolynomial (Fin n) U.C.R) E]
  [IsScalarTower k (MvPolynomial (Fin n) U.C.R) E]

/-- The torus coordinates at the generic point are algebraically independent over `k`. -/
theorem coords_independent_base (hh : U.h ≠ 0)
    (hinj : Function.Injective (algebraMap (MvPolynomial (Fin n) U.C.R) E)) :
    AlgebraicIndependent k (U.coords E) := by
  have : Nontrivial (Localization.Away U.h) := (U.toField hh hinj).domain_nontrivial
  have hφ : Function.Injective U.etaleMap := injective_of_etale U.etale
  rw [algebraicIndependent_iff_injective_aeval]
  intro p q hpq
  apply hφ
  simp only [aeval_coords] at hpq
  simp only [RingHom.comp_apply, hinj hpq]

/-- The chart point at the generic point of the open is not the origin, as long as the
abelian variety has positive dimension. -/
theorem chart_point_ne_zero (hh : U.h ≠ 0)
    (hinj : Function.Injective (algebraMap (MvPolynomial (Fin n) U.C.R) E))
    (hdim : 0 < (model G).dim) : U.C.point (U.chartHom E) ≠ 0 := by
  intro hz
  -- the origin lies in the chart, as a `k`-point of it
  obtain ⟨χ₀, hχ₀⟩ := SAV.lift_spec_patch U.C.inclusion (Additive.toMul (0 : G.Point k)) (by
    rintro _ ⟨x, rfl⟩
    rw [Subsingleton.elim (α := PrimeSpectrum k) x default]
    change AV.image (0 : G.Point k) ∈ _
    rw [← AV.image_map (Algebra.ofId k E) (0 : G.Point k), map_zero, ← hz]
    exact ⟨_, rfl⟩)
  have h0 : U.C.point χ₀ = 0 := congrArg Additive.ofMul hχ₀
  have hf : U.chartHom E = (Algebra.ofId k E).comp χ₀ := by
    apply U.C.point_injective
    rw [← U.C.map_point, hz, h0, map_zero]
  -- so the coordinate ring is read through the polynomial ring over `k`
  have hc : ∀ c, algebraMap (MvPolynomial (Fin n) U.C.R) E (MvPolynomial.C c) =
      algebraMap k E (χ₀ c) :=
    fun c => DFunLike.congr_fun hf c
  obtain ⟨φ, hφX⟩ : ∃ φ : MvPolynomial (Fin n) k →ₐ[k] E,
      ∀ i, φ (X i) = algebraMap (MvPolynomial (Fin n) U.C.R) E (X i) :=
    ⟨aeval _, fun i => aeval_X _ i⟩
  have hR : algebraMap (MvPolynomial (Fin n) U.C.R) E =
      φ.toRingHom.comp (MvPolynomial.map χ₀.toRingHom) := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
    · simp only [RingHom.comp_apply, MvPolynomial.map_C, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, MvPolynomial.algHom_C, hc]
    · simp only [RingHom.comp_apply, MvPolynomial.map_X, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, hφX]
  have hcomp : U.coords E = φ ∘ fun j => MvPolynomial.map χ₀.toRingHom (U.z j) := by
    funext j
    rw [coords, hR]
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      Function.comp_apply]
  have hind := U.coords_independent_base hh hinj
  rw [hcomp] at hind
  have hle := (hind.of_comp φ).cardinalMk_le_trdeg
  simp only [MvPolynomial.trdeg_of_isDomain, Cardinal.mk_fin, Cardinal.lift_natCast,
    Nat.cast_le] at hle
  omega

/-- **The generic point of the open does not lie over the origin** of the abelian variety,
as long as the variety has positive dimension. -/
theorem generic_ne_zero (hh : U.h ≠ 0)
    (hinj : Function.Injective (algebraMap (MvPolynomial (Fin n) U.C.R) E))
    (hdim : 0 < AGp.dim (model G)) : V.E.p.pt _ (U.generic E) ≠ 0 := by
  intro h0
  apply U.chart_point_ne_zero hh hinj hdim
  have hπ : V.family.π E (U.generic E) = 0 :=
    (congrArg (points G E).symm h0).trans (map_zero _)
  rw [generic, map_add, Family.project_vector, add_zero, Family.Section.at_point] at hπ
  exact hπ

end
end SectionConjecture.LogBound.TorusCharts.ScalarOpen
