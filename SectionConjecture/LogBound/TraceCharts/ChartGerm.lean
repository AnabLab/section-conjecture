import SectionConjecture.AbelianVarieties.Points
import SectionConjecture.LogBound.InverseChart.EtaleCoordinates
import SectionConjecture.LogBound.TraceCharts.EtaleLift

/-!
# Uniqueness of a continuous germ in an étale chart

Trperiod 982–1013 and trmean 316–323. Agreement of the ground
embeddings and the ordinary coordinates identifies continuous
families through a common point. The parameter space need not
be locally connected.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open Filter Topology OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

/-- Continuous lifts of the same germ through an étale map agree near
the base point once they coincide there. -/
theorem EtaleLift.eq_germ {P T Y : Type} [CommRing P] [CommRing T] [TopologicalSpace Y]
    (π : P →+* T) (hπ : π.Etale) {v w : Y → T →+* ℂ} {y : Y}
    (hv : ∀ x, ContinuousAt (fun z => v z x) y) (hw : ∀ x, ContinuousAt (fun z => w z x) y)
    (he : v y = w y) (h : ∀ᶠ z in 𝓝 y, (v z).comp π = (w z).comp π) :
    ∀ᶠ z in 𝓝 y, v z = w z := by
  let _ := π.toAlgebra
  have : Algebra.Etale P T := hπ
  let pt : (T →+* ℂ) → Sol (algebraMap ℤ ℂ) T := fun f => ⟨f, fun _ => by simp⟩
  have inj : IsLocallyInjective (Sol.restrict P (ι := algebraMap ℤ ℂ) (B := T)) :=
    HolImmersion.isLocallyInjective fun q => (Sol.holIsoAt_restrict P q).holImmersionAt
  obtain ⟨U, hU, hy, hinj⟩ := inj (pt (v y))
  have hv' : ContinuousAt (fun z => pt (v z)) y :=
    Sol.isEmbedding.continuousAt_iff.mpr (continuousAt_pi.mpr hv)
  have hw' : ContinuousAt (fun z => pt (w z)) y :=
    Sol.isEmbedding.continuousAt_iff.mpr (continuousAt_pi.mpr hw)
  have hy' : pt (w y) ∈ U := he ▸ hy
  filter_upwards [h, hv'.eventually (hU.eventually_mem hy),
    hw'.eventually (hU.eventually_mem hy')] with z hz hvz hwz
  exact congrArg Sol.toRingHom (hinj hvz hwz (Sol.ext (RingHom.congr_fun hz)))

open SAV AV

/-- Near the common point of the two families, the chart coordinates
and ground embeddings determine the entire reading. -/
theorem EtaleLift.eq_germ_of_chart {k : Type} [Field k] {G : AbVar k}
    (W : OriginChart G) {I : Type} [Finite I] (a : I → W.R)
    (ha : (algebraMap k W.R).FormalChart a)
    {Z : Type} [TopologicalSpace Z] {f g : Z → W.R →+* ℂ} {z₀ : Z}
    (hf : ∀ x, ContinuousAt (fun z => f z x) z₀)
    (hg : ∀ x, ContinuousAt (fun z => g z x) z₀)
    (h₀ : f z₀ = g z₀)
    (hk : ∀ᶠ z in 𝓝 z₀, (f z).comp (algebraMap k W.R) = (g z).comp (algebraMap k W.R))
    (he : ∀ᶠ z in 𝓝 z₀, ∀ i, f z (a i) = g z (a i)) :
    ∀ᶠ z in 𝓝 z₀, f z = g z := by
  have : Algebra.FinitePresentation k W.R := Algebra.FinitePresentation.of_finiteType.mp
    inferInstance
  let π := (MvPolynomial.aeval (R := k) a).toRingHom
  refine EtaleLift.eq_germ π (InverseChart.etale_aeval ha) hf hg h₀ ?_
  filter_upwards [hk, he] with z hkz hez
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
  · have hc : π (MvPolynomial.C r) = algebraMap k W.R r := MvPolynomial.aeval_C a r
    rw [RingHom.comp_apply, RingHom.comp_apply, hc]
    exact RingHom.congr_fun hkz r
  · have hx : π (MvPolynomial.X i) = a i := MvPolynomial.aeval_X a i
    rw [RingHom.comp_apply, RingHom.comp_apply, hx, hez i]

end SectionConjecture.LogBound.TraceCharts
