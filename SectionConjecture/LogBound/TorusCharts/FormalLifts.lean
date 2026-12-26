import SectionConjecture.LogBound.MarkedCharts.Coords
import SectionConjecture.LogBound.TorusCharts.FullFibre

/-!
# The formal displacement through each actual lift

Trmark 119–151 and Proof-Displacement §§2, 6. The base map is the
full displaced argument, prescribed on the translated chart. Extend it
through the given point of the étale cover, before any choices of roots
or analytic specialization.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusCharts

noncomputable section

open MvPowerSeries MarkedCharts

namespace Expansion

variable {S E K : Type} [CommRing S] [CommRing E] [Algebra S E] [Algebra.Etale S E]
  [CommRing K] {J : Type} [Fintype J] [LinearOrder J]
  (u : S →+* MvPowerSeries J K) (χ : E →+* K)

/-- The base argument and the chosen lift are both prescribed.
No linear truncation or extension from generic field points is used. -/
def Through (f : E →+* MvPowerSeries J K) : Prop :=
  f.comp (algebraMap S E) = u ∧ constantCoeff.comp f = χ

theorem existsUnique (h : χ.comp (algebraMap S E) = constantCoeff.comp u) :
    ∃! f, Through u χ f := by
  let _ := u.toAlgebra
  let I : Ideal (MvPowerSeries J K) := Ideal.span (Set.range X)
  let f₀ : E →ₐ[S] MvPowerSeries J K ⧸ I :=
    { toRingHom := (Ideal.Quotient.mk I).comp (C.comp χ)
      commutes' := fun a => by
        change Ideal.Quotient.mk I (C (χ (algebraMap S E a))) = Ideal.Quotient.mk I (u a)
        rw [PowerSeriesIdeal.mk_eq_iff, constantCoeff_C]
        exact RingHom.congr_fun h a }
  obtain ⟨g, hg⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete f₀
  have hc (a : E) : constantCoeff (g a) = χ a := by
    have hq := AlgHom.congr_fun hg a
    change Ideal.Quotient.mk I (g a) = Ideal.Quotient.mk I (C (χ a)) at hq
    rwa [PowerSeriesIdeal.mk_eq_iff, constantCoeff_C] at hq
  refine ⟨g.toRingHom, ⟨RingHom.ext g.commutes, RingHom.ext hc⟩, ?_⟩
  intro f hf
  let g' : E →ₐ[S] MvPowerSeries J K :=
    { f with commutes' := fun a => RingHom.congr_fun hf.1 a }
  have hI : ⨅ i, I ^ i = ⊥ := by
    simpa using (inferInstance : IsHausdorff I (MvPowerSeries J K)).iInf_pow_smul
  have he := Algebra.FormallyUnramified.ext_of_iInf I hI (g₁ := g') (g₂ := g) fun a => by
    change Ideal.Quotient.mk I (f a) = Ideal.Quotient.mk I (g a)
    rw [PowerSeriesIdeal.mk_eq_iff, hc]
    exact RingHom.congr_fun hf.2 a
  exact RingHom.ext fun a => AlgHom.congr_fun he a

omit [Fintype J] [LinearOrder J] in
/-- Compatibility with any substitution preserving the indicated
residues. In particular the target need not have the same axes. -/
theorem Through.compatible {K' J' : Type} [CommRing K'] [Fintype J'] [LinearOrder J']
    {u χ} {f : E →+* MvPowerSeries J K} (hf : Through (S := S) u χ f)
    (b : MvPowerSeries J K →+* MvPowerSeries J' K') (a : K →+* K')
    (ha : constantCoeff.comp b = a.comp constantCoeff)
    {g : E →+* MvPowerSeries J' K'} (hg : Through (b.comp u) (a.comp χ) g) :
    b.comp f = g := by
  have hp : Through (b.comp u) (a.comp χ) (b.comp f) := by
    constructor
    · rw [RingHom.comp_assoc, hf.1]
    · rw [← RingHom.comp_assoc, ha, RingHom.comp_assoc, hf.2]
  have hc : (a.comp χ).comp (algebraMap S E) = constantCoeff.comp (b.comp u) := by
    rw [← hg.2, RingHom.comp_assoc, hg.1]
  exact (existsUnique _ _ hc).unique hp hg

end Expansion

open SAV AV Vertical Division

namespace ScalarChart.Pullback

variable {k : Type} [Field k] {G : AbVar k} {O : OriginChart G} {n : ℕ}
  {V : Family G n} {τ : Type} {T : V.B k} {U : ScalarChart (V := V) T τ}
  {s : V.Normalized O} (P : U.Pullback s)
  {E : Type} [CommRing E] [Algebra (Localization.Away U.h) E]
  [Algebra.Etale (Localization.Away U.h) E]
  {K : Type} [CommRing K] [Algebra k K] {J : Type} [Fintype J] [LinearOrder J]

/-- The lift of the actual displaced section. The point of the cover
is specified over the restriction of the full displaced argument. -/
theorem expansion (x : O.R →ₐ[k] MvPowerSeries J K) (hx : IsUnit (x P.d))
    (χ : E →+* K)
    (hχ : χ.comp (algebraMap (Localization.Away U.h) E) =
      constantCoeff.comp ((Fractions.lift P.d x hx).comp P.ψ).toRingHom) :
    ∃! f, Expansion.Through ((Fractions.lift P.d x hx).comp P.ψ).toRingHom χ f :=
  Expansion.existsUnique _ _ hχ

/-- For displacement at the origin it suffices to give the ordinary
point of the fibre. The base map automatically has the right residue
and extends to the localization. -/
theorem expansion_at_origin (x : O.R →ₐ[k] MvPowerSeries J K)
    (hx : ∀ a, constantCoeff (x a) = algebraMap k K (O.origin a))
    (χ : E →+* K) (hχ : χ.comp (algebraMap (Localization.Away U.h) E) =
      (algebraMap k K).comp U.centre.toRingHom) :
    ∃ hd : IsUnit (x P.d),
      ∃! f, Expansion.Through ((Fractions.lift P.d x hd).comp P.ψ).toRingHom χ f := by
  have hd : IsUnit (x P.d) := by
    rw [isUnit_iff_constantCoeff, hx]
    exact (isUnit_iff_ne_zero.mpr P.regular).map _
  have h : constantCoeff.comp (Fractions.lift P.d x hd).toRingHom =
      (algebraMap k K).comp
        (Fractions.lift P.d O.origin (isUnit_iff_ne_zero.mpr P.regular)).toRingHom := by
    apply IsLocalization.ringHom_ext (Submonoid.powers P.d)
    ext a
    change constantCoeff (Fractions.lift P.d x hd (algebraMap _ _ a)) =
      algebraMap k K (Fractions.lift P.d O.origin _ (algebraMap _ _ a))
    rw [Fractions.lift_apply, Fractions.lift_apply, hx]
  refine ⟨hd, P.expansion x hd χ ?_⟩
  rw [hχ, ← P.centre]
  exact RingHom.ext fun a => (RingHom.congr_fun h (P.ψ a)).symm

end ScalarChart.Pullback
end
end SectionConjecture.LogBound.TorusCharts
