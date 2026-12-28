import SectionConjecture.LogBound.SeedEstimates.SampleExpansion
import OAI.NumberTheory.Transcendence.Geo.An.Etale
import OAI.NumberTheory.ShaAV.Analytic.Lipschitz

/-!
# Identifying the analytic residue by continuation from the centre

On a connected family of returns, it is enough to compare the scalar
coordinates, the chosen embedding of constants and the initial point.
Étaleness separates the possible branches of the scalar chart.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TorusExpansion

open Filter Topology AlgebraicGeometry OAI.NumberTheory.Transcendence
open MvPowerSeries OAI.NumberTheory.RankCircuits.EC

variable {E k S : Type} [CommRing E] [Field k] [Algebra k E] {h : ℕ}
    [TopologicalSpace S] [PreconnectedSpace S]

set_option maxHeartbeats 400000 in
theorem scalar_lift_unique (z : Fin h → E)
    (het : (MvPolynomial.eval₂Hom (algebraMap k E) z).Etale)
    (f g : S → E →+* ℂ)
    (hf : ∀ a, Continuous fun t => f t a) (hg : ∀ a, Continuous fun t => g t a)
    (base : ∀ t a, f t (algebraMap k E a) = g t (algebraMap k E a))
    (coords : ∀ t i, f t (z i) = g t (z i))
    (s : S) (hs : f s = g s) : f = g := by
  let m := MvPolynomial.eval₂Hom (algebraMap k E) z
  have : Etale (Sp.map m) := HasRingHomProperty.Spec_iff.mpr het
  have he : (Sp.map m).pt ∘ (fun t => Sp.pt (f t)) =
      (Sp.map m).pt ∘ (fun t => Sp.pt (g t)) := by
    funext t
    have eq : (f t).comp m = (g t).comp m := by
      apply MvPolynomial.ringHom_ext'
      · apply RingHom.ext
        intro a
        simp only [RingHom.comp_apply, m, MvPolynomial.eval₂Hom_C, base]
      · intro i
        simp only [RingHom.comp_apply, m, MvPolynomial.eval₂Hom_X', coords]
    simp only [Function.comp_apply, Sp.map_pt, Sp.toRingHom_pt, eq]
  have sep : IsSeparatedMap ((Sp.map m).pt : (Sp E).pt ℂ → _) :=
    (Sp.map m).isSeparatedMap_pt
  have same := sep.eq_of_comp_eq (Sp.map m).isLocalHomeomorph_pt.isLocallyInjective
    (Sp.continuous_pt hf) (Sp.continuous_pt hg) he s (by rw [hs])
  funext t
  have e := congrArg (fun p : (Sp E).pt ℂ => p.toRingHom) (congrFun same t)
  simpa only [Sp.toRingHom_pt] using e

omit [PreconnectedSpace S] in
theorem continuous_sum {J : Type} [Finite J] {r : J → ℝ} {F : MvPowerSeries J ℂ}
    (hc : (World.inf (RingEquiv.refl ℂ)).Converges r F) (y : S → J → ℂ)
    (cont : ∀ i, Continuous fun t => y t i) (hy : ∀ t, y t ∈ (World.inf (RingEquiv.refl ℂ)).disc r) :
    Continuous fun t => (World.inf (RingEquiv.refl ℂ)).sum F (y t) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  exact (hc.analytic.analyticAt (hy t)).limit (l := 𝓝 t) (u := y)
    (fun i => (cont i).continuousAt)

set_option maxHeartbeats 400000 in
/-- Composing a family of marking-cover points with the scalar map
gives the `q` in this statement. -/
theorem scalar_return_residue (χ : E →ₐ[k] k) (F : E →ₐ[k] MvPowerSeries (Fin h) k)
    (hz : ∀ a, constantCoeff (F a) = χ a) (z : Fin h → E)
    (het : (MvPolynomial.eval₂Hom (algebraMap k E) z).Etale)
    (hF : ∀ i, F (z i) = C (χ (z i)) + X i)
    (ψ : k →+* ℂ) {r : Fin h → ℝ}
    (hu : ∀ a, (World.inf (RingEquiv.refl ℂ)).Converges r (MvPowerSeries.map ψ (F a)))
    (y : S → Fin h → ℂ) (cont : ∀ i, Continuous fun t => y t i)
    (hy : ∀ t, y t ∈ (World.inf (RingEquiv.refl ℂ)).disc r) (s : S) (hs : y s = 0)
    (q : S → E →+* ℂ) (cq : ∀ a, Continuous fun t => q t a)
    (start : ∀ a, q s a = ψ (χ a)) (base : ∀ t a, q t (algebraMap k E a) = ψ a)
    (coords : ∀ t i, q t (z i) = ψ (χ (z i)) + y t i) :
    ∀ t a, q t a = (World.inf (RingEquiv.refl ℂ)).sum (MvPowerSeries.map ψ (F a)) (y t) := by
  let u := (MvPowerSeries.map ψ).comp F.toRingHom
  have conv : ∀ a, (World.inf (RingEquiv.refl ℂ)).Converges r (u a) := hu
  let g : S → E →+* ℂ := fun t => constantCoeff.comp (recenterHom conv (hy t))
  have hg (t : S) (a : E) : g t a = (World.inf (RingEquiv.refl ℂ)).sum (MvPowerSeries.map ψ (F a)) (y t) :=
    ((hu a).analytic.analyticAt (hy t)).constantCoeff_seriesAt
  have cg (a : E) : Continuous fun t => g t a := by
    simp only [hg]
    exact continuous_sum (hu a) y cont hy
  have hres (t : S) := sample_residue χ F z hF ψ (hy t) (g t) (hg t)
  have he : q s = g s := by
    apply RingHom.ext
    intro a
    rw [start, hg, hs, (World.inf (RingEquiv.refl ℂ)).sum_apply_zero, constantCoeff_map, hz]
  have eq := scalar_lift_unique z het q g cq cg
    (fun t a => (base t a).trans ((hres t).1 a).symm)
    (fun t i => (coords t i).trans ((hres t).2 i).symm) s he
  rw [eq]
  exact hg

end SectionConjecture.LogBound.TorusExpansion
