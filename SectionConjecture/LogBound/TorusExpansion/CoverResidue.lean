import SectionConjecture.LogBound.TorusExpansion.ReturnResidue
import SectionConjecture.LogBound.TorusCharts.TranslatedCover
import SectionConjecture.LogBound.MarkedCharts.ReturnLift

/-!
# The scalar residue along the translated marking cover

Use a connected family of complex points through a specified lift
over zero. Only the torus displacement has to stay in the inverse
chart disc. The embedding of the ground field is then automatic.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TorusCharts.ScalarChart.Pullback

open SAV AV Vertical TorusExpansion MvPowerSeries
open OAI.NumberTheory.Transcendence OAI.NumberTheory.RankCircuits.EC

variable {k : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
    {G : AbVar k} {n h : ℕ} {V : Family G n} {O : OriginChart G}
    {T : V.B k} {τ : Type} {U : ScalarChart (V := V) T τ}
    {s : V.Normalized O} (P : U.Pullback s)
    {A : Type} [CommRing A] [Algebra (Localization.Away U.h) A]
    {S : Type} [TopologicalSpace S] [PreconnectedSpace S]

set_option maxHeartbeats 400000 in
theorem cover_residue (z : Fin h → (Localization.Away U.h))
    (het : (MvPolynomial.eval₂Hom (algebraMap k (Localization.Away U.h)) z).Etale)
    (F : (Localization.Away U.h) →ₐ[k] MvPowerSeries (Fin h) k)
    (hz : ∀ a, constantCoeff (F a) = U.centre a)
    (hF : ∀ i, F (z i) = MvPowerSeries.C (U.centre (z i)) + X i)
    (ψ : k →+* ℂ) {r : Fin h → ℝ}
    (hu : ∀ a, (World.inf (RingEquiv.refl ℂ)).Converges r (MvPowerSeries.map ψ (F a)))
    (q : S → P.Cover A →+* ℂ) (cq : ∀ a, Continuous fun t => q t a)
    (s₀ : S) (x₀ : Sol P.zeroPoint (P.Cover A))
    (start : q s₀ = ψ.comp x₀.toRingHom)
    (small : ∀ t, (fun i => q t (P.fromSpread A (algebraMap (Localization.Away U.h) A (z i))) -
      ψ (U.centre (z i))) ∈ (World.inf (RingEquiv.refl ℂ)).disc r)
    (t : S) (x : Fin h → ℂ)
    (endpoint : ∀ i, q t (P.fromSpread A (algebraMap (Localization.Away U.h) A (z i))) =
      ψ (U.centre (z i)) + x i) :
    x ∈ (World.inf (RingEquiv.refl ℂ)).disc r ∧ ∀ a, ((q t).comp (P.fromSpread A)) (algebraMap (Localization.Away U.h) A a) =
      (World.inf (RingEquiv.refl ℂ)).sum (MvPowerSeries.map ψ (F a)) x := by
  let f (u : S) := ((q u).comp (P.fromSpread A)).comp (algebraMap (Localization.Away U.h) A)
  have cf (a : (Localization.Away U.h)) : Continuous fun u => f u a := cq _
  have h₀ (a : (Localization.Away U.h)) : f s₀ a = ψ (U.centre a) := by
    change q s₀ (P.fromSpread A (algebraMap (Localization.Away U.h) A a)) = _
    rw [start, RingHom.comp_apply]
    exact congrArg ψ ((P.fibreEquiv A x₀).commutes a)
  have base (u : S) (a : k) : f u (algebraMap k (Localization.Away U.h) a) = ψ a := by
    have he := MarkedCharts.constant_field (fun t => (f t).comp (algebraMap k (Localization.Away U.h)))
      (fun b => cf _) u s₀
    exact (RingHom.congr_fun he a).trans
      ((h₀ _).trans (congrArg ψ (U.centre.commutes a)))
  let y (u : S) (i : Fin h) := f u (z i) - ψ (U.centre (z i))
  have hy : y s₀ = 0 := funext fun i => sub_eq_zero.mpr (h₀ _)
  have eq : y t = x := by
    funext i
    change q t (P.fromSpread A (algebraMap (Localization.Away U.h) A (z i))) - _ = _
    rw [endpoint, add_sub_cancel_left]
  have res := scalar_return_residue U.centre F hz z het hF ψ hu y
    (fun i => (cf _).sub continuous_const) small s₀ hy f cf h₀ base
    (fun u i => (add_sub_cancel _ _).symm) t
  rw [← eq]
  exact ⟨small t, res⟩

end SectionConjecture.LogBound.TorusCharts.ScalarChart.Pullback
