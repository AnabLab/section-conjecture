import SectionConjecture.LogBound.TorusExpansion.UniformBaseGauss
import OAI.NumberTheory.Transcendence.AffineSol
import OAI.NumberTheory.ShaAV.Analytic.Lipschitz
import Mathlib.Topology.UnitInterval

/-!
# A short base path from the origin to a sampled point

Evaluate the full localized expansion along the radial segment of
the specified complex time. Impose a fixed finite list of tests on
the entire path, for all places and all admissible expansions.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TorusExpansion

open MvPowerSeries OAI.NumberTheory.RankCircuits.EC OAI.NumberTheory.Transcendence
open Filter Topology

private theorem radial_path {E : Type} [CommRing E] [Algebra ℤ E] (F : E →+* PowerSeries ℂ)
    {r : ℝ} (hc : ∀ a, (World.inf (RingEquiv.refl ℂ)).Converges (fun _ => r) (F a))
    (y : Unit → ℂ) (hy : ‖y ()‖ < r) :
    ∃ p : C(unitInterval, (Sol (algebraMap ℤ ℂ)) E), (p 0).toRingHom = constantCoeff.comp F ∧
      (∀ a, p 1 a = (World.inf (RingEquiv.refl ℂ)).sum (F a) y) ∧
      ∀ t, ∃ z ∈ (World.inf (RingEquiv.refl ℂ)).disc (fun _ : Unit => r), ∀ a, p t a = (World.inf (RingEquiv.refl ℂ)).sum (F a) z := by
  let z (t : unitInterval) (i : Unit) := (t.val : ℂ) * y i
  have hz (t) : z t ∈ (World.inf (RingEquiv.refl ℂ)).disc (fun _ => r) := by
    intro i
    cases i
    change ‖(t.val : ℂ) * y ()‖ < r
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg t.property.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) t.property.2).trans_lt hy
  let q (t : unitInterval) : E →+* ℂ :=
    { toFun := fun a => (World.inf (RingEquiv.refl ℂ)).sum (F a) (z t)
      map_zero' := by rw [map_zero, World.sum_zero]
      map_one' := by rw [map_one, World.sum_one]
      map_add' := fun a b => by rw [map_add, (hc a).sum_add (hc b) (hz t)]
      map_mul' := fun a b => by rw [map_mul, (hc a).sum_mul (hc b) (hz t)] }
  let p (t) : (Sol (algebraMap ℤ ℂ)) E := ⟨q t, fun a => DFunLike.congr_fun
    (Subsingleton.elim ((q t).comp (algebraMap ℤ E)) (algebraMap ℤ ℂ)) a⟩
  have cont : Continuous p := by
    refine (Sol.continuous_iff _).mpr fun a => ?_
    change Continuous fun t => (World.inf (RingEquiv.refl ℂ)).sum (F a) (z t)
    apply continuous_iff_continuousAt.mpr
    intro t
    exact ((hc a).analytic.analyticAt (hz t)).limit (l := 𝓝 t) (u := z)
      (fun i => (show Continuous (fun v => z v i) by unfold z; fun_prop).continuousAt)
  refine ⟨⟨p, cont⟩, RingHom.ext fun a => ?_, fun a => ?_, fun t => ⟨z t, hz t, fun _ => rfl⟩⟩
  · change (World.inf (RingEquiv.refl ℂ)).sum (F a) (z 0) = constantCoeff (F a)
    rw [show z 0 = 0 by funext i; simp [z], World.sum_apply_zero]
  · change (World.inf (RingEquiv.refl ℂ)).sum (F a) (z 1) = _
    rw [show z 1 = y by funext i; simp [z]]

variable {k A σ : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
    [CommRing A] [Algebra k A] {d : A} {u : σ → A} {r : ℝ}

set_option maxHeartbeats 400000 in
theorem uniform_base_path (gen : Algebra.adjoin k (Set.range u) = ⊤)
    (χ : A →ₐ[k] k) (hd : χ d ≠ 0) (o : (Localization.Away d) →+* k) (ho : ∀ a, o ((algebraMap A (Localization.Away d)) a) = χ a)
    (hr : 0 < r) (M : ℝ) (T : Finset (Localization.Away d)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ s : ℝ, 0 < s ∧ s ≤ r ∧ ∀ (ψ : k →+* ℂ) (F : (Localization.Away d) →+* PowerSeries ℂ),
      (∀ a, F ((algebraMap A (Localization.Away d)) (algebraMap k A a)) = C (ψ a)) →
      (∀ a, constantCoeff (F ((algebraMap A (Localization.Away d)) a)) = ψ (χ a)) →
      (∀ j, (World.inf (RingEquiv.refl ℂ)).Gauss (fun _ => r) (F ((algebraMap A (Localization.Away d)) (u j))) M) →
      ∀ y : Unit → ℂ, ‖y ()‖ < s →
      ∃ p : C(unitInterval, (Sol (algebraMap ℤ ℂ)) (Localization.Away d)), (p 0).toRingHom = ψ.comp o ∧
        (∀ a, p 1 a = (World.inf (RingEquiv.refl ℂ)).sum (F a) y) ∧
        ∀ t, ∀ a ∈ T, dist (p t a) (ψ (o a)) < δ := by
  let I := {x : (k →+* ℂ) × ((Localization.Away d) →+* PowerSeries ℂ) //
    (∀ a, x.2 ((algebraMap A (Localization.Away d)) (algebraMap k A a)) = C (x.1 a)) ∧
    (∀ a, constantCoeff (x.2 ((algebraMap A (Localization.Away d)) a)) = x.1 (χ a)) ∧
    (∀ j, (World.inf (RingEquiv.refl ℂ)).Gauss (fun _ => r) (x.2 ((algebraMap A (Localization.Away d)) (u j))) M)}
  let ψ (i : I) := i.val.1
  let F (i : I) := i.val.2
  have eq (i : I) : constantCoeff.comp (F i) = (ψ i).comp o := by
    apply IsLocalization.ringHom_ext (Submonoid.powers d)
    refine RingHom.ext fun a => ?_
    change constantCoeff (F i ((algebraMap A (Localization.Away d)) a)) = ψ i (o ((algebraMap A (Localization.Away d)) a))
    rw [ho]
    exact i.property.2.1 a
  obtain ⟨b, hb, le, bound⟩ := uniform_base_gauss gen χ hd ψ F
    (fun i => i.property.1) (fun i => i.property.2.1) hr (fun i => i.property.2.2)
  obtain ⟨s, hs, le', close⟩ := uniform_base_tests ψ o F
    (fun i a => RingHom.congr_fun (eq i) a) hb bound T hδ
  refine ⟨s, hs, le'.trans le, fun τ f hc hz hu y hy => ?_⟩
  let i : I := ⟨(τ, f), hc, hz, hu⟩
  have conv (a) : (World.inf (RingEquiv.refl ℂ)).Converges (fun _ => s) (f a) :=
    (((bound a).choose_spec i).restrict (fun _ => le')).converges
  obtain ⟨p, start, last, read⟩ := radial_path f conv y hy
  refine ⟨p, start.trans (eq i), last, fun t a ha => ?_⟩
  obtain ⟨z, h, atZ⟩ := read t
  rw [atZ]
  exact close i z h a ha

end SectionConjecture.LogBound.TorusExpansion
