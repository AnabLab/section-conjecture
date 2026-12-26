module

public import SectionConjecture.LogBound.MovingGates.Priced
import OAI.AlgebraicGeometry.ZilberPink.Transport.LocalStep.Convergence
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.VerticalDerivative
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.ScalarChange

/-!
# Thin image for two marked vertices over the same base

Apply Arithmetic estimates K.3.3 on the given torsor and frame.
The circle and analytic arc are not fixed when the rank constant
is chosen. Only the two actual markings have to share their base.
-/

set_option autoImplicit false

public noncomputable section

namespace SectionConjecture.LogBound.MovingGates

open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds VolumeComparison
open OAI.AlgebraicGeometry.ZilberPink.Transport Adapter
open Puiseux MarkedSystems Filter
open scoped Topology Matrix.Norms.L2Operator

variable {A G : Type} [CommRing A] [Algebra ℚ A] [Algebra.Smooth ℚ A]
    [Group G] [Fintype G] {C : PuncturedLineData A} {F : Torsor C.B G}
    {P : Pool} {σ : qbar →+* ℂ}

/-- Use the specified embedding of the algebraic numbers on the arc. -/
private theorem pointAt (σ : qbar →+* ℂ) {a : ℂ → A →+* ℂ}
    (ha : ∀ᶠ z in 𝓝 0, ∀ t, AnalyticAt ℂ (fun y => a y t) z) :
    ∃ b : A →+* qbar, ∀ᶠ z in 𝓝 0, ∀ t, IsAlgebraic ℚ t → a z t = σ (b t) := by
  obtain ⟨b, hb⟩ := LocalStep.point ha
  let f : qbar →ₐ[ℚ] qbar := σ.toRatAlgHom.codRestrict qbar.toSubalgebra
    (fun x => mem_algebraicClosure_iff.mpr
      (IsAlgebraic.algHom σ.toRatAlgHom (Algebra.IsAlgebraic.isAlgebraic x)))
  let e := AlgEquiv.ofBijective f (Algebra.IsAlgebraic.algHom_bijective f)
  refine ⟨e.symm.toAlgHom.toRingHom.comp b, ?_⟩
  filter_upwards [hb] with z hz t ht
  exact (hz t ht).trans (congrArg Subtype.val (e.apply_symm_apply (b t))).symm

omit [Algebra ℚ A] [Algebra.Smooth ℚ A] in
private theorem read_step {X : Type} [Fintype X] [DecidableEq X]
    (k : Jet.Kit C F) (ρ : G → Equiv.Perm X) (D m : ℕ)
    {p q : F →+* PuiseuxField} {x : Place}
    (hp : ∀ y, Absolute σ x (p y)) (hq : ∀ y, Absolute σ x (q y))
    {a b : F →+* ℂ} (ea : ∀ y, a y = eval σ x (p y))
    (eb : ∀ y, b y = eval σ x (q y)) :
    evalM σ x (Jet.step C F k HahnSeries.C ρ p q true D m) =
      Jet.step C F k σ ρ a b true D m := by
  let U := absoluteRing σ x
  let ι := HahnSeries.C.codRestrict U (fun _ => absolute_C _)
  let p' := p.codRestrict U hp
  let q' := q.codRestrict U hq
  let g := Jet.step C F k ι ρ p' q' true D m
  have eq : g.map U.subtype = Jet.step C F k HahnSeries.C ρ p q true D m := Jet.step_map ..
  have ec : (evalRingHom σ x).comp ι = σ := RingHom.ext fun _ => eval_C _
  have ep : (evalRingHom σ x).comp p' = a := RingHom.ext fun y => (ea y).symm
  have eq' : (evalRingHom σ x).comp q' = b := RingHom.ext fun y => (eb y).symm
  rw [← eq]
  change (Jet.step C F k ι ρ p' q' true D m).map (evalRingHom σ x) = _
  rw [Jet.step_map, ec, ep, eq']

/-- A common clip bound for every pair of priced markings over one
base. The proof even permits arcs with algebraic initial parameter. -/
theorem clip_steps {fr : Jet.Diagonal F} (laws : fr.Laws) :
    ∃ L : ℕ, ∀ {P : Pool} {p q : F →+* PuiseuxField},
      Priced P p → Priced P q →
      (∀ a, p (Jet.origin C F a) = q (Jet.origin C F a)) →
      ∀ {X : Type} [Fintype X] [DecidableEq X] (ρ : G →* Equiv.Perm X)
        (D m : ℕ) (σ : qbar →+* ℂ) (γ : ℂ → Place),
        AnalyticAt ℂ γ 0 → P.Wet σ (γ 0) →
        ∀ (t : ℕ) (z : ℂ),
          D * (∑ i ∈ Finset.Icc 1 t, z^i • tcoeff
            (fun y => evalM σ (γ y) (Jet.step C F fr.kit HahnSeries.C ρ p q true D m))
            0 i).rank ≤ L * (1+t) * Fintype.card (X × Fin D) := by
  obtain ⟨L, thin⟩ := Jet.Thin.of_prerequisites C F fr.kit
  refine ⟨L, ?_⟩
  intro P p q hp hq same X _ _ ρ D m σ γ an wet t z
  obtain ⟨a, ha, ea⟩ := hp.track an wet
  obtain ⟨b, hb, eb⟩ := hq.track an wet
  obtain ⟨c, hc⟩ := pointAt σ (a := fun y => (a y).comp (Jet.origin C F))
    (ha.mono fun _ h x => h _)
  obtain ⟨_, -, bound⟩ := thin c (laws.ready c) σ ρ D m t (a 0) (b 0)
  have e : (fun y => evalM σ (γ y) (Jet.step C F fr.kit HahnSeries.C ρ p q true D m))
      =ᶠ[𝓝 0] (fun y => Jet.step C F fr.kit σ ρ (a y) (b y) true D m) := by
    filter_upwards [ea, eb, an.continuousAt.eventually (LocalStep.wet_nbhd wet)] with y h₁ h₂ hy
    exact read_step fr.kit ρ D m (fun u => (hp.interior hy u).1)
      (fun u => (hq.interior hy u).1) h₁ h₂
  simp_rw [tcoeff_congr e]
  rw [Fintype.card_prod, Fintype.card_fin, ← mul_assoc, mul_comm _ D]
  apply Nat.mul_le_mul_left
  refine (bound a b ha.self_of_nhds hb.self_of_nhds rfl rfl ?_).2.2 z
  filter_upwards [hc, ea, eb] with y hy a' b'
  refine ⟨fun x hx => hy x (hx rfl), fun i => ?_⟩
  rw [a', b', same]

end SectionConjecture.LogBound.MovingGates
