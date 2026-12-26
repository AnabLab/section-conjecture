import OAI.AlgebraicGeometry.ZilberPink.Coefficients.Basic
import OAI.NumberTheory.Transcendence.MixedTate.AV.Exp
import OAI.NumberTheory.Transcendence.MixedTate.AV.Dual
import OAI.NumberTheory.Transcendence.Proofs.PeriodsAndApproximation
import OAI.NumberTheory.Transcendence.Geo.SA.Points
import OAI.NumberTheory.Transcendence.Geo.SA.Scheme
import OAI.NumberTheory.Transcendence.Geo.SA.TopologyStep
import OAI.NumberTheory.Transcendence.Geo.SA.Quantifier
import OAI.NumberTheory.Transcendence.Eff.QE

/-!
# Bounded logarithms over a compact abelian variety

On a small semialgebraic open, choose a bounded local inverse of the
exponential. On each connected piece of its preimage the given logarithm
differs by a fixed period. Compactness and semialgebraicity make both covers finite.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems Geo OAI.AlgebraicGeometry.ZilberPink
open Set Topology

namespace SectionConjecture.LogBound.AbelianPanel

section Cover

variable {V : Type} [NormedAddCommGroup V] {Y : Type} [AddCommGroup Y] [TopologicalSpace Y]
    {f : V →+ Y} {X : Type} [TopologicalSpace X]

private lemma bounded_on_branch [PreconnectedSpace X] (hf : IsCoveringMap f)
    {w u : X → V} (hw : Continuous w) (hu : Continuous u)
    (he : ∀ t, f (w t) = f (u t)) {B : ℝ} (hb : ∀ t, ‖u t‖ ≤ B) (t₀ : X) :
    ∃ C : ℝ, ∀ t, ‖w t‖ ≤ C := by
  have h (t : X) : f (w t - u t) = 0 := by rw [map_sub, he, sub_self]
  have e := hf.const_of_comp (hw.sub hu) (fun t t' => (h t).trans (h t').symm)
  refine ⟨‖w t₀ - u t₀‖ + B, fun t => ?_⟩
  have ht : w t = w t₀ - u t₀ + u t := sub_eq_iff_eq_add.mp (e t t₀)
  rw [ht]
  exact (norm_add_le ..).trans (add_le_add le_rfl (hb t))

variable [SACoord X] [SASpace univ X]

private lemma bounded_on_piece (hf : IsCoveringMap f)
    {p : X → Prop} (hp : SA univ p)
    {w : X → V} (hw : Continuous w)
    {u : X → V} (hu : ContinuousOn u {t | p t})
    (he : ∀ t, p t → f (w t) = f (u t)) {B : ℝ} (hb : ∀ t, p t → ‖u t‖ ≤ B) :
    ∃ C : ℝ, ∀ t, p t → ‖w t‖ ≤ C := by
  have : SA.QE := @Effective.DNF.assemblyStepQE Effective.EffQE.assemblyStep
  have := SATopology.assemblyStep
  have := SASpace.subtype hp
  obtain ⟨n, U, c⟩ := SATopology.exists_good_cover univ (Subtype p)
  have h (i : Fin n) : ∃ C : ℝ, ∀ t : U i, ‖w t.val.val‖ ≤ C := by
    by_cases a : (U i).Nonempty
    · have := (c.contractible i a).space
      exact bounded_on_branch hf (hw.comp (continuous_subtype_val.comp continuous_subtype_val))
        (hu.domRestrict.comp continuous_subtype_val)
        (fun t => he _ t.val.property) (fun t => hb _ t.val.property) ⟨a.choose, a.choose_spec⟩
    · exact ⟨0, fun t => (a ⟨_, t.property⟩).elim⟩
  choose C hC using h
  obtain ⟨M, hM⟩ := (finite_range C).bddAbove
  refine ⟨M, fun t ht => ?_⟩
  obtain ⟨i, hi⟩ := c.cover ⟨t, ht⟩
  exact (hC i ⟨_, hi⟩).trans (hM (mem_range_self i))

variable [SACoord Y] [SASpace univ Y]

private lemma bounded_inverse (hf : IsCoveringMap f) (v : V) :
    ∃ (U : Set Y) (u : Y → V) (B : ℝ), U ∈ 𝓝 (f v) ∧ SA univ (fun y => y ∈ U) ∧
      ContinuousOn u U ∧ (∀ y ∈ U, f (u y) = y) ∧ ∀ y ∈ U, ‖u y‖ ≤ B := by
  have : SA.QE := @Effective.DNF.assemblyStepQE Effective.EffQE.assemblyStep
  let e := hf.isLocalHomeomorph.localInverseAt v
  have h : f v ∈ e.source := hf.isLocalHomeomorph.apply_self_mem_localInverseAt_source
  have h' : {y | ‖e y‖ < ‖e (f v)‖ + 1} ∈ 𝓝 (f v) :=
    (e.continuousAt h).norm (gt_mem_nhds (lt_add_one _))
  obtain ⟨U, hy, hs, ho, hu⟩ := SA.exists_open univ (Filter.inter_mem (e.open_source.mem_nhds h) h')
  exact ⟨U, e, ‖e (f v)‖ + 1, ho.mem_nhds hy, hu, e.continuousOn.mono (fun _ h => (hs h).1),
    fun _ h => hf.isLocalHomeomorph.apply_localInverseAt_of_mem (hs h).1, fun _ h => (hs h).2.le⟩

/-- A continuous lift of a semialgebraic map through an additive covering of
a compact semialgebraic space has bounded image. -/
theorem bounded_lift [CompactSpace Y] (hf : IsCoveringMap f) (hs : Function.Surjective f)
    {w : X → V} (hw : Continuous w) (ha : SA univ (fun t => f (w t))) :
    ∃ C : ℝ, ∀ t, ‖w t‖ ≤ C := by
  have h (y : Y) : ∃ U : Set Y, U ∈ 𝓝 y ∧ ∃ C : ℝ, ∀ t, f (w t) ∈ U → ‖w t‖ ≤ C := by
    obtain ⟨v, rfl⟩ := hs y
    obtain ⟨U, u, B, hU, sa, cu, hu, bu⟩ := bounded_inverse hf v
    exact ⟨U, hU, bounded_on_piece hf (sa.comp ha) hw
      (cu.comp (hf.continuous.comp hw).continuousOn (fun _ h => h))
      (fun t ht => (hu _ ht).symm) (fun t ht => bu _ ht)⟩
  choose U hU C hC using h
  obtain ⟨s, hs⟩ := CompactSpace.elim_nhds_subcover U hU
  obtain ⟨M, hM⟩ := (s.finite_toSet.image C).bddAbove
  refine ⟨M, fun t => ?_⟩
  have ht : f (w t) ∈ ⋃ y ∈ s, U y := by rw [hs]; exact mem_univ _
  obtain ⟨y, hy, ht⟩ := mem_iUnion₂.mp ht
  exact (hC y t ht).trans (hM (mem_image_of_mem C hy))

end Cover

/-- The logarithm of a section on the abelian variety is bounded along
each continuous lift of a semialgebraic family of marks. -/
theorem bounded_abelian_log {H : Hall} {G : AGp (Sp H.E)} (h : G.AbVar)
    (Z : G.pt (Sp.pt (algebraMap H.E H.A)))
    {X : Type} [SACoord X] [TopologicalSpace X] [SASpace univ X] {x : X → H.Mark}
    (hx : Coefficients.SemialgebraicMark x)
    {s : (Sp H.E).pt ℂ} {w : X → G.Lie s} (hw : Continuous w)
    (he : ∀ t, (G.exp _ (w t)).val = Z.val.hom.pt (Sp.pt (H.eval (x t)))) :
    ∃ C : ℝ, ∀ t, ‖w t‖ ≤ C := by
  have := AGp.ExpTheory.assembled
  have : SA.QE := @Effective.DNF.assemblyStepQE Effective.EffQE.assemblyStep
  have : IsNoetherianRing H.A := Algebra.FiniteType.isNoetherianRing H.E H.A
  let _ : SACoord (G.pt s) := inferInstanceAs (SACoord (G.alg.π.An s))
  have : SASpace univ (G.pt s) := inferInstanceAs (SASpace univ (G.alg.π.An s))
  have := h.compact s
  refine bounded_lift (h.toGood.covering s) (h.toGood.exp_surjective s) hw ?_
  change SA univ (fun t => G.rawEquiv s (G.exp s (w t)))
  apply SA.subtype_iff.mpr
  change SA univ (fun t => (G.exp s (w t)).val)
  rw [show (fun t => (G.exp s (w t)).val) = (fun t => Z.val.hom.pt (Sp.pt (H.eval (x t)))) from
    funext he]
  exact (SA.pt Z.val.hom).comp (SA.sp_pt hx)

private lemma bounded_linear_lift {V W X : Type}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
    [FiniteDimensional ℂ W] (p : V →ₗ[ℂ] W) (hp : Function.Surjective p)
    (v : X → W) {B : ℝ} (hb : ∀ t, ‖v t‖ ≤ B) :
    ∃ u : X → V, (∃ C : ℝ, ∀ t, ‖u t‖ ≤ C) ∧ ∀ t, p (u t) = v t := by
  obtain ⟨s, hs⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hp)
  have h : Function.RightInverse s p := LinearMap.ext_iff.mp hs
  let a := s.toContinuousLinearMap
  exact ⟨s ∘ v, ⟨‖a‖ * B, fun t => (a.le_opNorm (v t)).trans
    (mul_le_mul_of_nonneg_left (hb t) (norm_nonneg a))⟩, fun t => h (v t)⟩

/-- A bounded vector in the extension with the same projection as the logarithm.
Subtracting it leaves a vector in the Lie algebra of the vector kernel. -/
theorem bounded_projection {H : Hall} {G : AGp (Sp H.E)} (h : G.AbVar)
    (E : G.VecExt) (Z : E.total.pt (Sp.pt (algebraMap H.E H.A)))
    {X : Type} [SACoord X] [TopologicalSpace X] [SASpace univ X] {x : X → H.Mark}
    (hx : Coefficients.SemialgebraicMark x)
    {s : (Sp H.E).pt ℂ} (e : ∀ t, (Sp.pt (algebraMap H.E H.A)).map (H.eval (x t)) = s)
    {w : X → E.total.Lie s} (hw : Continuous w)
    (he : ∀ t, E.total.exp s (w t) = E.total.map _ (e t) Z) :
    ∃ u : X → E.total.Lie s, (∃ B : ℝ, ∀ t, ‖u t‖ ≤ B) ∧
      (∀ t, E.p.d s (u t) = E.p.d s (w t)) ∧ (∀ t, E.p.d s (w t - u t) = 0) ∧
      ∀ t, E.total.exp s (w t - u t) = E.total.map _ (e t) Z - E.total.exp s (u t) := by
  have := AGp.ExpTheory.assembled
  obtain ⟨B, hb⟩ := bounded_abelian_log (s := s) h (E.p.pt _ Z) hx
    ((E.p.d s).continuous_of_finiteDimensional.comp hw) (by
      intro t
      rw [Function.comp_apply, ← AGp.pt_exp, he, E.p.naturality]
      rfl)
  obtain ⟨u, hu, hpu⟩ := bounded_linear_lift (E.p.d s) (E.seq.surj_d s) _ hb
  exact ⟨u, hu, hpu, fun t => by rw [map_sub, hpu, Function.comp_apply, sub_self],
    fun t => by rw [map_sub, he]⟩

end SectionConjecture.LogBound.AbelianPanel
