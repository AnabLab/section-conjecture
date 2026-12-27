import SectionConjecture.LogBound.SeedEstimates.HallColumns

/-!
# The arithmetic columns at a prescribed endpoint

Trmark 164–220 and trcal 193–258. A reference neighbourhood can
require a specific point of the chart over the issued foot. Lift the
passive ray backwards from that point. The simultaneous comparison at
the algebraic centre applies at the resulting initial point.
-/

set_option autoImplicit false

noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems HodgeBounds Transport PeriodCalibration MarkedCharts
open DiagramBounds FourierGates VolumeComparison Puiseux MovingGates HallFrames Specialize
open Matrix
open scoped Grid Alphabet

variable {H : Hall} {T : Type} [TopologicalSpace T] {π : T → H.Pt}
    {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}

/-- No condition on the initial embedding of the ground field is needed.
The endpoint determines it along the connected ray. -/
theorem ray_to_foot {b : TensorBand} {w : Wire b ℓ σ}
    (wet : w.Wet) (x : Circle) (base : w.S.A ≃+* H.A) (cov : IsCoveringMap π) (t : T)
    (atFoot : (π t).toRingHom.comp base.toRingHom = foot wet x) :
    ∃ μ : unitInterval → T, Continuous μ ∧ μ 1 = t ∧
      (π (μ 0)).toRingHom.comp base.toRingHom = σ.comp w.M.q ∧
      ∀ z j, π (μ z) (base (w.U.u j)) = σ (w.M.q (w.U.u j)) +
        subPt w.s σ (((z : ℝ) : ℂ) • w.palette (pair x 1)) (some j) := by
  let p (z : unitInterval) := (baseRay wet x z).comp base.symm.toRingHom
  have cont (f : H.A) : Continuous fun z => p z f := baseRay_continuous wet x _
  have last : p 1 = (π t).toRingHom := by
    apply RingHom.ext
    intro r
    change baseRay wet x 1 (base.symm r) = _
    rw [baseRay_one, ← atFoot]
    change π t (base (base.symm r)) = _
    rw [base.apply_symm_apply]
    rfl
  have fixed (z : unitInterval) (a : H.E) :
      p z (algebraMap H.E H.A a) = algebraMap H.E ℂ a := by
    refine Eq.trans (b := p 1 (algebraMap H.E H.A a)) ?_
      ((RingHom.congr_fun last _).trans ((π t).commutes a))
    exact isPreconnected_univ.constant_of_mapsTo
      (Set.finite_range (fun g : H.E →ₐ[ℚ] ℂ => g a)).isDiscrete
      (cont (algebraMap H.E H.A a)).continuousOn
      (fun z _ => ⟨((p z).comp (algebraMap H.E H.A)).toRatAlgHom, rfl⟩)
      (Set.mem_univ z) (Set.mem_univ 1)
  let r (z : unitInterval) : H.Pt := ⟨p z, fixed z⟩
  have hr : Continuous r := (Sol.continuous_iff _).mpr cont
  have he : r (unitInterval.symm 0) = π t := by
    rw [unitInterval.symm_zero]
    exact Sol.ext (RingHom.congr_fun last)
  obtain ⟨v, hv, h₀⟩ := cov.exists_path_lifts
    ⟨r ∘ unitInterval.symm, hr.comp unitInterval.continuous_symm⟩ t he
  let μ := v ∘ unitInterval.symm
  have lift (z) : (π (μ z)).toRingHom.comp base.toRingHom = baseRay wet x z := by
    have hit : π (μ z) = r z := by
      change (π ∘ v) (unitInterval.symm z) = _
      rw [hv]
      exact congrArg r (unitInterval.symm_symm z)
    rw [hit]
    apply RingHom.ext
    intro a
    change baseRay wet x z (base.symm (base a)) = _
    rw [base.symm_apply_apply]
  refine ⟨μ, v.continuous.comp unitInterval.continuous_symm, ?_,
    (lift 0).trans (baseRay_zero wet x), fun z j =>
      (RingHom.congr_fun (lift z) _).trans (baseRay_coord wet x z j)⟩
  simp only [μ, Function.comp_apply, unitInterval.symm_one, h₀]

namespace Letters

variable {C : Cage H} {I : Type} [DecidableEq I] [Fintype I]
    {X : ArithmeticSystem 2 C.W I} {h : X.Integral}
    {P : MarkedLines T}
    (p : Placement C P (fun t => (π t).toRingHom))
    {levels : ∀ n : ℕ, Torsor C.W.A (GL I (ZMod (2 ^ n)))}
    (full : ∀ n, LevelTorsors.IsFrameTorsor h.onAnchorZ n (levels n))
    (B : MarkedBlock P I)
    (cusp : C.cusp) (large : C.large)


variable {K : Region}
    {w : Wire { I := { α := I, dec := inferInstance, fin := inferInstance }, R := K } ℓ σ}
    {u : w.Letters} {level : ℕ}

set_option maxHeartbeats 400000 in
/-- Use the column table for every initial sheet. The returned
frame now sits over the exact point used in the price comparison. -/
theorem columns_at_foot (wet : w.Wet) (a : u.Program) (x : Circle)
    (name : I → B.gen.Name) (cov : IsCoveringMap π)
    (shown : (p.block (chosen full) B cusp large).ShownOn Set.univ
      (fun t => (π t).toRingHom) (p.frames (chosen full) B cusp large))
    {β : H.A →+* qbar} {v : (p.block (chosen full) B cusp large).Notes}
    (e : w.M.F.A →+* levels level) (d : GL I (ZMod (2 ^ level)) →* w.M.G)
    (orig : w.S.A ≃+* H.A)
    (origin : β.comp orig.toRingHom = w.M.q)
    (sound : ∀ t, (π t).toRingHom = σ.comp β →
      (p.block (chosen full) B cusp large).MatchesFrame v β σ t
        (p.frames (chosen full) B cusp large))
    (base_e : ∀ f, e (Jet.origin w.S.C w.M.F f) =
      (p.block (chosen full) B cusp large).baseMap level (orig f))
    (coord_e : e (Jet.coord w.S.C w.M.F) = (p.block (chosen full) B cusp large).coord level)
    (push : ∀ g (y : levels level →+* ℂ),
      w.M.F.push (d g) (y.comp e) = ((levels level).push g y).comp e)
    (size : K.len ≤ level)
    (reduce : a.down.comp d = LevelTorsors.reduce size)
    (zero : ∀ i, w.r.arc (a.pos i).succ = 0)
    (aux : ∀ i, orig (w.r.centre (a.pos i).succ) = C.aux)
    (selected : I → levels level →+* qbar)
    (lies : ∀ i, (p.block (chosen full) B cusp large).Lies (selected i) β (β C.aux))
    (marked : ∀ i f, selected i (e f) = ((w.γ (a.pos i).succ).1 f).coeff 0)
    (col : ∀ i, a.col i = fun j =>
      ZMod.castHom (pow_dvd_pow 2 size) (Word K) (v level (selected i) (name i) j))
    (t : T) (atFoot : (π t).toRingHom.comp orig.toRingHom = foot wet x) :
    ∃ R : u.Frames wet a x B t,
      R.fr = (fun y => ((full level).tag.frame (p.mark y)).toRingHom.comp e) ∧
      u.Columns wet R name := by
  obtain ⟨μ, hm, last, start, coords⟩ := ray_to_foot wet x orig cov t atFoot
  have he : (π (μ 0)).toRingHom = σ.comp β := by
    apply RingHom.ext
    intro r
    obtain ⟨a, rfl⟩ := orig.surjective r
    exact RingHom.congr_fun (start.trans (congrArg σ.comp origin.symm)) a
  exact frames_columns_of_matchesFrame (p.block (chosen full) B cusp large) name wet a x e d
    orig.toRingHom μ hm last (fun _ => Set.mem_univ _) shown he origin
    (fun _ => (p.cont _).comp hm) coords (sound _ he) base_e coord_e push size reduce zero
    aux selected lies marked col

end Letters
end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire
