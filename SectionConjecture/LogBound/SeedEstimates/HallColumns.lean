import SectionConjecture.LogBound.MarkedCharts.HallChosenFrames
import SectionConjecture.LogBound.SeedEstimates.HallMotion
import SectionConjecture.LogBound.SeedEstimates.WireArithmeticColumns

/-!
# Horizontal columns in the chart of the full punctured line

For trmark 164–220 and trcal 193–258 use the same frame comparison
over the whole issued ray and the same named sections at its two ends.
-/

set_option autoImplicit false

noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire.Letters

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems HodgeBounds Transport PeriodCalibration MarkedCharts
open DiagramBounds FourierGates VolumeComparison Puiseux MovingGates HallFrames
open Matrix
open scoped Grid Alphabet

variable {H : Hall} {C : Cage H} {I : Type} [DecidableEq I] [Fintype I]
    {X : ArithmeticSystem 2 C.W I} {h : X.Integral}
    {T : Type} [TopologicalSpace T] {π : T → H.Pt} {J : Hall} {P : MarkedLines T}
    (p : Placement C P (fun t => (π t).toRingHom))
    {levels : ∀ n : ℕ, Torsor C.W.A (GL I (ZMod (2 ^ n)))}
    (full : ∀ n, LevelTorsors.IsFrameTorsor h.onAnchorZ n (levels n))
    (B : MarkedBlock P I)
    (cusp : C.cusp) (large : C.large)


variable {K : Region} {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
    {w : Wire { I := { α := I, dec := inferInstance, fin := inferInstance }, R := K } ℓ σ}
    {u : w.Letters} {level : ℕ}

set_option maxHeartbeats 400000 in
/-- A covering chart can be the full base itself. Retain the given
embedding and the same arithmetic notes at the expansion point. -/
theorem hall_columns (wet : w.Wet) (a : u.Program) (x : Circle)
    (name : I → B.gen.Name) (v₀ : MarkedSystems.Hom H J) (cov : IsCoveringMap (v₀.pt ∘ π))
    (betti : ∀ y z q, GeneralLinearGroup.map (algebraMap ℤ ℚ) (B.change y z q) =
      X.shift (p.mark y) (p.mark z) (p.mark_eq y z q))
    {β : H.A →+* qbar} {v : (p.block (chosen full) B cusp large).Notes} (t₀ : T)
    (e : w.M.F.A →+* levels level) (d : GL I (ZMod (2 ^ level)) →* w.M.G)
    (orig : w.S.A ≃+* J.A)
    (start : (π t₀).toRingHom = σ.comp β)
    (origin : β.comp (v₀.ψ.comp orig.toRingHom) = w.M.q)
    (sound : (p.block (chosen full) B cusp large).MatchesFrame v β σ t₀ (p.frames (chosen full) B cusp large))
    (base_e : ∀ f, e (Jet.origin w.S.C w.M.F f) = (p.block (chosen full) B cusp large).baseMap level (v₀.ψ (orig f)))
    (coord_e : e (Jet.coord w.S.C w.M.F) = (p.block (chosen full) B cusp large).coord level)
    (push : ∀ g (y : levels level →+* ℂ),
      w.M.F.push (d g) (y.comp e) = ((levels level).push g y).comp e)
    (size : K.len ≤ level)
    (reduce : a.down.comp d = LevelTorsors.reduce size)
    (zero : ∀ i, w.r.arc (a.pos i).succ = 0)
    (aux : ∀ i, v₀.ψ (orig (w.r.centre (a.pos i).succ)) = C.aux)
    (selected : I → levels level →+* qbar)
    (lies : ∀ i, (p.block (chosen full) B cusp large).Lies (selected i) β (β C.aux))
    (marked : ∀ i f, selected i (e f) = ((w.γ (a.pos i).succ).1 f).coeff 0)
    (col : ∀ i, a.col i = fun j =>
      ZMod.castHom (pow_dvd_pow 2 size) (Word K) (v level (selected i) (name i) j)) :
    ∃ t : T, (π t).toRingHom.comp (v₀.ψ.comp orig.toRingHom) = foot wet x ∧
      ∃ R : u.Frames wet a x B t,
        R.fr = (fun y => ((full level).tag.frame (p.mark y)).toRingHom.comp e) ∧
        u.Columns wet R name := by
  have first : (v₀.pt (π t₀)).toRingHom.comp orig.toRingHom = σ.comp w.M.q := by
    change (π t₀).toRingHom.comp (v₀.ψ.comp orig.toRingHom) = _
    rw [start, RingHom.comp_assoc, origin]
  obtain ⟨r, hr, hs, he, -, hc⟩ := exists_hallRay wet x orig (v₀.pt (π t₀)) first
  obtain ⟨μ, hu, h₀⟩ := cov.exists_path_lifts ⟨r, hr⟩ t₀ hs
  have hm (z) : v₀.pt (π (μ z)) = r z := congrFun hu z
  refine ⟨μ 1, ?_, ?_⟩
  · change (v₀.pt (π (μ 1))).toRingHom.comp orig.toRingHom = _
    rw [hm, he]
  · exact frames_columns_of_matchesFrame (p.block (chosen full) B cusp large) name wet a x e d (v₀.ψ.comp orig.toRingHom) μ
      μ.continuous rfl (fun _ => Set.mem_univ _) (p.shownOn (chosen full) B cusp large betti)
      (by rw [h₀]; exact start) origin (fun f => (p.cont _).comp μ.continuous)
      (fun z j => by
        change v₀.pt (π (μ z)) (orig (w.U.u j)) = _
        rw [hm]
        exact hc z j)
      (by rw [h₀]; exact sound) base_e coord_e push size reduce zero aux selected lies marked col

end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire.Letters
