import SectionConjecture.LogBound.SeedEstimates.IssuedCorner

/-!
# The ordered horizontal displacement before nomination

Trmark 155–174 and 187–220. Follow the straight passive displacement
inside the common closed ball of the chart. The resulting path on the
zero section is the Taylor path of the issued wire. Its terminal point
and all its passive coordinates precede the choice of sheet.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.RootedSweep

open OAI.AlgebraicGeometry.ZilberPink Tangent Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Grid
open Transport.PeriodCalibration HodgeBounds FourierGates VolumeComparison Puiseux ArchSlice
open TraceCharts MarkedCharts LocalSplitting Specialize RoomCap Polynomial Metric
open scoped Alphabet

variable {L : TensorBand} {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
    (w : ArchSlice.Wire L ℓ σ)
    {H : Hall} {R : Type} [CommRing R] [Algebra R[X] H.A] {ev : H.A →+* R}

/-- The interior estimate holds on the specified segment of the
ordered chart, so the desk and the closed ticket use one path. -/
theorem passive_segment (room : w.Room) (u : Spin)
    (face : w.S.A →+* H.A) (hev : ev.comp (algebraMap R[X] H.A) = evalRingHom 0)
    (axis : face (w.U.u 0) = algebraMap R[X] H.A X)
    (p : Fin w.U.g → R)
    (pass : ∀ i : Fin w.U.g, face (w.U.u i.succ) = algebraMap R[X] H.A (Polynomial.C (p i)))
    (x : (Fin w.U.g → ℂ) → R →+* ℂ) (b : Fin w.U.g → ℂ) {ε : ℝ}
    (cont : ∀ a, ContinuousOn (fun z => x z a) (closedBall 0 ε))
    (coords : ∀ z ∈ closedBall 0 ε, ∀ i, x z (p i) = b i + z i)
    {z₀ z₁ : Fin w.U.g → ℂ} (zero : z₀ ∈ closedBall 0 ε) (one : z₁ ∈ closedBall 0 ε)
    (start : ((x z₀).comp ev).comp face = σ.comp w.M.q)
    (move : ∀ i : Fin w.U.g, z₁ i = z₀ i + subPt w.s σ (w.palette u) (some i.succ)) :
    let γ := fun t : unitInterval => (1 - (t : ℝ)) • z₀ + (t : ℝ) • z₁
    let π := fun t => ((x (γ t)).comp ev).comp face
    w.M.q (w.U.u 0) = 0 ∧
    (∀ i : Fin w.U.g, x z₁ (p i) =
      σ (w.M.q (w.U.u i.succ)) + subPt w.s σ (w.palette u) (some i.succ)) ∧
    Continuous π ∧ π 0 = σ.comp w.M.q ∧
      π 1 = ((x z₁).comp ev).comp face ∧
      ∀ (M : w.M.RoomLift w.U), FullRoom M.r → Reads M.r →
      ∀ shift : w.M.G, w.M.F.push shift (w.γ 0).1 = M.marking →
      ∀ t, Inside (w := w) M (displacement w (eval₂RingHom (π t) 0)) := by
  let γ (t : unitInterval) := (1 - (t : ℝ)) • z₀ + (t : ℝ) • z₁
  have mem (t) : γ t ∈ closedBall 0 ε := convex_closedBall (0 : Fin w.U.g → ℂ) ε
    zero one (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel _ _)
  have ct : Continuous γ := by unfold γ; fun_prop
  let π' (t : unitInterval) := ((x (γ t)).comp ev).comp face
  have cp : Continuous π' := continuous_points.mpr fun f =>
    (cont (ev (face f))).comp_continuous ct mem
  have he (a : R[X]) : ev (algebraMap R[X] H.A a) = eval 0 a := RingHom.congr_fun hev a
  have start₀ := (RingHom.congr_fun start (w.U.u 0)).symm
  simp only [RingHom.comp_apply, axis, he, eval_X, map_zero] at start₀
  have init (i : Fin w.U.g) : σ (w.M.q (w.U.u i.succ)) = b i + z₀ i := by
    have h := (RingHom.congr_fun start (w.U.u i.succ)).symm
    simpa only [RingHom.comp_apply, pass, he, Polynomial.eval_C, coords z₀ zero] using h
  refine ⟨σ.injective (start₀.trans (map_zero σ).symm), ?_, ?_⟩
  · intro i
    rw [coords z₁ one, move, init, add_assoc]
  obtain ⟨π, cp₀, h₀, ax, coord, _⟩ := w.passive_path room u
  have eq : π = π' := by
    apply w.passive_unique cp₀ cp
    · simpa [π', γ] using h₀.trans start.symm
    · intro t
      rw [ax, start₀]
      simp [π', axis, he]
    · intro t i
      rw [coord, init]
      simp only [π', RingHom.comp_apply, pass, he, Polynomial.eval_C, coords _ (mem t)]
      simp only [γ, Pi.add_apply, Pi.smul_apply, Complex.real_smul, Complex.ofReal_sub,
        Complex.ofReal_one, move]
      ring
  refine ⟨cp, ?_, ?_, ?_⟩
  · exact (congrFun eq 0).symm.trans h₀
  · simp
  · intro M whole reads shift at_zero t
    change Inside (w := w) M (displacement w (eval₂RingHom (π' t) 0))
    rw [← eq]
    exact (at_mark M whole reads shift at_zero room u).1.on_face π ax coord t

/-- Both endpoints use the same inverse to the étale coordinates.
The interior estimate applies to every nomination at the prescribed
marking, so it can be used after choosing the stationary prefix. -/
theorem passive_disk (room : w.Room) (u : Spin)
    (face : w.S.A →+* H.A) (hev : ev.comp (algebraMap R[X] H.A) = evalRingHom 0)
    (axis : face (w.U.u 0) = algebraMap R[X] H.A X)
    (p : Fin w.U.g → R)
    (pass : ∀ i : Fin w.U.g, face (w.U.u i.succ) = algebraMap R[X] H.A (Polynomial.C (p i)))
    (x : (Fin w.U.g → ℂ) → R →+* ℂ) (b : Fin w.U.g → ℂ) {ε : ℝ}
    (cont : ∀ a, ContinuousOn (fun z => x z a) (closedBall 0 ε))
    (coords : ∀ z ∈ closedBall 0 ε, ∀ i, x z (p i) = b i + z i)
    {z₀ z₁ : Fin w.U.g → ℂ} (zero : z₀ ∈ closedBall 0 ε) (one : z₁ ∈ closedBall 0 ε)
    (start : ((x z₀).comp ev).comp face = σ.comp w.M.q)
    (move : ∀ i : Fin w.U.g, z₁ i = z₀ i + subPt w.s σ (w.palette u) (some i.succ)) :
    w.M.q (w.U.u 0) = 0 ∧
    (∀ i : Fin w.U.g, x z₁ (p i) =
      σ (w.M.q (w.U.u i.succ)) + subPt w.s σ (w.palette u) (some i.succ)) ∧
    ∃ π : unitInterval → w.S.A →+* ℂ, Continuous π ∧ π 0 = σ.comp w.M.q ∧
      π 1 = ((x z₁).comp ev).comp face ∧
      ∀ (M : w.M.RoomLift w.U), FullRoom M.r → Reads M.r →
      ∀ shift : w.M.G, w.M.F.push shift (w.γ 0).1 = M.marking →
      ∀ t, Inside (w := w) M (displacement w (eval₂RingHom (π t) 0)) := by
  obtain ⟨zero', one', cont', start', finish', inside⟩ :=
    passive_segment w room u face hev axis p pass x b cont coords zero one start move
  exact ⟨zero', one', _, cont', start', finish', inside⟩

end SectionConjecture.LogBound.SeedEstimates.RootedSweep
