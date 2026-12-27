import SectionConjecture.LogBound.SeedEstimates.RootedReturn
import SectionConjecture.LogBound.SeedEstimates.IssuedCorner

/-!
# A chart endpoint forced by the issued lift

Trmark 155–174 and 187–220. Once the source has been nominated, read
the marked chart at the given passive point. The endpoint below is
forced by the actual wire foot, including when that foot lies in more
than one chart.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.RootedSweep

open OAI.AlgebraicGeometry.ZilberPink Tangent Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Grid
open Transport.PeriodCalibration Transport.Transit HodgeBounds PuiseuxBounds
open DiagramBounds FourierGates VolumeComparison Puiseux ArchSlice
open TraceCharts MarkedCharts LocalSplitting Specialize Matrix HallFrames RoomCap
open Polynomial MovingGates
open scoped Alphabet

local instance atDiskDigit : Digit := ⟨2, Nat.prime_two⟩

variable [Current] {L : TensorBand} {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
    {w : ArchSlice.Wire L ℓ σ} {l : w.Letters}
    {H : Hall} {D : Cage H} {hc : D.cusp}
    {X₀ : ArithmeticSystem 2 D.W L.n} {hX : X₀.Integral}
    {T : ∀ k : ℕ, Torsor D.W.A (GL L.n (ZMod (2 ^ k)))}
    {full : ∀ k, LevelTorsors.IsFrameTorsor hX.onAnchorZ k (T k)}
    {O : VariationTuple} {φ : Transit.Move} {b₀ : H.A →+* ℂ}
    {u₀ : (CuspLine.edge D hc).Deck ℓ.d →+* ℂ} {a₀ : Ray (CuspLine.rooted D hc ℓ.d).A}
    {h₀ : (CuspLine.rooted D hc ℓ.d).Runs a₀ b₀ u₀}
    {V : TensorPresentation O L.n} {n : ℕ} {α : l.Program}
    {C : Extension (CuspLine.rooted D hc ℓ.d)} {M : w.M.RoomLift w.U}
    {R : Type} [CommRing R] [Algebra R[X] H.A] {ev : H.A →+* R}
    {ι : Type} {b : ι → H.A} {χ : R →+* ℂ} {K : Set (ι → ℂ)} {δ : ℝ}

/-- The passive and transverse arguments are calculated on the actual
chart. Thus any chart point over the required foot has the given location. -/
theorem Source.at_disk (d : Source C h₀ V (chosen full) n α)
    (face : w.S.A →+* H.A) (surj : Function.Surjective face)
    (line : w.S.C.B →+* D.W.A)
    (line_base : ∀ a, line (algebraMap w.S.A w.S.C.B a) = algebraMap H.A D.B (face a))
    (mapD : d.map = CuspLine.projection D hc ℓ.d)
    (hread : d.read.comp (algebraMap w.S.C.B w.M.F.A) =
      (algebraMap D.W.A (T n)).comp line)
    (run : Source.OnCap hc full h₀ M face d φ (χ.comp ev))
    (whole : FullRoom M.r) (reads : Reads M.r)
    (shift : w.M.F.push d.shift (w.γ 0).1 = M.marking) (room : w.Room)
    (U : CuspLine.DiskLift ev D b χ K δ)
    (axis : face (w.U.u 0) = algebraMap R[X] H.A X) (start : w.M.q (w.U.u 0) = 0)
    (p : Fin w.U.g → R) (u : Spin)
    (pass : ∀ i : Fin w.U.g, face (w.U.u i.succ) = algebraMap R[X] H.A (Polynomial.C (p i)))
    (mark : ∀ i : Fin w.U.g, χ (p i) = σ (w.M.q (w.U.u i.succ)) +
      subPt w.s σ (w.palette u) (some i.succ))
    {x θ : Circle} {s τ : ℂ} (angles : Source.AtAngles ℓ x θ s τ)
    (hs : ‖s‖ ≤ δ) (hτ : ‖Puiseux.q τ‖ ≤ δ)
    (wet : w.Wet) (location : H.A →+* ℂ) (foot : location.comp face = Wire.foot wet x) :
    let β := U.along s
    let h := U.path hc ℓ.d hs hτ
    β 1 = location ∧
    (∀ i, β 1 (face (w.U.u i)) = σ (w.M.q (w.U.u i)) +
      subPt w.s σ (w.palette (DiagramBounds.pair x θ)) (some i)) ∧
    (∀ t, Inside (w := w) M (displacement w
      (eval₂RingHom ((β t).comp face) (h.ray.point t (CuspLine.rooted D hc ℓ.d).t)))) ∧
    ∀ f, RunConv w.s σ (w.palette (DiagramBounds.pair x θ)) (M.marking f) := by
  let := (CuspLine.rooted D hc ℓ.d).connected
  intro β h
  obtain ⟨co, inside, conv⟩ := issued_corner M whole reads d.shift shift room hc U face
    angles hs hτ axis start p u pass mark
  refine ⟨?_, co, inside, conv⟩
  obtain ⟨_, eval⟩ := run x θ angles β (U.along_continuous hs) (U.clear hs hτ)
    (U.along_zero s) co inside conv
  have e := (eval.at_foot wet line hread).trans foot.symm
  apply RingHom.ext
  intro a
  obtain ⟨r, rfl⟩ := surj a
  have eq := RingHom.congr_fun e r
  simp only [RingHom.comp_apply, line_base, mapD, CuspLine.projection_base] at eq
  exact (CuspLine.cap_end D hc ℓ.d (U.along_continuous hs) (U.clear hs hτ) (face r)).symm.trans eq

end SectionConjecture.LogBound.SeedEstimates.RootedSweep
