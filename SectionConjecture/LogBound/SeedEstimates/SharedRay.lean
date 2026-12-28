import SectionConjecture.LogBound.SeedEstimates.RootedReturn
import SectionConjecture.LogBound.SeedEstimates.IssuedCorner

/-!
# The initial sheet and the nominated source on one corrected ray

Trmark 197–212 and 426–433. Both comparisons use the prescribed
root with its winding, and the same constant passive coordinates.
The two room presentations and their translations can differ.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.RootedSweep

open OAI.AlgebraicGeometry.ZilberPink Tangent Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Grid
open Transport.PeriodCalibration Transport.Transit HodgeBounds
open DiagramBounds FourierGates VolumeComparison Puiseux ArchSlice
open TraceCharts MarkedCharts LocalSplitting Specialize HallFrames RoomCap
open scoped Alphabet

local instance sharedRayDigit : Digit := ⟨2, Nat.prime_two⟩

variable [Current] {L : TensorBand} {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
    {w : ArchSlice.Wire L ℓ σ} {l : w.Letters}
    {H : Hall} {D : Cage H} {hc : D.cusp}
    {X : ArithmeticSystem 2 D.W L.n} {hX : X.Integral}
    {T : ∀ k : ℕ, Torsor D.W.A (GL L.n (ZMod (2 ^ k)))}
    {full : ∀ k, LevelTorsors.IsFrameTorsor hX.onAnchorZ k (T k)}
    {O : VariationTuple} {φ : Transit.Move} {b₀ : H.A →+* ℂ}

local notation "E" => CuspLine.rooted D hc ℓ.d

variable {u₀ : (CuspLine.edge D hc).Deck ℓ.d →+* ℂ} {a₀ : Ray (CuspLine.rooted D hc ℓ.d).A}
    {h₀ : (CuspLine.rooted D hc ℓ.d).Runs a₀ b₀ u₀}
    {V : TensorPresentation O L.n} {n : ℕ} {α : l.Program}
    {C : Extension (CuspLine.rooted D hc ℓ.d)} {M : w.M.RoomLift w.U}
    {face : w.S.A →+* H.A}

/-- The endpoint giving the evaluation of the nominated source also
lies in the original sheet's convergence region along the whole ray. -/
theorem Source.shared_ray (d : Source C h₀ V (chosen full) n α)
    (whole : FullRoom M.r) (reads : Reads M.r)
    (nom : w.M.F.push d.shift (w.γ 0).1 = M.marking)
    (M₀ : w.M.RoomLift w.U) (cover : FullRoom M₀.r) (view : Reads M₀.r)
    (step : w.M.G) (issued : w.M.F.push step (w.γ 0).1 = M₀.marking)
    (room : w.Room) (origin : w.M.q (w.U.u 0) = 0)
    {x θ : Circle} {s τ : ℂ} (angles : Source.AtAngles ℓ x θ s τ)
    (β : unitInterval → H.A →+* ℂ) (hβ : Continuous β) (clear : CuspLine.Clear D β τ)
    (run : d.OnCap hc full h₀ M face φ (β 0))
    (axis : ∀ t : unitInterval, β t (face (w.U.u 0)) = (t : ℝ) * s)
    (pass : ∀ t (i : Fin w.U.g), β t (face (w.U.u i.succ)) = σ (w.M.q (w.U.u i.succ)) +
      subPt w.s σ (w.palette (pair x θ)) (some i.succ)) :
    letI := (E).connected
    let c := CuspLine.cap D hc ℓ.d hβ clear
    let rail := CuspLine.rail D hc ℓ.d face
    ∃ m : Sol c.u C.K, d.Evaluates c.runs x θ m φ ∧
      (∀ t, Inside (w := w) M₀ (displacement w ((c.runs.path t).comp rail))) ∧
      displacement w ((c.u.comp (E).loc).comp rail) =
        subPt w.s σ (w.palette (pair x θ)) := by
  let := (E).connected
  intro c rail
  obtain ⟨coords, path, conv⟩ :=
    corner_on_ray M whole reads d.shift nom room hc face angles origin β hβ clear axis pass
  obtain ⟨m, he⟩ := run x θ angles β hβ clear rfl coords path conv
  refine ⟨m, he, ?_, ?_⟩
  · obtain ⟨_, inside, _⟩ :=
      corner_on_ray M₀ cover view step issued room hc face angles origin β hβ clear axis pass
    intro t
    change Inside (w := w) M₀ (displacement w ((c.ray.point t).comp rail))
    rw [CuspLine.rail_path]
    exact inside t
  · have ht := endpoint_displacement angles c.runs rail (CuspLine.rail_X ..)
      (CuspLine.cap_last D hc ℓ.d hβ clear)
      (fun i => (CuspLine.rail_end D hc ℓ.d face hβ clear _).trans (coords i))
    rw [c.runs.path.target] at ht
    exact ht

end SectionConjecture.LogBound.SeedEstimates.RootedSweep
