import SectionConjecture.LogBound.SeedEstimates.CuspRail
import SectionConjecture.LogBound.SeedEstimates.OneReturn
import SectionConjecture.LogBound.SeedEstimates.CorrectedArm

/-!
# One nominated formal series for all prescribed paths on the ordered line

Trmark 155–174, 187–220. Start with the two marked projections on the
stationary fibre. Nominate on the face before either angle is specified.
On each moved path read the passive arguments directly on the horizontal
curve and the transverse argument at the actual root, including its winding.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.RootedSweep

open OAI.AlgebraicGeometry.ZilberPink Tangent Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Grid
open Transport.PeriodCalibration Transport.Transit HodgeBounds PuiseuxBounds
open DiagramBounds FourierGates VolumeComparison Puiseux ArchSlice
open TraceCharts MarkedCharts LocalSplitting Specialize Matrix HallFrames RoomCap
open scoped Alphabet

local instance rootedReturnDigit : Digit := ⟨2, Nat.prime_two⟩

variable [Current] {L : TensorBand} {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
    {w : ArchSlice.Wire L ℓ σ} {l : w.Letters}
    {H : Hall} {D : Cage H} (hc : D.cusp)
    {X : ArithmeticSystem 2 D.W L.n} {hX : X.Integral}
    {T : ∀ k : ℕ, Torsor D.W.A (GL L.n (ZMod (2 ^ k)))}
    (full : ∀ k, LevelTorsors.IsFrameTorsor hX.onAnchorZ k (T k))
    {O : VariationTuple} {φ : Transit.Move} {b₀ b : H.A →+* ℂ}

local notation "E" => CuspLine.rooted D hc ℓ.d
local notation "mapD" => CuspLine.projection D hc ℓ.d

variable {u₀ : (CuspLine.edge D hc).Deck ℓ.d →+* ℂ} {a₀ : Ray (CuspLine.rooted D hc ℓ.d).A}
    (h₀ : (CuspLine.rooted D hc ℓ.d).Runs a₀ b₀ u₀)
    {V : TensorPresentation O L.n} {n : ℕ} {α : l.Program}
    {C : Extension (CuspLine.rooted D hc ℓ.d)} (M : w.M.RoomLift w.U)
    (face : w.S.A →+* H.A)

/-- Evaluation on all prescribed horizontal curves through one moved base point.
The endpoints use the passive coordinates of that curve, without a choice
of an extension of the winding to the punctured disk. -/
def Source.OnCap (src : Source C h₀ V (chosen full) n α)
    (φ : Transit.Move) (b : H.A →+* ℂ) : Prop :=
  letI := (E).connected
  ∀ (x θ : Circle) {s τ : ℂ}, Source.AtAngles ℓ x θ s τ →
  ∀ (β : unitInterval → H.A →+* ℂ) (hβ : Continuous β) (clear : CuspLine.Clear D β τ),
    β 0 = b →
    let h := CuspLine.cap D hc ℓ.d hβ clear
    (∀ i, β 1 (face (w.U.u i)) =
      σ (w.M.q (w.U.u i)) + subPt w.s σ (w.palette (DiagramBounds.pair x θ)) (some i)) →
    (∀ t, Inside (w := w) M (displacement w (Polynomial.eval₂RingHom
      ((β t).comp face) (h.ray.point t (E).t)))) →
    (∀ f, RunConv w.s σ (w.palette (DiagramBounds.pair x θ)) (M.marking f)) →
    ∃ m : Sol h.u C.K, Source.Evaluates src h.runs x θ m φ

variable [IsDomain w.S.A]

include h₀ in
/-- Fix the extension, nominated series and shift on the actual rooted edge.
Only the two convergence tests, the passive endpoint values and the issued
convergence of the series remain to be checked. -/
theorem Source.rooted_return (base : φ.comp b₀ = b)
    (V : TensorPresentation O L.n) (n : ℕ) (α : l.Program)
    (centre : w.r.centre 0 = w.S.c) (arc : w.r.arc 0 = Polynomial.X)
    (cusp : w.S.c ∈ w.S.C.holes)
    (line : w.S.C.B →+* D.W.A)
    (line_base : ∀ a, line (algebraMap w.S.A w.S.C.B a) = algebraMap H.A D.B (face a))
    (coord : line w.S.C.w = D.w) (at_cusp : face w.S.c = 0)
    (read : w.M.F.A →+* T n)
    (hread : read.comp (algebraMap w.S.C.B w.M.F.A) =
      (algebraMap D.W.A (T n)).comp line)
    (deck : GL L.n (ZMod (2 ^ n)) →* w.M.G) (faithful : Function.Injective deck)
    (push : ∀ g (v : T n →+* ℂ),
      w.M.F.push (deck g) (v.comp read) = ((T n).push g v).comp read)
    (size : L.R.len ≤ n) (down : α.down.comp deck = LevelTorsors.reduce size)
    {τ₀ s₀ : ℂ} {f₀ : O.RayLift (RingHom.id ℂ) s₀ τ₀} {H₀ : Correction O}
    (p₀ : End f₀ H₀ (Puiseux.q τ₀)) (y₀ : D.W.Mark)
    (i : u₀.comp mapD = (D.W.loc y₀).toRingHom)
    (sq : ∀ j, UnitSquare E (O.B j).edge)
    (cap₀ : AlongCap E f₀ H₀ (Puiseux.q τ₀) b₀ a₀ sq ℓ.d)
    (π : unitInterval → w.S.A →+* ℂ) (cont : Continuous π)
    (zero : π 0 = σ.comp w.M.q) (last : π 1 = b.comp face) :
    ∃ (C : Extension E) (M : w.M.RoomLift w.U) (d : Source C h₀ V (chosen full) n α),
      d.o = p₀.origin ∧ d.y₀ = y₀ ∧ d.map = mapD ∧ d.leg = (fun j => (sq j).openMap) ∧
      d.read = read ∧ d.deck = deck ∧ d.nom.1 = M.marking ∧
      w.M.F.push d.shift (w.γ 0).1 = M.marking ∧
      TraceCharts.FullRoom M.r ∧ RoomCap.Reads M.r ∧
      ((∀ t, Inside (w := w) M (displacement w (Polynomial.eval₂RingHom (π t) 0))) →
        Source.OnCap hc full h₀ M face d φ b) := by
  let := (E).connected
  let := (E).conn
  obtain ⟨C, M, d, ho, hy, hm, hl, hr, hd, nom, shift, cover, reads, ev⟩ :=
    Source.one_return full h₀ base V n α centre arc cusp (CuspLine.rail D hc ℓ.d face)
      (CuspLine.rail_X ..) line mapD (CuspLine.rail_base D hc ℓ.d face line line_base)
      (CuspLine.rail_time D hc ℓ.d face line coord at_cusp)
      read hread deck faithful push size down p₀.origin y₀ i (fun j => (sq j).openMap)
      (cap₀.finish p₀ h₀) π cont zero (last.trans (CuspLine.rail_face D hc ℓ.d face b).symm)
  refine ⟨C, M, d, ho, hy, hm, hl, hr, hd, nom, shift, cover, reads, ?_⟩
  intro inside x θ s τ angles β hβ clear start h passive path conv
  cases start
  refine ⟨_, ev inside x θ angles h.runs (CuspLine.cap_last D hc ℓ.d hβ clear) ?_ ?_ conv⟩
  · intro i
    exact (CuspLine.rail_end D hc ℓ.d face hβ clear _).trans (passive i)
  · intro t
    change Inside (w := w) M (displacement w
      ((h.ray.point t).comp (CuspLine.rail D hc ℓ.d face)))
    rw [CuspLine.rail_path]
    exact path t

end SectionConjecture.LogBound.SeedEstimates.RootedSweep
