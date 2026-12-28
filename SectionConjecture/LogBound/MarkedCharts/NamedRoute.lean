import SectionConjecture.LogBound.MarkedCharts.FrameEntries
import SectionConjecture.LogBound.MarkedCharts.StartingFrames

/-!
# One starting entry in the named family

Apply the ordered comparison to every named torsor on the same
route. No freeness of the indexing of occurrences, or transitivity
of arithmetic monodromy on frames, is required.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.MarkedCharts.LevelFactors

open AlgebraicGeometry Matrix OAI.NumberTheory.Transcendence
open OAI.AlgebraicGeometry.ZilberPink Transport
open PeriodBounds MarkedSystems TorusCharts.LevelMarkings LevelTorsors
open PadicSchanuel MarkedWires JointPlan.ProbeProducts

variable {H : Hall} {N : Type} {ι : N → Type} [∀ n, Fintype (ι n)]
    [∀ n, DecidableEq (ι n)] {b : ℕ}
    {X : ∀ n, ArithmeticSystem 2 H (ι n)} {h : ∀ n, (X n).Integral}
    {F : ∀ n, Torsor H.A (GL (ι n) (ZMod (2 ^ (b + 1))))}
    (full : ∀ n, IsFrameTorsor (h n).onAnchorZ (b + 1) (F n))
    {Z : Systems} {S : Polylogarithm.Shape} (u : S.Q → H.Aˣ)
    {D : Type} (name : D → N) (order : Z.moving.α ≃ Σ d, ι (name d))
    {s t : H.Mark} (r : H.Route (H.loc s) (H.loc t))
    (p : EtalePathAction.Line (H.loc H.zero).toRingHom (H.loc t).toRingHom)
    (a : Frames (family F u) (H.loc t).toRingHom)

/-- The occurrences use the original name list. The same family also
carries the generator and every coordinate unit. -/
def orderedSources : Sources (family F u) (H.loc H.zero).toRingHom (H.loc t).toRingHom
    Z S (fun i => Units.map (H.loc t).toRingHom.toMonoidHom (u i)) (b + 1) where
  names := N
  raw := atAnchor full u
  positions := D
  useAt := name
  order := order
  path := p
  torus := roots F u (H.loc t).toRingHom

/-- The only matrix identification is on the original ordered direct
sum over the fraction field, before passing to integral frames. -/
theorem route_frame [DecidableEq D] {K : Region} (hl : K.len ≤ b + 1)
    (Y : Smooth Z.moving.α) (hy : Y.Regular)
    (blocks : Y.m.val = (blockDiagonal' (fun d =>
      ((X (name d)).tr s t r).val)).submatrix order order) :
    let M := (orderedSources (S := S) (Z := Z) full u name order p).labels
    (primalFrame K (M.moving hl (here full u a)))⁻¹ *
      primalFrame K (M.moving hl (carried full u r a)) = reduceP K Y.moveZ := by
  let B := orderedSources (S := S) (Z := Z) full u name order p
  let : DecidableEq (orderedSources (S := S) (Z := Z) full u name order p).positions :=
    inferInstanceAs (DecidableEq D)
  let T : ∀ n, GL (ι n) ℤ_[2] := fun n => (h n).trZ s t r
  refine B.starting hl (here full u a) (carried full u r a) Y
    T (carried_here full u r a) hy ?_
  have e (n : N) : ((h n).trZ s t r).val.map (algebraMap ℤ_[2] ℚ_[2]) =
      ((X n).tr s t r).val := congrArg Units.val ((h n).up_trZ s t r)
  change Y.m.val = (blockDiagonal' (fun d =>
    ((h (name d)).trZ s t r).val.map (algebraMap ℤ_[2] ℚ_[2]))).submatrix order order
  simp only [e, blocks]

end SectionConjecture.LogBound.MarkedCharts.LevelFactors
