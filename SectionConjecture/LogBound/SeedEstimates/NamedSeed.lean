import SectionConjecture.LogBound.SeedEstimates.LedgerTickets
import SectionConjecture.LogBound.MarkedCharts.SeedFamily

/-!
# Name the composite frame on the realized seed

Trmark 163–209. The ledger takes full frames of the pulled-back
system of the composite. Use these same levels when naming the
generator and choosing notes for every marked neighbourhood.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.RootedSweep

open OAI.AlgebraicGeometry.ZilberPink Transport
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds MarkedSystems Matrix
open GeneratingLine MarkedCharts HallFrames

local instance displayDigit : Digit := ⟨2, Nat.prime_two⟩

variable {J : Hall} {C : Cage J} {O : VariationTuple}
    {I : Type} [Fintype I] [DecidableEq I] {V : TensorPresentation O I} {d N : ℕ}

/-- Pulling the whole ordered presentation along a pass uses that
same pass for every one of its projections. -/
theorem composite_pull {H W : Hall} (V : TensorPresentation O I)
    (a : ∀ j, Pass H (O.U j)) (r : Pass W H) :
    (compositeSystem V a).pull r = compositeSystem V (fun j => (a j).comp r) := by
  apply ArithmeticSystem.ext
  · funext s t p
    have h : projectedRoute (fun j => (a j).comp r) s t p =
        projectedRoute a (r.lift s) (r.lift t) (r.sendLift s t p) :=
      funext fun j => r.comp_sendLift (a j) s t p
    exact congrArg (fun x => VariationTuple.padic (V.tr x)) h.symm
  · rfl

/-- The desk uses exactly the tower selected by the seed realization. -/
theorem pull_frames {H W : Hall} (V : TensorPresentation O I)
    (a : ∀ j, Pass H (O.U j)) (r : Pass W H) :
    (SeedFrames.ofIntegral (composite_integral V a)).pull r =
      SeedFrames.ofIntegral (composite_integral V (fun j => (a j).comp r)) := by
  unfold SeedFrames.pull
  exact congrArg (fun x : {X : ArithmeticSystem 2 W I // X.Integral} =>
    SeedFrames.ofIntegral x.property)
    (show (⟨_, (composite_integral V a).pull r⟩ : {X : ArithmeticSystem 2 W I // X.Integral}) =
      ⟨_, composite_integral V (fun j => (a j).comp r)⟩ from Subtype.ext (composite_pull V a r))

variable {T : Type} [TopologicalSpace T] {P : MarkedLines T} {π : T → J.Pt}
    (a : Placement C P (fun t => (π t).toRingHom))
    {F : Type} [Field F] [Algebra F ℂ] {c : TupleIndex O → F}
    {Q : Formula c (tupleJet O F)} {b : TupleIndex O → J.A}
    {f : ∀ j, Pass C.W (O.U j)} (L : TupleLine C Q b f)
    (p : ColumnLoops V d) (q : ColumnLoops V.dual d)

include L in
/-- Use the same full frame and generator names for every tag, independently
of the choice of marked regions and of the visible levels. -/
theorem TupleLine.named_seed [Nonempty I]
    (front : Realizes (placed a) f p.path) (back : Realizes (placed a) f q.path)
    (anti : ∀ x, IteratedPeriods.Antipodal V.B 0 (V.F x))
    (cost : d ≤ N) (bright : V.CenteredVariation d)
    (cusp : C.cusp) (large : C.large) :
    ∃ G : NamedFrame V f a N p.M.det.natAbs (N.factorial * (N + 1) ^ N),
      ∀ (cov : IsCoveringMap π) {Tag : Type} (W : Tag → Set T),
        (G.cover cov W).toSeedFrames = SeedFrames.ofIntegral (composite_integral V f) := by
  let F := SeedFrames.ofIntegral (composite_integral V f)
  obtain ⟨B, name, design, change, plays, notes⟩ :=
    L.marked_named a p q front back anti (bright.width.trans cost)
  refine ⟨⟨cusp, large, F.level, F.frames, B, name, ?_, change, plays,
    notes _ cusp large⟩, fun _ _ _ => rfl⟩
  intro x
  obtain ⟨u, hu, det⟩ := design (a.block (chosen F.frames) B cusp large).punctured x
  exact ⟨u, hu, det, det.trans_le (p.det_le (bright.rank.trans cost) cost)⟩

include L in
/-- On the realized line, literal equality of the entire frame
record with the ledger holds for all windows and for all tags.
The projection hypothesis identifies marked passes, including
their lifts on the chosen component. -/
theorem TupleLine.named_over [Nonempty I] {H : Hall}
    (g : ∀ j, Pass H (O.U j)) (r : Pass C.W H)
    (agree : f = fun j => (g j).comp r)
    (front : Realizes (placed a) f p.path) (back : Realizes (placed a) f q.path)
    (anti : ∀ x, IteratedPeriods.Antipodal V.B 0 (V.F x))
    (cost : d ≤ N) (bright : V.CenteredVariation d)
    (cusp : C.cusp) (large : C.large) :
    ∃ G : NamedFrame V f a N p.M.det.natAbs (N.factorial * (N + 1) ^ N),
      ∀ (cov : IsCoveringMap π) {Tag : Type} (W : Tag → Set T),
        (⟨(G.cover cov W).C.W, (G.cover cov W).toSeedFrames⟩ : Σ J, SeedFrames J) =
          ⟨C.W, (SeedFrames.ofIntegral (composite_integral V g)).pull r⟩ := by
  subst f
  obtain ⟨G, hG⟩ := L.named_seed a p q front back anti cost bright cusp large
  refine ⟨G, fun cov _ W => ?_⟩
  rw [hG cov W, pull_frames]

end SectionConjecture.LogBound.SeedEstimates.RootedSweep
