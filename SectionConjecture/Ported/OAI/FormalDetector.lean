/-
Copyright (c) 2026 The OAI contributors (openai/math).
Released under Apache 2.0 license as described in the file LICENSE of the OAI package.
-/
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection.FormalDetector

/-!
# The private lemmas of OAI's formal detector

Ported from
`lean/OAI/AlgebraicGeometry/ZilberPink/FlagGeneration/GeometricDetection/FormalDetector.lean`
of OAI at revision `25d68c071b4859f800ddbe07a3d51f37830104d2` (our pinned dependency), where the
four lemmas are `private`. The proofs are unchanged and use only public lemmas of OAI. We need
them to state the packet of `InternalDetector.packet` on the chosen detector family itself (the
test of doubt 2, part of #2721).

`packet_on` is OAI's `InternalDetector.packet` with its proof unchanged; only the conclusion
names the packet's detector family `Y`, its detector system `L = w.loop` and its jumps
`w.give ∘ v`, which `HasPacket` hides behind an existential.
-/

noncomputable section

namespace SectionConjecture.Ported.OAI.FormalDetector

open _root_.OAI.AlgebraicGeometry.ZilberPink FlagGeneration GeometricDetection
open Matrix
open _root_.OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open _root_.OAI.NumberTheory.Transcendence.Groups (FI)
open Transport HodgeMetric Availability Period Nonstandard
open FlagRealization FormalFlags
open scoped LaurentSeries

variable [Tangent.Current]

/-- The detector's slope `w.u` is fast at the image of the generic point (OAI's private
`fast`). -/
theorem fast : ∀ᵂ M,
    ∀ {X : InternalSystem} {n : Ix} {Y : EstimateFamily n} {w : InternalDetector X Y} {m d s},
      w.SatisfiesBounds m d s →
    ∀ i : Ax Y, ☆(i = w.u) → ☆(Fast Y ⬡(w.pass s) i) := by
  eventually M =>
  rintro X n Y w m d s ⟨k,-,h⟩ i hi
  transfer [h,hi]
  let := w.dec
  rw [hi]
  refine ⟨h.good.adapts,h.boundedDetector.finds.speed,?_⟩
  change Y.B.face.coord (Y.hall.loc (w.j.lift s)) _ = _
  rw [w.j.loc_lift]
  exact h.boundedDetector.one _

/-- The residue of a compatible frame at a fast slope is the central matrix of the detector
system evaluated at the generic point (OAI's private `res`). -/
theorem res : ∀ᵂ M, ∀ [AutWorld M] {X : InternalSystem} {n : Ix} [Finite n.E]
    {Y : EstimateFamily n} [Finite (Ax Y)] (w : InternalDetector X Y) (s)
    (L : ★(DetectorSystem X Y)),
    ☆(L = w.loop) →
    ∀ {S : Scale} (r : CompatibleFrame Y S (w.pass s)) (i : Ax Y),
    ☆(Fast Y ⬡(w.pass s) i) →
    (r.ω i).map S.K.subtype = asMat ℂ _ _ ✧(L.center.map (X.X.H.eval s)) := by
  eventually M =>
  intro _ X n _ Y _ w s L hL S r i f
  rw [r.ω_home]
  unfold formAt
  congr 1
  transfer [f,hL]
  rw [hL,DetectorSystem.center,pulledResidue_eval]
  exact (one_smul ℂ _).symm.trans (by rw [← f.2.2]; exact f.2.1.conn _)

/-- The scan conditions, rationality of `N` and of the Betti matrix of the central quotient,
and acceptance of its de Rham entries and of the centre at every tangent stage (OAI's private
`tracks`). -/
theorem tracks : ∀ᵂ M,
    ∀ {X : InternalSystem} {n : Ix} {Y : EstimateFamily n} {w : InternalDetector X Y} {m d s},
      w.SatisfiesBounds m d s →
    ∀ (L : ★(DetectorSystem X Y)), ☆(L = w.loop) →
      ☆(L.Scans ⬡((m:★ℕ))) ∧
      (∀ r c : n.E, FlagRealization.Plain ☆(Y.c.N r c)) ∧
      (∀ (r : X.rank.E) (c : n.E), FlagRealization.Plain ☆(L.π.β r c)) ∧
      ∀ {S v g}, TangentStage S X s v g →
        (∀ (r : X.rank.E) (c : n.E), Accepted s g ✧(L.π.dR r c)) ∧
        (∀ (r c : n.E), Accepted s g ✧(L.center r c)) := by
  eventually M =>
  rintro X n Y w m d s ⟨k,-,h⟩ L hL
  refine ⟨?_,?_,?_,fun c => ⟨?_,?_⟩⟩
  · transfer [h,hL]
    let := w.dec
    rw [hL]
    have f := h.boundedDetector.finds
    exact ⟨f.nonzero,f.epi,f.kills,f.scalarTest⟩
  · intro a b
    apply ‡GrowthBounds.HeightBound.standard_rat (standard_natCast d)
    transfer [h]
    exact GrowthBounds.HeightBound.extend (h.good.cuspEstimate.light a b) le_rfl h.good.K_le
  · intro a b
    apply ‡GrowthBounds.HeightBound.standard_rat (standard_natCast d)
    transfer [h,hL]
    let := w.dec
    rw [hL]
    exact h.boundedDetector.betti a b
  · intro a b
    apply ‡accepted c (standard_natCast d)
    transfer [h,hL]
    let := w.dec
    rw [hL]
    exact h.boundedDetector.deRham a b
  · intro a b
    apply ‡accepted c (standard_natCast d)
    transfer [h,hL]
    let := w.dec
    rw [hL]
    exact (h.boundedDetector.form none a b).2

/-- The direction of a detector system is a ray of slope one (OAI's private `direction`). -/
theorem direction : ∀ᵂ M,
    ∀ {X : InternalSystem} {n : Ix} {Y : EstimateFamily n} (L : ★(DetectorSystem X Y)) (S : Scale),
      ∃ i : Ax Y, (✧L.direction : Y.Slope) = ray Y i (↑(1 : S.K)) := by
  eventually M =>
  intro X n Y L S
  change ∃ i, _ = ray Y i 1
  transfer
  use L.t
  classical
  unfold DetectorSystem.direction shoot
  rw [Subsingleton.elim L.dec (inferInstance : DecidableEq Y.ι)]

/-- OAI's `InternalDetector.packet`, with the packet on the given detector family `Y` and on
`L = w.loop`, jumps `w.give ∘ v`. The proof is OAI's, unchanged. -/
theorem packet_on : ∀ᵂ M, CostCriterion → ∀ [AutWorld M] [TwoAdic M],
    ∀ {X : InternalSystem} {n : Ix} {Y : EstimateFamily n} {w : InternalDetector X Y} {m d s},
      w.SatisfiesBounds m d s →
    ∀ {S v g}, TangentStage S X s v g →
    ∀ {d₀}, (m = 0 → d ≤ d₀) →
      ∃ (_ : Finite n.E) (L : ★(DetectorSystem X Y)) (e : ℕ) (A : Coeff S.K n.E)
        (C : Matrix n.E n.E S.K) (F : ModuleFlag S.K n.E)
        (G : S.K → ModuleFlag S.K⸨X⸩ n.E),
        ☆(L = w.loop) ∧ Packet s v g d₀ m Y L (w.give ∘ v) e A C F G := by
  eventually M =>
  intro cr _ _ X n Y w m d s h S v g c d₀ eq
  obtain ⟨fn,fax⟩ := ‡InternalDetector.rank h
  obtain ⟨L,hL⟩ : ∃ L : ★(DetectorSystem X Y), ☆(L = w.loop) := by transfer; exact ⟨_,rfl⟩
  obtain ⟨i,hi⟩ : ∃ i : Ax Y, ☆(i = w.u) := by transfer; exact ⟨_,rfl⟩
  obtain ⟨j,hj⟩ := ‡direction L S
  have f := ‡fast h i hi
  have sealH := ‡InternalDetector.inverseClosedWorld
  have legal := ‡InternalDetector.frameDescentWorld
  have cy := ‡InternalDetector.cert sealH h c
  obtain ⟨r⟩ := ‡InternalDetector.compatibleFrame cr legal sealH h c
  obtain ⟨scan,n_,betti,t⟩ := ‡tracks h L hL
  refine ⟨fn,L,d,r.frameFamily.A,r.ω i,r.frameFamily.flag,fun a => (r.tread j a).F,hL,
    { scans := scan
      jumps := by
        intro p
        simp only [Function.comp_apply]
        transfer [hL]
        rw [hL]; rfl
      N := n_
      betti := betti
      deRham := (t c).1
      accept := (t c).2
      res := ‡res w s L hL r i f
      conn := ‡InternalDetector.conn h c r L hL
      cert := ⟨_,cy⟩
      arcs := by
        rw [hj]
        exact ‡CompatibleFrame.coordinateArcs r cy j
      log := fun _ hn a => ⟨_,_,‡CompatibleFrame.cue r i a cy,‡CompatibleFrame.speed r i f hn a⟩
      sharp := by rintro rfl; exact ‡InternalDetector.sharp h
      cheap := eq
      low := fun _ p => ‡InternalDetector.low h c.stage.good (v p) }⟩

end SectionConjecture.Ported.OAI.FormalDetector
