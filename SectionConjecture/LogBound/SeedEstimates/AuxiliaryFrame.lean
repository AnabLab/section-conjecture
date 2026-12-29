import SectionConjecture.LogBound.SeedEstimates.TablePayment

/-!
# The marked frame above an auxiliary sheet

Trmark 155–220. At the origin of the reserved walk lift the auxiliary
section of the marked line. The full level torsor then carries the given
algebraic sheet to that frame. This works before reducing the column.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.RootedSweep

open OAI.AlgebraicGeometry.ZilberPink Transport Availability
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds MarkedSystems Groups Matrix
open Transport.PeriodCalibration MarkedCharts HallFrames GeneratingLine
open ArchSlice DiagramBounds FourierGates VolumeComparison Puiseux MovingGates Specialize
open scoped Grid Alphabet
open Transport.Transit PuiseuxBounds TraceCharts LocalSplitting RoomCap Polynomial Metric
open SectionConjecture.LogBound.LegendreBlock
open Wire Wire.ReferenceFeet Wire.Letters HodgeState


variable {I : Type} [Fintype I] [DecidableEq I] {J : Hall}
    {O : VariationTuple} {A : TensorPresentation O I}
    {C : Cage J} {f : ∀ j, Pass C.W (O.U j)}
    {T : Type} [TopologicalSpace T] {P : MarkedLines T} {π : T → J.Pt}
    {p : Placement C P (fun t => (π t).toRingHom)}
    {N det bound : ℕ} {G : NamedFrame A f p N det bound}
    {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ} {K : Region}
    {w : Wire ⟨FI.of I, K⟩ ℓ σ} (a : TablePoint G w)

local notation "block₀" => p.block (chosen G.full) G.block G.cusp G.large
local notation "fr₀" => p.frames (chosen G.full) G.block G.cusp G.large

set_option maxHeartbeats 400000 in
/-- Every level sheet over the auxiliary section reaches a frame over
the given lift of the base. The marking does not depend on the sheet. -/
theorem TablePoint.auxiliary_frame
    (t : T) (ht : (π t).toRingHom = σ.comp a.β) :
    ∃ y : P.Y, P.base y = t ∧ y ∈ P.landing ∧
      ∀ r : G.levels a.n →+* qbar, (block₀).Lies r a.β (a.β C.aux) →
        ∃ g, (G.levels a.n).push g (σ.comp r) = (fr₀) a.n y := by
  obtain ⟨y, hy⟩ := P.surj ⟨(t, P.aux t), P.aux_mem t⟩
  have co : P.co y = (t, P.aux t) := congrArg Subtype.val hy
  have hb : P.base y = t := congrArg Prod.fst co
  have hz : P.z y = P.aux t := congrArg Prod.snd co
  have shown : (block₀).ShownOn Set.univ (fun t => (π t).toRingHom) (fr₀) := by
    apply p.shownOn
    intro x y h
    rw [G.change]
    rfl
  have lies : (block₀).Lies ((fr₀) a.n y) (σ.comp a.β) ((σ.comp a.β) C.aux) := by
    have h := shown.lies a.n y (Set.mem_univ _)
    change (block₀).Lies _ (π (P.base y)).toRingHom (P.z y) at h
    have he : (π t).toRingHom C.aux = P.aux t := shown.aux t (Set.mem_univ _)
    rw [hb, hz, ← he, ht] at h
    exact h
  refine ⟨y, hb, hz.trans (congrArg P.aux hb.symm), ?_⟩
  intro r hr
  let m := (G.levels a.n)
  let z := (σ.comp r).comp (algebraMap C.B m)
  have h : ((fr₀) a.n y).comp (algebraMap C.B m) = z :=
    C.hom_ext (fun f => (lies.base f).trans (congrArg σ (hr.base f).symm))
      (lies.val.trans (congrArg σ hr.val.symm))
  let r₀ : Sol z m := ⟨σ.comp r, fun _ => rfl⟩
  let r₁ : Sol z m := ⟨(fr₀) a.n y, RingHom.congr_fun h⟩
  obtain ⟨g, hg⟩ := (m.bijective_pushSol r₀).surjective r₁
  exact ⟨g, congrArg Sol.toRingHom hg⟩

set_option maxHeartbeats 400000 in
/-- The comparison applies simultaneously at all the table's actual
tips, with their original coordinates and the same lifted base point. -/
theorem TablePoint.reach_tips
    (t : T) (ht : (π t).toRingHom = σ.comp a.β) :
    ∃ y : P.Y, P.base y = t ∧ y ∈ P.landing ∧
      ∀ i, ∃ g, (G.levels a.n).push g
        (σ.comp ((Wire.auxiliarySheet (a.flat i)).comp a.table.read.symm.toRingHom)) =
        (fr₀) a.n y := by
  obtain ⟨y, hb, hz, reach⟩ := a.auxiliary_frame t ht
  exact ⟨y, hb, hz, fun i => reach _ (Wire.levelSheet_lies (block₀)
    a.table.base a.table.read (a.flat i) a.origin (a.ordinary i) a.table.origin a.table.axis)⟩

end SectionConjecture.LogBound.SeedEstimates.RootedSweep
end
