import SectionConjecture.LogBound.SeedEstimates.WireFrames
import SectionConjecture.LogBound.MarkedCharts.LevelTorsors
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.BlockData

/-!
# Horizontal frames of a wire

For trmark 164–220 and trcal 193–258, use the full frame level of the
punctured paired system, retaining the frame supplied by the chart.
Only the change of frame is reduced to the digits of the selected band.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire.Letters

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds HodgeBounds Transport PeriodCalibration MarkedCharts
open DiagramBounds FourierGates VolumeComparison Puiseux MovingGates
open SurfaceMetric Matrix HodgeState
open scoped Grid Alphabet UpperHalfPlane

variable {T : Type} [TopologicalSpace T] {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
    {A : Type} [CommRing A] (H : UnmarkedBlock A T) {level : ℕ} {K : Region}

/-- In the paired case the block index already indexes the full tensor square. -/
abbrev frameBand (H : UnmarkedBlock A T) (K : Region) : TensorBand :=
  { I := { α := H.I, dec := H.eqI, fin := H.finiteI }, R := K }

variable {w : Wire (frameBand H K) ℓ σ} {u : w.Letters}
    (wet : w.Wet) (a : u.Program) (x : Circle)
    {D : Set T} {t : T} {loc : T → A →+* ℂ} {fr : H.Frames}

/-- Restrict the comparison to the sampled fibre, identifying the wire's
cover with the chart level by the supplied equivariant map. -/
theorem Frames.ofShown (shown : H.ShownOn D loc fr) (ht : t ∈ D)
    (e : w.M.F.A →+* H.levels level) (d : H.group level →* w.M.G)
    (base : w.S.A →+* A)
    (origin : ∀ z, e (Jet.origin w.S.C w.M.F z) = H.baseMap level (base z))
    (foot_eq : (loc t).comp base = foot wet x)
    (coord : e (Jet.coord w.S.C w.M.F) = H.coord level)
    (push : ∀ g (y : H.levels level →+* ℂ),
      w.M.F.push (d g) (y.comp e) = ((H.levels level).push g y).comp e)
    (reduce : ∀ g : GL H.I ℤ, a.down (d (GeneralLinearGroup.map (Int.castRingHom _) g)) =
      GeneralLinearGroup.map (Int.castRingHom _) g) :
    ∃ F : u.Frames wet a x H.brass t, F.fr = fun y => (fr level y).comp e := by
  refine ⟨{
    fr := fun y => (fr level y).comp e
    turn := d.comp (GeneralLinearGroup.map (Int.castRingHom _))
    reduce := reduce
    base := ?_
    coord := ?_
    cont := ?_
    change := ?_ }, rfl⟩
  · intro y hy
    have h := shown.lies level y (hy.symm ▸ ht)
    rw [← foot_eq]
    ext z
    simp only [RingHom.comp_apply, origin, h.base, hy]
  · intro y hy
    rw [RingHom.comp_apply, coord]
    exact (shown.lies level y (hy.symm ▸ ht)).val
  · intro p
    exact (shown.cont level (e p)).mono fun y (hy : H.P.base y = t) =>
      show H.P.base y ∈ D from hy.symm ▸ ht
  · intro y z h hy
    change w.M.F.push (d (H.turn level y z h)) ((fr level y).comp e) = _
    rw [push, shown.change level y z h (hy.symm ▸ ht)]

/-- For the full frame torsor the program projects to the band by ordinary
dyadic reduction. The integral changes in `Frames.ofShown` then reduce entrywise. -/
theorem Program.reduce_turn (d : H.group level →* w.M.G) (hlen : K.len ≤ level)
    (down : a.down.comp d = LevelTorsors.reduce hlen) (g : GL H.I ℤ) :
    a.down (d (GeneralLinearGroup.map (Int.castRingHom _) g)) =
      GeneralLinearGroup.map (Int.castRingHom _) g := by
  rw [← MonoidHom.comp_apply, down]
  ext i j
  simp [LevelTorsors.reduce, GeneralLinearGroup.map_apply]

end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire.Letters
