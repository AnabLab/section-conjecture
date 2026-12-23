import SectionConjecture.LogBound.SeedGrid.Order

/-!
# Two phase tests on one batch

[A, §§F.7–8], for the grid in Appendix A and §23.8.
Work with the original families, then their images in order.
In particular, the reflection is the one of the chosen
complex family.
-/

namespace SectionConjecture.LogBound.SeedGrid

noncomputable section

open OAI.NumberTheory.Transcendence
open PeriodBounds CuspComparison LimitStates Schanuel.MovingFlags
open Filter Topology

local instance : FullBandLaws := FullBandLaws.holds
local instance : FullBand.Core := FullBand.Core.holds

variable [Digit] {α : Type} {B : Batch α} [B.VanishingBatch] {K : LogScale B.U}
variable {a b : Activation B} {t : Therm}
variable {m : ∀ i, Meter (B.arena i)}

/-- The real phase bound, including the hypotheses to read off
the original representative. -/
theorem red (h : AsymptoticMeasurements B.U K.height m)
    (ha : a.PhaseSeeds K m) (hw : 0 < t.width) :
    (a.red t).Live ∧
    Optimum B.U K.height m t reQ (fun i n => (a.red t i).rho n) := by
  obtain ⟨v, hv, e⟩ := ha.red t hw
  rw [e]
  obtain ⟨⟨shine, -⟩, hh, -⟩ := (Glow.holds.applies h t).real hv
  obtain ⟨_, hloc⟩ := shine.visibility
  exact ⟨FullBand.maxwell_live (.of_forall fun i => (hloc i).1.localized)
    (.of_forall hh), shine.optimum⟩

/-- The corresponding complex test, with Maxwell symmetry. -/
theorem plus (h : AsymptoticMeasurements B.U K.height m)
    (ha : a.PhaseSeeds K m) (hw : 0 < t.width) :
    BandFamily.Good (a.plus t) ∧
    Optimum B.U K.height m t plusQ (fun i n => (a.plus t i).rho n) := by
  obtain ⟨v, hv, e⟩ := ha.plus t hw
  rw [e]
  obtain ⟨⟨shine, -⟩, hh, -⟩ := (Glow.holds.applies h t).complex hv
  obtain ⟨_, hloc⟩ := shine.visibility
  exact ⟨⟨.of_forall fun i => (hloc i).1.localized, .of_forall hh⟩, shine.optimum⟩

/-- The reflected reading is fixed by conjugation in the
macroscopic order. -/
theorem minus (h : AsymptoticMeasurements B.U K.height m)
    (ha : a.PhaseSeeds K m) (hw : 0 < t.width) :
    a.N t = (a.P t).conj :=
  (plus h ha hw).1.shows.conj.eq

/-- Two optimal real activations on the same meter differ by
zero macroscopic square. -/
theorem real_sq (hK : B.Trace K) (h : AsymptoticMeasurements B.U K.height m)
    (ha : a.PhaseSeeds K m) (hb : b.PhaseSeeds K m) (hw : 0 < t.width) :
    (a.R t).full.sq (b.R t).full = 0 := by
  obtain ⟨la, oa⟩ := red h ha hw
  obtain ⟨lb, ob⟩ := red h hb hw
  exact square hK la lb (((optimum_iff h.season.realRound _).mp oa).near
    ((optimum_iff h.season.realRound _).mp ob))

/-- The same zero-square calculation at the query of slope i. -/
theorem complex_sq (hK : B.Trace K) (h : AsymptoticMeasurements B.U K.height m)
    (ha : a.PhaseSeeds K m) (hb : b.PhaseSeeds K m) (hw : 0 < t.width) :
    (a.P t).full.sq (b.P t).full = 0 := by
  obtain ⟨la, oa⟩ := plus h ha hw
  obtain ⟨lb, ob⟩ := plus h hb hw
  let r := h.season.duoRound Complex.I
  exact square hK la.live lb.live (((optimum_iff r _).mp oa).near
    ((optimum_iff r _).mp ob))

/-- Change meters by inserting a third seed, chosen *before*
both meters. Neither purity nor an edge comparison is needed
on the inserted seed. -/
theorem zero (ha : a.ActivatedSeed K) (hb : b.ActivatedSeed K) (hw : 0 < t.width) :
    (a.R t).full.sq (b.R t).full = 0 ∧ (a.P t).full.sq (b.P t).full = 0 := by
  obtain ⟨hK, m, hm, ha⟩ := ha
  obtain ⟨-, n, hn, hb⟩ := hb
  obtain ⟨c, hc⟩ := common B K fun i => (hK.one_lt i).le
  exact ⟨Obj.sq_trans (real_sq hK hm ha (hc hm) hw) (real_sq hK hn (hc hn) hb hw),
    Obj.sq_trans (complex_sq hK hm ha (hc hm) hw) (complex_sq hK hn (hc hn) hb hw)⟩

/-- The two lower edges suffice for the full order assertion.
In particular the join and meet formulas are not used for it. -/
theorem agree (ha : a.ActivatedSeed K) (hb : b.ActivatedSeed K) (hw : 0 < t.width)
    (ar : Activation.Edge (B.M t) (a.R t)) (br : Activation.Edge (B.M t) (b.R t))
    (ap : Activation.Edge (B.MC t) (a.P t)) (bp : Activation.Edge (B.MC t) (b.P t)) :
    a.Agree b t := by
  obtain ⟨er, ep⟩ := zero ha hb hw
  obtain ⟨-, m, hm, ha⟩ := ha
  obtain ⟨-, n, hn, hb⟩ := hb
  have e := unique ap bp ep
  exact ⟨unique ar br er, e, by rw [minus hm ha hw, minus hn hb hw, e]⟩

omit [Digit] [B.VanishingBatch] in
/-- Reduction of the pinned diamond laws to their first field,
the construction of the traced activation. -/
theorem diamonds (produce : ∀ [Digit] [Arena.Facts] {α : Type} {B : Batch α}
    [B.VanishingBatch] {a : Activation B} {K : LogScale B.U}, a.ActivatedSeed K →
      a.TracedActivation K CuspComparison.bound) :
    CuspComparison.Diamonds where
  applies := produce
  agree := by
    intro _ _ _ _ _ _ _ _ ha hb _ hw
    have x := (produce ha).diamond _ hw
    have y := (produce hb).diamond _ hw
    exact agree ha hb hw x.red_edge y.red_edge x.plus_edge y.plus_edge
  common := common

end
end SectionConjecture.LogBound.SeedGrid
