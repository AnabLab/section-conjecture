import SectionConjecture.LogBound.ThermalSamples.Series
import SectionConjecture.LogBound.LeafLinks.Supported

/-!
# Original and supported thermal prices on the same cloud

Section 23.8 and addendum Supplement 4. Keep the price of every
retained day in the grid. For the complex cell construction use a
second price on exactly the same scale. Replace only prices that
fail the arithmetic bounds, so that every successful observation
and the full image ultrafilter are preserved.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.ThermalSamples

noncomputable section

open Filter
open OAI.NumberTheory.Transcendence PeriodBounds VolumeComparison PeriodBounds.ExactCosts Arith
open HodgeBounds HodgeBounds.DiagramBounds Schanuel.ThermalPrice FlagTests

local instance jointSampleLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {x : ℝ} {U : Ultrafilter ℕ} {τ : ℕ → ℕ} {R : Roof qbar Set.univ}
  {v : ∀ i, Thermal (tick (τ i))}

/-- Change just the prices. Both scales, the bottom data and the
orientation of each day are definitionally unchanged. -/
abbrev reprice (c : GateScale x) (P : ∀ b, Thermal (c.pod.b.t b)) : GateScale x :=
  { c with pod := { c.pod with p := P } }

/-- A second realization on the very same days, with one roof for
all the prices. The original sample still records every observation. -/
structure Companion (R : Roof qbar Set.univ) (a : Sample x U τ v) where
  step : a.c.pod.b.step = a.c.pod.b.eps
  price : ∀ b, Thermal (a.c.pod.b.t b)
  agree : ∀ᶠ b in a.c.pod.W.U, a.c.pod.W.price b = price b
  bounds : ∀ b, ∃ σ, ExactCosts.PriceBounds R.bench none σ (price b)
  values : ∀ i, Thermal (tick (τ i))
  fixed : ∀ i, (∃ σ, ExactCosts.PriceBounds R.bench none σ (v i)) → values i = v i
  value : ∀ i, HEq (price (τ i)) (values i)
  matched : (reprice a.c price).fuel.MatchedTemperature
  laws : Fact (FlagTemplateLaws (reprice a.c price).fuel.C)

/-- The supported realization uses the original thinning, side and filter. -/
abbrev Companion.sample {a : Sample x U τ v} (h : Companion R a) :
    Sample x U τ h.values :=
  ⟨reprice a.c h.price, a.filter, a.east, h.value, h.matched, h.laws⟩

private theorem certify (L : Lease R none trivial) (hx : 2 ≤ x)
    (w : PriceSelection.Wick x U) (P : ∀ b, Thermal (tick b))
    (h : ∀ᶠ b in U, P b ∈ L.good (tick b) (tick b)) :
    let c := GateScaleOf w hx P
    c.fuel.MatchedTemperature ∧ Fact (FlagTemplateLaws c.fuel.C) := by
  intro c
  have hm : ∀ᶠ i in c.fuel.C.U, ∃ Q ∈ L.good (c.fuel.C.step i) (c.fuel.C.t i),
      Matches c.fuel.C.fire (c.fuel.C.price i) Q :=
    h.mono fun b hb => ⟨P b, hb, Matches.arch _⟩
  exact ⟨Ceiling.matchedTemperature R _ (L.ceiling _ hm) rfl,
    ⟨L.flagTemplateLaws _ ValuationType.armed_arch hm⟩⟩

/-- Choose both samples together. Their prices agree on the image
ultrafilter, and at every retained index already satisfying the bounds. -/
theorem sample_joint (L : Lease R none trivial) (hx : 2 ≤ x) (hu : U.toFilter ≤ atTop)
    (ht : StrictMono τ) (v : ∀ i, Thermal (tick (τ i)))
    (h : ∀ᶠ i in U, v i ∈ L.good (tick (τ i)) (tick (τ i)))
    (hv : ∀ᶠ i in U, ∃ σ, ExactCosts.PriceBounds R.bench none σ (v i)) :
    ∃ a : Sample x U τ v, Nonempty (Companion R a) := by
  classical
  obtain ⟨P, hP⟩ := extend (available R) ht v
  let ok (b : ℕ) := ∃ σ, ExactCosts.PriceBounds R.bench none σ (P b)
  let Q (b : ℕ) := if ok b then P b else (available_supported R b).some.val
  have fixed (i : ℕ) (hi : ∃ σ, ExactCosts.PriceBounds R.bench none σ (v i)) :
      Q (τ i) = v i := by
    have ho : ok (τ i) := by
      unfold ok
      rwa [hP i]
    exact (ite_eq_left ho).trans (hP i)
  have bounds (b : ℕ) : ∃ σ, ExactCosts.PriceBounds R.bench none σ (Q b) := by
    by_cases hb : ok b
    · rw [show Q b = P b from ite_eq_left hb]
      exact hb
    · rw [show Q b = (available_supported R b).some.val from ite_eq_right hb]
      exact (available_supported R b).some.property
  have agree : ∀ᶠ b in U.map τ, P b = Q b :=
    days.mpr (hv.mono fun i hi => (hP i).trans (fixed i hi).symm)
  have good : ∀ᶠ b in U.map τ, P b ∈ L.good (tick b) (tick b) :=
    days.mpr (h.mono fun i hi => (hP i).symm ▸ hi)
  let w := PriceSelection.Wick.simple (one_le_two.trans hx) (free hu ht)
  obtain ⟨hm, hl⟩ := certify L hx w P good
  obtain ⟨hm', hl'⟩ := certify L hx w Q ((good.and agree).mono fun _ hb => hb.2 ▸ hb.1)
  let a : Sample x U τ v :=
    ⟨GateScaleOf w hx P, rfl, fun _ => rfl, fun i => heq_of_eq (hP i), hm, hl⟩
  exact ⟨a, ⟨⟨rfl, Q, agree, bounds, fun i => Q (τ i), fixed, fun _ => HEq.rfl, hm', hl'⟩⟩⟩

end
end SectionConjecture.LogBound.ThermalSamples

namespace SectionConjecture.LogBound.ThermalSamples

noncomputable section

open SAV IntermediateField Filter Topology
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV Marking AffinePackets Fibres SmallDivision
open Counterexample.Coordinates.Prepared

attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}
  {B : Disk l.T ℂ_[p]} {W : Set (D.S → ℂ_[p])}
  {t i : ℕ}

open MeasureTheory OAI.NumberTheory.Transcendence
open PeriodBounds PeriodBounds.ExactCosts VolumeComparison Arith ReceiverCost
open scoped EmbeddingLaw
open MarkedDraws
attribute [local instance] Packet.ground Packet.tower

open Marking Vertical AGp.Mark JointPlan PeriodBoxes Sampling Construction
attribute [local instance] Packet.positive

attribute [local instance] probability

variable [NumberField f.π.F] [Algebra f.π.F ℂ]

variable {d : ℕ} {R : Roof qbar Set.univ}

open RowLaws PadicSchanuel.LocalWeights VolumeComparison.PriceSelection

open RowAssembly FlagTests Schanuel.ThermalPrice
local instance jointLevelLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {F : Prescription D} (e : Level r E B t d R F i)
  (sel : ℕ → ℕ) (u : (e.stage.T.retain sel).experiment.Outcome)

/-- Joint choice on the original level, before any further decisions
about the replica, the private phase or the shifted sample. -/
theorem setup_joint (q : Pair p R) (h : Equipped e q) (ht : StrictMono sel) :
    ∃ a : Sample (r.round.k i) u.cloud (sel ∘ u.index) (oil e sel u),
      Nonempty (Companion R a) := by
  apply sample_joint q.top (e.pkt.two (w := F.w)) u.free (ht.comp u.asc)
    (oil e sel u) ((pass e sel u q h).mono fun _ hx => not_not.mp (hx none))
  filter_upwards [(e.good sel u).filter_mono u.free] with a ha
  rw [same e sel u a 0]
  exact ⟨_, (e.params.bounds R _ _ (ha 0)).1⟩

/-- Every successful observation has its original price in the
supported sample, including any successes before the eventual tail. -/
theorem Companion.value_ok {x : ℝ}
    {a : Sample x u.cloud (sel ∘ u.index) (oil e sel u)}
    (h : Companion R a) {m n l : ℕ} (ho : u.ok m n l) :
    HEq (h.sample.c.pod.p (sel (u.index n))) (decode _ (e.point sel u n l).1.2.1) := by
  have hb := (e.params.bounds R _ _ (e.accepted sel u ho).1).1
  rw [← same e sel u n l, ← h.fixed n ⟨_, hb⟩]
  exact h.sample.value n

end
end SectionConjecture.LogBound.ThermalSamples
namespace SectionConjecture.LogBound.ThermalSamples

noncomputable section

open SAV AV SmallDivision Counterexample.Coordinates.Prepared
open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open Filter Topology Flags JointPlan Realization RowAssembly.Lists

attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}
  {B : Disk l.T ℂ_[p]} {t : ℕ}

variable [NumberField f.π.F] [Algebra f.π.F ℂ]
  {d : ℕ} {R : Roof qbar Set.univ}

local instance jointSeriesLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance jointSeriesDigit : Digit := ⟨2, Nat.prime_two⟩

variable {a : RowAssembly.Lists r E D B t d R} {place : Reverse.Place p}
  {ha : r.Affine} {hc : a.Costs place} {z : Construction.Regime} {sel : ℕ → ℕ → ℕ → ℕ}
  (u : ((RowAssembly.Lists.design ha hc z).plan.experiments sel).s.Schedule)

open HodgeBounds.DiagramBounds

/-- Choose the original series on a selected schedule together with
supported samples on the same days and scales at every retained level. -/
theorem series_joint {q : Pair p R} (h : Tested a q)
    (hs : (RowAssembly.Lists.design ha hc z).plan.Selected sel) :
    ∃ V : Series u, Nonempty (∀ j, Companion R (V j)) := by
  have level (j : ℕ) :
      ∃ a : Sample ((((Register.schedule u r.round).scale j) ^ 2 : ℕ) : ℝ)
        (result u j).cloud (thin u j ∘ (result u j).index)
        (oil (retained u j) (thin u j) (result u j)),
        Nonempty (Companion R a) := by
    rw [← RowAssembly.Lists.scale u j]
    exact setup_joint (retained u j) (thin u j) (result u j) q
      (h _ _ _) (hs _ _ (u.valid (j + 2))).1
  choose V hV using level
  exact ⟨V, ⟨fun j => (hV j).some⟩⟩

end
end SectionConjecture.LogBound.ThermalSamples
