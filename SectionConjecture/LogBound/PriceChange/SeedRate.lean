import SectionConjecture.LogBound.PriceChange.TransportRate

/-!
# Amplifier slots and thermal rate for two sampled seeds

Trcal 449–478, trwindow 209–221 and trmean 53–88. The placement
estimate uses the two job formats at the selected cast. The moving
coefficient field may be arbitrary. The second seed can use any
warm modes in the catalogue, and the transport modes may vary while
keeping rate zero.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Filter
open Presentation Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation
open Construction BoundaryCosts Schanuel.ThermalPrice
open scoped Grid Alphabet

open LeafLinks PriceBounds BoundaryCosts.Physical

local instance seedRateSky : InterpolationSystem := recovery.sky

variable [OriginalSpaceLaws] {k : ℝ}

section Table

variable {c : GateScale k} [c.fuel.Policy]
    [Fact (FlagTests.FlagTemplateLaws c.fuel.C)] (I : c.fuel.SynchronizedShift c.fuel.A)
    {L : ℕ → Reg ℕ} {n : ℕ}

/-- Propagate the two mode conditions to every occurrence in the pile,
then attach the page of the specified alphabet. -/
theorem table_of_modes
    (hw : ((L n).safe c.fuel.C.mood).post.Warm)
    (ho : c.fuel.Bin.ok ((L n).safe c.fuel.C.mood))
    (X : Type) [PeriodBounds.Alphabet X] (p : Pile) :
    let Y := (fest I L).table n X p
    Y.post.Warm ∧ c.fuel.Bin.ok Y := by
  let K := (fest I L).K n
  have hy : (c.fuel.page n X).post.Warm :=
    post_warm (c.fuel.warm_page n X).hasRate (powered_row K X)
  have hm : ∀ q, ((K.modes q).safe c.fuel.C.mood).post.Warm ∧
      c.fuel.Bin.ok ((K.modes q).safe c.fuel.C.mood) := by
    intro q
    induction q with
    | one => exact ⟨hw, ho⟩
    | join _ _ ih ij => exact ⟨ih.1.pair ij.1, c.fuel.Bin.pair ih.2 ij.2⟩
  exact ⟨hy.pair (hm p).1, c.fuel.Bin.pair (c.fuel.page_ok n X) (hm p).2⟩

/-- Only the crew component of the job format is used. It does not
require a number field or an arithmetic realization of the gates. -/
theorem form_table_rate {F : Type} [Field F] {P : SeedTable} {Y : Type}
    [PeriodBounds.Alphabet Y] [AddCommGroup Y] {ℓ : PrescribedBranch F}
    {g : ∀ j, (counter k L j).GateEvaluation P (Fleet Bool F)}
    {d : SeedPreparation P Y} {q : Probe Y} {J t : ℝ} {D : ℕ}
    (hs : c.pod.b.step = c.pod.b.eps)
    (hf : (job ℓ g d q J t n).Form k n D)
    (hw : ((fest I L).table n (Y × d.W) d.pile).post.Warm) :
    ((fest I L).table n (Y × d.W) d.pile).post.rate ≤ D * (signal k n / k) ^ 2 := by
  apply le_of_tendsto hw.hasRate
  change Crew c.pod.b.eps c.pod.b.U k (signal k n) D (job ℓ g d q J t n).X
  rw [← hs, c.step]
  exact hf.crew.narrow c.free

end Table

variable {η ε e : ℝ} {w : Regime}
    {U : Ultrafilter ℕ} {τ : ℕ → ℕ} {T : ∀ i, Thermal (VolumeComparison.tick (τ i))}
    {a : ThermalSamples.Sample k U τ T} [a.c.fuel.Policy]
    [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
    {I : a.c.fuel.SynchronizedShift a.c.fuel.A} {s : Seeds I (melodies k η) w ε}
    (p : SamplingData (a := a) s e) {m n : ℕ} (cal : WindowCalendar w k e)
    {b : (fest I (melodies k η)).Cast} (hb : b.n = m + 3)
    (φ : Phases n) (disk : s.Disk b)

local notation "chart₀" => Seeds.Realized.chart (SamplingData.sample p cal m b hb φ) disk
local notation "movingJob" => job s.ℓ s.g s.d s.q s.J s.t
local notation "scalarJob" => job s.ℓ' s.g' s.d' s.q' s.J' s.t'

/-- The rate bound and both tray equalities for the joint active register
of any physical sampling with the two format bounds at this cast. -/
theorem seed_transport_register
    (hy : ((s.M' b.n).safe a.c.fuel.C.mood).post.Warm)
    (hyo : a.c.fuel.Bin.ok ((s.M' b.n).safe a.c.fuel.C.mood))
    (hs : a.c.pod.b.step = a.c.pod.b.eps)
    {D E : ℕ} (hD : ((movingJob) b.n).Form k b.n D) (hE : ((scalarJob) b.n).Form k b.n E)
    (t : ℝ) (q : ℕ) :
    let c := chart₀
    ∀ M : Safe c.F.C.mood, c.c.l.Radius.ok M → M.post.Warm → M.post.HasRate 0 →
      let X := c.X ◇ M ◇ c.Y
      X.post.Warm ∧ X.post.rate * t ^ 2 ≤ (signal k m * rateConstant k t (D + E)) ^ 2 ∧
        ∀ t₀ : c.s.Tray, ∃ t : c.s.Tray, t₀ ≤ t ∧ t.reg = ampR X q ◇ t₀.reg ∧
          t.reg.post = ampR X.post q ◇ t₀.reg.post := by
  intro c M ho hw hr X
  have hx := sample_warm p cal m b hb φ disk
  obtain ⟨hy', hy₀⟩ := table_of_modes (c := a.c) I (L := s.M') (n := b.n) hy hyo
    (s.Y' × s.d'.W) s.d'.pile
  refine ⟨hx.pair (hw.pair hy'), ?_, exists_active_tray c (A := X) ?_ q⟩
  · change (c.X.post ◇ M.post ◇ c.Y.post).rate * t ^ 2 ≤ _
    rw [interpose_rate (X := c.X.post) (Y := c.Y.post) hx hy' hr]
    apply signal_rate_bound (one_le_two.trans a.c.large)
    rw [← hb]
    exact pair_rate_le hx hy'
      (form_table_rate (c := a.c) I hs hD hx)
      (form_table_rate (c := a.c) I hs hE hy')
  · exact c.c.l.Radius.pair (sample_radius p cal m b hb φ disk) (c.c.l.Radius.pair ho hy₀)

/-- When the scalar seed uses the capped modes at its own parameter,
both mode conditions follow from that identification at this cast. -/
theorem melodies_transport_register (η' : ℝ) (hη : s.M' b.n = melodies k η' b.n)
    (hs : a.c.pod.b.step = a.c.pod.b.eps)
    {D E : ℕ} (hD : ((movingJob) b.n).Form k b.n D) (hE : ((scalarJob) b.n).Form k b.n E)
    (t : ℝ) (q : ℕ) :
    let c := chart₀
    ∀ M : Safe c.F.C.mood, c.c.l.Radius.ok M → M.post.Warm → M.post.HasRate 0 →
      let X := c.X ◇ M ◇ c.Y
      X.post.Warm ∧ X.post.rate * t ^ 2 ≤ (signal k m * rateConstant k t (D + E)) ^ 2 ∧
        ∀ t₀ : c.s.Tray, ∃ t : c.s.Tray, t₀ ≤ t ∧ t.reg = ampR X q ◇ t₀.reg ∧
          t.reg.post = ampR X.post q ◇ t₀.reg.post := by
  apply seed_transport_register p cal hb φ disk _ _ hs hD hE t q
  · rw [hη]
    exact melodies_warm a.c η' b.n
  · rw [hη]
    exact melodies_ok a.c η' b.n

end
end SectionConjecture.LogBound.PriceChange
