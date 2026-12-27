import SectionConjecture.LogBound.PriceChange.PhysicalPrep
import SectionConjecture.LogBound.LeafLinks.Row
import SectionConjecture.LogBound.PriceChange.SeedColumns

/-!
# Two unpadded readings on the physical bank

Trwindow 209–221 and trmean 53–76. The moving unit is sampled at the
rotations of the belt. The scalar unit is read once and its transport
register is idle. Each factor has its own variables and coefficient
field, with a common descent for the pair on the issued ports.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange

noncomputable section

open Filter OAI.Analysis.Harmonic OAI.Analysis.MatrixNorm
open OAI.NumberTheory.Transcendence PeriodBounds VolumeComparison Puiseux Groups
open Schanuel Presentation Circuit CAT Window
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost Construction JointPlan Flags
open HodgeBounds.DiagramBounds ProductDisks BoundaryCosts HodgeBounds
open ArchProducts FinitePanels PassiveWindows Schanuel.Pairing
open FullRows LeafGates LeafLinks LeafPlacement LeafTemplates BoundaryCosts.Physical
open scoped Alphabet Classical

local instance pumpSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

section Bank

variable {P d : ℕ} [NeZero P] {w : Regime} {k : ℝ} {c : ProductDisks.Chart w k P d}
    {I A : Type} [Fintype I] [DecidableEq I] [Field A]

/-- The moving reading at one page, before installing the Fourier transform. -/
def ReadsBelt (c : ProductDisks.Chart w k P d) (x : LeafColumns.Source c.F c.X)
    (θ : Circle → Spin) (z : UnitAddTorus (Fin d)) (i : c.ι) (js jc : I)
    (a : Port I A .arch) (g : Air I A (c.X i)) : Prop :=
  AbsoluteGate a.σ a.z g ∧
    (LeafLinks.sampled c x θ z).mat i = rowBlockDiagonal fun l : Fin (P * c.w.m i) =>
      (samplePort (P * c.w.m i) js jc a l).evalM g.val

section Moving

variable (x : LeafColumns.Source c.F c.X) (z : UnitAddTorus (Fin d))
    {E : Type} [Field E] {n : ℕ} (b : Roots d n) (l : Fin n)
    (ℓ : PrescribedBranch E) (σ : E →+* ℂ) (f : ∀ i, Air Bool E (c.X i))

local notation "phase" => (fun u : Circle => BoundaryCosts.angles b l (z, u))

/-- A single event suffices for all rotations of each unpadded leaf. -/
theorem readsBelt_of_branch
    (fixed : ∀ u v, b.shift u l = b.shift v l)
    (hf : ∀ᶠ i in c.F.W.U, ∀ t : Spin, Reads (ℓ.port σ t) (f i)
      ((x.f fun _ => t).mat i) ((x.f fun _ => t).back i)) :
    ∀ᶠ i in c.F.W.U, ReadsBelt c x phase z i true false
      (ℓ.port σ (phase (c.angles z i))) (f i) := by
  filter_upwards [hf, sampled_row c x z b l ℓ σ f hf fixed] with i hi hr
  have ha := hi (phase (c.angles z i))
  exact ⟨⟨ha.abs, ha.abs_inv⟩, hr⟩

/-- The complex slice and the arithmetic unit can have unrelated fields.
Only the rotated evaluations need to agree, with absolute convergence
checked for the arithmetic unit at its own base port. -/
theorem ReadsBelt.of_samples {θ : Circle → Spin} {i : c.ι} {js jc : I}
    {a : Port I A .arch} {g : Air I A (c.X i)}
    {a' : Port Bool E .arch} {g' : Air Bool E (c.X i)}
    (h : ReadsBelt c x θ z i true false a' g')
    (ha : AbsoluteGate a.σ a.z g)
    (he : ∀ u, (samplePort (P * c.w.m i) js jc a u).evalM g.val =
      (samplePort (P * c.w.m i) true false a' u).evalM g'.val) :
    ReadsBelt c x θ z i js jc a g := by
  refine ⟨ha, h.2.trans (congrArg rowBlockDiagonal ?_)⟩
  exact funext fun u => (he u).symm

end Moving

namespace Columns.Charts

variable {p : Factors c} {z : UnitAddTorus (Fin d)} {R : Type} {m m' : Menu} {q : ℕ}
    {j : Columns p z m m' R q} {t C ζ : ℝ} {r : R → List ℝ}
    {fit : Fits (Sum.elim (pairSites k m m') r) t}
    {F : SignalTerms.Tree R} {hc : 0 < C} {K : ℝ} {hz : 0 < ζ}
    (v : Charts j fit F hc K hz) {S : ℝ} (hS : 0 < S) (i : c.ι)
    {J L H B M : Type} [Fintype J] [Field L]
    [Fintype H] [Field B] [Fintype M] [DecidableEq M] (ρ : j.M i ≃ M)
    (u : (pairDesign fit F q hc K hz).I → (Block ((v.code hS).bank i).W.gen.portLayout J L)ˣ)
    (p₀ : Port J L .arch) {js jc : I} (φ : A →+* qbar) (χ : B →+* qbar)
    (ψ : I ↪ J) (ξ : H ↪ J) (ι : L →+* qbar) (σ : qbar →+* ℂ)
    (g : Slot (LeafPlacement.layout m) → Air I A (c.X i))
    (h : Slot (LeafPlacement.layout m') → Air H B (c.Y i))

local notation "DFT₀" => (dftGate (fun i => P * c.w.m i) ⨷ idG :
  beltP P c.w.m ◇ j.X ⇝ beltP P c.w.m ◇ j.X)
local notation "U₀" => (fun l => invG DFT₀ ⨟ j.motion l ⨟ DFT₀)
local notation "scalar" => (fun l => glTens ((1 : Air H B M), h l))
local notation "order₀" => Equiv.prodCongr ρ (Equiv.refl (c.Y i))

/-- The exact moving-unit hypothesis of `placement_eval`. The moving
sample and scalar are compared on their own restrictions of the bank
port. Their inputs are the original leaves without any tray slots. -/
theorem motion_eval (hj : js ≠ jc) (hp : p₀.σ = σ.comp ι)
    {a : Port I A .arch} {b : Port H B .arch}
    (ha : a = ⟨σ.comp φ, p₀.z ∘ ψ⟩) (hb : b = ⟨σ.comp χ, p₀.z ∘ ξ⟩)
    (hu : ∀ l, upU ι (u l) = jointPump (P * c.w.m i) (Equiv.refl (c.X i)) order₀
      js jc (v.leg hS i) φ χ ψ ξ (g l.1) (scalar l.2))
    (hg : ∀ l, ReadsBelt c (j.src l) j.θ z i js jc a (g l))
    (hh : ∀ l, Reads b (h l) ((j.g l).mat i) ((j.g l).back i)) :
    ∀ l, AbsoluteGate p₀.σ p₀.z (u l) ∧
      (invG assocG ⨟ (U₀ l ⨷ idG) ⨟ assocG : beltP P c.w.m ◇ j.register ⇝ _).mat i =
        (p₀.evalM (u l).val).submatrix (v.leg hS i) (v.leg hS i) := by
  intro l
  have hs := (Reads.one (X := M)).tensor (hh l.2)
  change _ ∧ (invG assocG ⨟ ((invG DFT₀ ⨟ pairedGate
    (LeafLinks.sampled c (j.src l.1) j.θ z) (j.scalarGate l.2) ⨟ DFT₀) ⨷ idG) ⨟ assocG :
    beltP P c.w.m ◇ j.register ⇝ _).mat i = _
  rw [paired_conj]
  refine jointPump_eval (W := c.F.W) (X := c.X.post) (Y := j.M ◇ c.Y.post)
    (A := ampR j.X q) (fun i => P * c.w.m i)
    (LeafLinks.sampled c (j.src l.1) j.θ z) (j.scalarGate l.2) i
    (Equiv.refl (c.X i)) order₀ (v.leg hS i) hj φ χ ψ ξ (g l.1) (scalar l.2)
    ι σ hp ha hb (hu l) (hg l.1).1 ⟨hs.abs, hs.abs_inv⟩ (hg l.1).2 ?_
  rw [hs.mat]
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp [Columns.scalarGate, Matrix.kroneckerMap_apply, Matrix.one_apply]

end Columns.Charts

end Bank

open OAI.AlgebraicGeometry.ZilberPink
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Schanuel.ThermalPrice SeedEstimates PriceBounds
open scoped Grid

attribute [local instance] mask_full Sampling.full

variable [OriginalSpaceLaws] {k ε e : ℝ} {w : Regime}
    {U : Ultrafilter ℕ} {τ : ℕ → ℕ} {T : ∀ i, Thermal (VolumeComparison.tick (τ i))}
    {a : ThermalSamples.Sample k U τ T} [a.c.fuel.Policy]
    [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
    {I : a.c.fuel.SynchronizedShift a.c.fuel.A}
    {M : ℕ → Reg ℕ} {s : Seeds I M w ε}
    (p : SamplingData (a := a) s e) (v : WindowCalendar w k e)
    {r n : ℕ} {b : (fest I M).Cast} (hb : b.n = r + 3) (φ : Phases n)
    (z : UnitAddTorus (Fin n))
    {m m' : Menu} (hm : s.d.meal.menu = m) (hm' : s.d'.meal.menu = m')
    (hr : Rates ((fest I M).K b.n) a.c.pod s.ℓ s.σ (s.g b.n))
    (hv : GateModulus a.c s.ℓ s.σ s.g)
    (hr' : Rates ((fest I s.M').K b.n) a.c.pod s.ℓ' s.σ' (s.g' b.n))
    (D : s.Disk b)

local notation "mark" => SamplingData.sample p v r b hb φ
local notation "chart₀" => Seeds.Realized.chart (mark) D
local notation "θ₀" => (fun u => angles φ.u φ.j (z, u))
local notation "θ₁" => angles φ.u' φ.j' (z, φ.θ)
local notation "src₀" => seedSource (a := a) (s := s) (b := b) hm hr hv
local notation "slot₀" => atSlot s.d.meal (same s.d.meal hm)
local notation "slot₁" => atSlot s.d'.meal (same s.d'.meal hm')
local notation "g₀" => (fun l i => collect (RecoveryOrders.K (fest I M) b.n) i
  (fun j => s.g b.n j i) ((slot₀) l))
local notation "g₁" => (fun l i => collect (RecoveryOrders.K (fest I s.M') b.n) i
  (fun j => s.g' b.n j i) ((slot₁) l))

/-- The two unpadded hypotheses of `motion_eval` for the actual slots of
`seedColumns`. The chosen event works for every pair of occurrences.
The moving field here is the slice field, so `ReadsBelt.of_samples`
can be used when the stored arithmetic field differs. -/
theorem seed_readings (fixed : ∀ u v, φ.u.shift u φ.j = φ.u.shift v φ.j) :
    ∀ᶠ i in (chart₀).F.W.U,
      (∀ l, ReadsBelt chart₀ (src₀ l) θ₀ z i true false
        (s.ℓ.port s.σ (θ₀ ((chart₀).angles z i))) (g₀ l i)) ∧
      (∀ l, LeafGates.Reads (X := (chart₀).Y i) (s.ℓ'.port s.σ' θ₁) (g₁ l i)
        ((scalarGate hr' θ₁ (slot₁ l)).mat i) ((scalarGate hr' θ₁ (slot₁ l)).back i)) := by
  refine Eventually.and (eventually_all.mpr fun l => ?_) (eventually_all.mpr fun l => ?_)
  · exact readsBelt_of_branch (c := chart₀) (src₀ l) z φ.u φ.j s.ℓ s.σ (g₀ l) fixed
      (collect_reads hr (slot₀ l))
  · exact (scalarGate_reads hr' (slot₁ l)).mono fun _ hi => hi θ₁

end
end SectionConjecture.LogBound.PriceChange
