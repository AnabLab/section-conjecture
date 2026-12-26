import SectionConjecture.LogBound.CatalogueLevels.OrdinaryChoices
import SectionConjecture.LogBound.CatalogueLevels.RetainedCentres

/-!
# Centres and ordinary products at the chosen mode

On the retained layer, select one table for both displays at the supplied mode.
The ordinary products, rays and centre calculation use that table on the same grid.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.CatalogueLevels

noncomputable section

open SAV AV SmallDivision Counterexample.Coordinates.Prepared
open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open Filter Topology Flags JointPlan Realization RowAssembly.Lists JointInputs RetainedTests
open MeasuredFlags OAI.AlgebraicGeometry.ZilberPink.Nonstandard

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

local instance centresModeSpaceLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance centresModeDigit : Digit := ⟨2, Nat.prime_two⟩

variable {a : RowAssembly.Lists r E D B t d R} {place : Reverse.Place p}
  {ha : r.Affine} {hc : a.Costs place} {z : Construction.Regime} {sel : ℕ → ℕ → ℕ → ℕ}
  (u : ((RowAssembly.Lists.design ha hc z).plan.experiments sel).s.Schedule)

open PeriodBounds
local instance centresModeArena : Arena.Facts := Arena.Facts.holds

attribute [local instance] JointPlan.Frame.finite JointPlan.Frame.metric

open PassiveWindows ProductDisks

namespace PhysicalLayer

variable {u}

/-- Use ordinary products at the same radius for the two displays. The required
centre statement on these particular products depends only on the indicated
simultaneous lift condition. See Proof-ProbeGrids §§5–6 and trrank 293–360. -/
def OrdinaryCentres {N l₀ : ℕ} (Y : PhysicalLayer u N l₀)
    {S : MarkedWires.Shape} (F : JointPlan.Frame S (2 * f.π.a) d)
    (width : ℝ) (σ : ℕ → ℝ) (R₀ : ℕ) (lifts : Prop) : Prop :=
  let w := (Register.schedule u r.round).scale
  let k := (Register.retained u r.round).k
  ∀ t₀, ∃ M : ℕ, M + 1 ≤ N ∧
      F.Displayed w k M Y.L.toFilter ∧
      F.common.Room w k M Y.L.toFilter ∧ F.arc.Room w k M Y.L.toFilter ∧
      ∃ L : F.LayerDistances (ThermalSamples.input u Y.V Y.free) Y.g
        width r.window.lambda₀ σ t₀,
        L.common = F.commonProduct Y.g M k σ width r.window.lambda₀ ∧
        L.arc = F.arcProduct Y.g M k σ width r.window.lambda₀ ∧
        L.AllProductCaps ∧ ProbeReadings.OrdinaryRays F (ThermalSamples.input u Y.V Y.free)
          width r.window.lambda₀ t₀ L.rayF L.rayE L.rayGraph L.rayV L.rayH ∧
        L.RayBounds (raySpeed S width r.window.lambda₀ t₀) ∧
        (lifts → L.HasCentres k (Register.retained u r.round).depth r.window.toBand R₀)

/-- Use the centre test on the ordinary distances once simultaneous lifts exist. -/
theorem Displays.ordinary_centres {N l₀ R₀ : ℕ} {Y : PhysicalLayer u N l₀}
    {S : MarkedWires.Shape} {F : JointPlan.Frame S (2 * f.π.a) d}
    {width : ℝ} {σ : ℕ → ℝ} {lifts : Prop}
    (h : Y.Displays F width σ)
    (hh : lifts → ∀ t₀ (L : F.LayerDistances (ThermalSamples.input u Y.V Y.free) Y.g
      width r.window.lambda₀ σ t₀),
      L.HasCentres (Register.retained u r.round).k (Register.retained u r.round).depth
        r.window.toBand R₀) :
    Y.OrdinaryCentres F width σ R₀ lifts := by
  intro t₀
  obtain ⟨M, hM, hd, hc, ha, L, hp, hp', hcaps, hrays, hspeed⟩ := h.ordinary t₀
  exact ⟨M, hM, hd, hc, ha, L, hp, hp', hcaps, hrays, hspeed, fun hs => hh hs t₀ L⟩

open JointPlan.Centres Groups MarkedWires

attribute [local instance] fibreFintype LiftPairing.fibreNonempty

variable {N l₀ R₀ : ℕ} (Y : PhysicalLayer u N l₀)
  {W I X O : FI} {band : CentralBand}
  (common arc : WireSide W (2 * f.π.a) d R₀ band)
  {S₀ E₀ K : Type} [CommRing S₀] [CommRing E₀] [Algebra S₀ E₀]
  [Field K] [IsAlgClosed K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
  [Module.Free S₀ E₀] [Module.Finite S₀ E₀] [Algebra.Etale S₀ E₀] [Nontrivial E₀]
  (P : LiftPairing (S := S₀) E₀ K) (v : ℕ → K →+* ℂ)
  (energy C : ℝ) (n : ℕ)
  {a₁ s₁ : ℝ} {ready : ℕ → ℚ → ℚ → ℕ → Prop}
  (q : (Register.retained u r.round).RetainedPair r.window.toBand Y.L ready a₁ s₁)

/-- Use a common mode on the retained pair to choose one table of lift calculations.
The two displays and both ordinary products use the actual table. Simultaneous shifts on
its two presentations give the centre test on these same distances.
See trrank 293–360 and Proof-ProbeGrids §§5–6. -/
theorem centres_and_ordinary_of_mode (hN : band.radius + 1 ≤ N)
    (hr : Module.finrank ℤ common.source.read.ker = Module.finrank ℤ arc.source.read.ker)
    (hd : 0 < d) (hR : d < R₀) (H : Ranks.Hodge (2 * f.π.a) d R₀)
    (ha : ∀ i, (arc.polynomial ((Register.schedule u r.round).scale i)).c = 0)
    (keep : ∀ i, P.Γ i → LiftMatrices W I X O (2 * f.π.a) d R₀ → Prop)
    (mode : ℕ → ℕ)
    (hready : ∀ᶠ i in Y.L.toFilter, ready i (q.α i) (q.σ i) (mode i)) :
    let w := (Register.schedule u r.round).scale
    let k := (Register.retained u r.round).k
    let σ := fun i => (q.σ i : ℝ)
    let test := P.centreTest common arc r.window.toBand energy w k H keep
    (∀ᶠ i in Y.L.toFilter, ready i (q.α i) (q.σ i) (mode i) → ∀ x, ∃ z,
      P.available common arc v energy w k σ C n test i x z) →
    ∃ T : ∀ i, P.Γ i → Option (LiftMatrices W I X O (2 * f.π.a) d R₀),
      (∀ i x z, T i x = some z → test i x z) ∧
      ∀ D : ∀ i, P.Γ i → MeasuredFlags.Reference (2 * f.π.a) d → ℝ,
        let F := P.pairedFrame common arc v energy w k σ C n T D
        Y.Displays F band.width σ ∧
        (∀ᶠ i in Y.L.toFilter, ready i (q.α i) (q.σ i) (mode i) ∧
          F.good i = Set.univ ∧ ∀ x, ∃ z, T i x = some z ∧
            P.available common arc v energy w k σ C n test i x z) ∧
        Y.OrdinaryCentres F band.width σ R₀
          (∃ m m', let e := P.pairedPresentations common arc energy v w k σ C n T D ha m m'
            e.bounded Y.L.toFilter ∧ ∀ᶠ i in Y.L.toFilter, ∀ x ∈ F.good i, e.LiftsAt i x) := by
  intro w k σ test ht
  -- The selected mode has already passed. The fixed-mode premise of
  -- centres_of_lifts is therefore redundant, even at the initial mode.
  have hlifts : ∀ᶠ i in Y.L.toFilter, ready i (q.α i) (q.σ i) 0 → ∀ x, ∃ z,
      P.available common arc v energy w k σ C n test i x z := by
    filter_upwards [hready, ht] with i hi htest
    exact fun _ => htest hi
  obtain ⟨T, hT, hD⟩ :=
    Y.centres_of_lifts common arc P v energy C n q hN hr hd hR H ha keep 0 hlifts
  refine ⟨T, hT, fun D => ?_⟩
  obtain ⟨hdisp, hfull, hcentre⟩ := hD D
  exact ⟨hdisp, hready.and hfull, hdisp.ordinary_centres hcentre⟩

end PhysicalLayer

end
end SectionConjecture.LogBound.CatalogueLevels
