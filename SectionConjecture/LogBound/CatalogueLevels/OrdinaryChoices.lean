import SectionConjecture.LogBound.CatalogueLevels.FullReadings

/-!
# Ordinary products and rays before taking any samples

Proof-ProbeGrids §§5–6 and trcal 45–55, 129–163. Keep the two relabelled
band products of the displays at their original scale. The cap estimate
holds before passing to measured grids. The representation proof only
reads eventually good lifts, so products on discarded lifts can instead
be specified in advance. All five ordinary rays use a single speed bound
depending only on the format, margin and reading time.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.JointPlan

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds
open Nonstandard Grid ValuedLattice
open scoped Alphabet
open Filter Topology
open Active Active.Stage Realization MeasuredFlags Centres

attribute [local instance] Frame.finite Wires.mainA Wires.mainB Wires.arcA Wires.arcB

variable {S : MarkedWires.Shape} {V : Flags.Survey} {sch : V.Schedule} {h d : ℕ}
  {N : ℕ} {vr : Grid.Rates}

namespace ProbeProducts

attribute [local instance] Arena.Facts.holds StateSpace.CoreLaw.holds
  MarkedWires.Family.first MarkedWires.Family.second

/-- Band restriction, the two character relabellings, pairing and the final regrouping
all preserve the caps. No assumption on the lift or its display is needed. -/
theorem pairedPoint_caps (a : MarkedWires.Family S h d) (s : ℕ) (Q : GridInputs.Input sch)
    (P : ℕ) (W : ∀ i, LocalScale (Q.engine i).arena) (u : ℕ → ℕ) (σ : ℕ → ℝ)
    (i : ℕ) (D : Display S) :
    Arena.Caps ScaleCap.l ScaleCap.u (pairedPoint a s Q P W u σ i D) := by
  unfold pairedPoint ProbePairing.product longPoint shortPoint
  apply Arena.Caps.run
  apply Arena.Caps.pack
  · apply Arena.Caps.run
    exact StateSpace.caps_restrict _ _
  · apply Arena.Caps.run
    exact StateSpace.caps_restrict _ _

/-- Transfer is insensitive to any prescribed changes off the good set. -/
theorem Reps.congr_good {a : MarkedWires.Family S h d} {s : ℕ} {Q : GridInputs.Input sch}
    {G : GridInputs.Layer Q N vr} {σ : ℕ → ℝ} {Γ : ℕ → Type}
    {good : ∀ i, Set (Γ i)} {disp : ∀ i, Γ i → Display S}
    {p p' : ∀ i, Γ i → (Q.engine i).arena (wireAt a s sch.scale i).X}
    (hp : Reps a s Q G σ good disp p)
    (he : ∀ᶠ i in (Q.Z.U : Filter ℕ), ∀ x ∈ good i, p' i x = p i x) :
    Reps a s Q G σ good disp p' := by
  intro u v hu c U hU hl hz l hgood
  have hs : {i | p' i (l i) = p i (l i)} ∈ indices hU := by
    rw [hl]
    filter_upwards [he, hgood] with i hi hg using hi _ hg
  filter_upwards [hp hu U hU hl hz l hgood, (mem hU).mp hs,
    hU.eventually (pointAt_congr a s Q (fun i => p' i (l i)) (fun i => p i (l i)))]
    with q hq ht hc
  intro _ _ _ g y hg hsheet e
  rw [hc q.i ht]
  exact hq g y hg hsheet e

end ProbeProducts

namespace Frame

open ProbeProducts ProbeReadings

variable (f : Frame S h d) {Q : GridInputs.Input sch} (G : GridInputs.Layer Q N vr)
  (P : ℕ) (u : ℕ → ℕ) (σ : ℕ → ℝ) (width ε : ℝ)

/-- The common product on the entire lift fibre, in the original register. -/
def commonProduct (i : ℕ) (x : f.Γ i) : f.CommonAt Q width ε i :=
  pairedPoint f.common ((S.format width).levels ε) Q P G.sheet u σ i (f.mainFlags i x)

/-- The arc product for the same lift on the same sheet. -/
def arcProduct (i : ℕ) (x : f.Γ i) : f.ArcAt Q width ε i :=
  pairedPoint f.arc ((S.format width).levels ε) Q P G.sheet u σ i (f.arcFlags i x)

variable {f G P u σ width ε} {t : ℕ}

/-- Install the transferred products with five ordinary rays at the preassigned speed.
The products must agree with the two concrete displayed products on good lifts eventually.
On discarded lifts only the caps are needed. -/
theorem exists_ordinary_of_products (he : 0 < ε) (hu : ∀ i, u i = sch.scale i ^ 2)
    (hP : P + 1 ≤ N) (hr : f.Ranged P Q.Z.U)
    (hf : (f.wires sch.scale width ε).Fits u Q.Z.U)
    (common : ∀ i, f.Γ i → f.CommonAt Q width ε i)
    (arc : ∀ i, f.Γ i → f.ArcAt Q width ε i)
    (hp : ∀ᶠ i in (Q.Z.U : Filter ℕ), ∀ x ∈ f.good i,
      common i x = f.commonProduct G P u σ width ε i x ∧
      arc i x = f.arcProduct G P u σ width ε i x)
    (hc : ∀ᶠ i in (Q.Z.U : Filter ℕ), ∀ x,
      Arena.Caps ScaleCap.l ScaleCap.u (common i x) ∧
      Arena.Caps ScaleCap.l ScaleCap.u (arc i x)) :
    ∃ L : f.LayerDistances Q G width ε σ t,
      L.common = common ∧ L.arc = arc ∧ L.AllProductCaps ∧
      OrdinaryRays f Q width ε t L.rayF L.rayE L.rayGraph L.rayV L.rayH ∧
      L.RayBounds (raySpeed S width ε t) := by
  have hw := sch.strictMono.tendsto_atTop.mono_left Q.free
  obtain ⟨_, _, om, oa, _⟩ := (f.wires sch.scale width ε).bounds he hf hu hw
  obtain ⟨rF, rE, rG, rV, rH, ho, hR, hb⟩ :=
    exists_rays_at_speed (width := width) (ε := ε) (t := t) f Q om oa
  have hcom : CommonReps f Q G width ε σ common := by
    refine Reps.congr_good (a := f.common) (s := (S.format width).levels ε)
      (Q := Q) (G := G) (σ := σ) (good := f.good) (disp := f.mainFlags)
      (p := f.commonProduct G P u σ width ε) (p' := common) ?_
      (hp.mono fun i hi x hx => (hi x hx).1)
    exact pairedPoint_reps f.common width ε Q hu G hP f.good f.mainFlags
      (hr.marker.mono fun i hi x hx j => (hi x hx j).1)
      (hr.flags.mono fun i hi x hx => ⟨(hi x hx).1, (hi x hx).2.1⟩) σ
  have harc : ArcReps f Q G width ε σ arc := by
    refine Reps.congr_good (a := f.arc) (s := (S.format width).levels ε)
      (Q := Q) (G := G) (σ := σ) (good := f.good) (disp := f.arcFlags)
      (p := f.arcProduct G P u σ width ε) (p' := arc) ?_
      (hp.mono fun i hi x hx => (hi x hx).2)
    exact pairedPoint_reps f.arc width ε Q hu G hP f.good f.arcFlags
      (hr.marker.mono fun i hi x hx j => (hi x hx j).2)
      (hr.flags.mono fun i hi x hx => ⟨(hi x hx).2.2.1, (hi x hx).2.2.2⟩) σ
  let L : f.LayerDistances Q G width ε σ t :=
    { common, arc, rayF := rF, rayE := rE, rayGraph := rG, rayV := rV, rayH := rH
      common_rep := hcom, arc_rep := harc, rays := hR }
  exact ⟨L, rfl, rfl, hc, ho, hb⟩

/-- Use the actual paired products on every lift. In particular their identity on the full
fibre, the caps, the ray depths and the speed bound all refer to one choice of distances. -/
theorem exists_ordinary (G : GridInputs.Layer Q N vr) (σ : ℕ → ℝ)
    (he : 0 < ε) (hu : ∀ i, u i = sch.scale i ^ 2)
    (hP : P + 1 ≤ N) (hr : f.Ranged P Q.Z.U)
    (hf : (f.wires sch.scale width ε).Fits u Q.Z.U) :
    ∃ L : f.LayerDistances Q G width ε σ t,
      L.common = f.commonProduct G P u σ width ε ∧
      L.arc = f.arcProduct G P u σ width ε ∧ L.AllProductCaps ∧
      OrdinaryRays f Q width ε t L.rayF L.rayE L.rayGraph L.rayV L.rayH ∧
      L.RayBounds (raySpeed S width ε t) := by
  apply exists_ordinary_of_products he hu hP hr hf
  · exact .of_forall fun i x _ => ⟨rfl, rfl⟩
  · exact .of_forall fun i x =>
      ⟨pairedPoint_caps f.common _ Q P G.sheet u σ i (f.mainFlags i x),
       pairedPoint_caps f.arc _ Q P G.sheet u σ i (f.arcFlags i x)⟩

end Frame

end

end SectionConjecture.LogBound.JointPlan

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

local instance ordinaryChoicesSpaceLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance ordinaryChoicesDigit : Digit := ⟨2, Nat.prime_two⟩

variable {a : RowAssembly.Lists r E D B t d R} {place : Reverse.Place p}
  {ha : r.Affine} {hc : a.Costs place} {z : Construction.Regime} {sel : ℕ → ℕ → ℕ → ℕ}
  (u : ((RowAssembly.Lists.design ha hc z).plan.experiments sel).s.Schedule)

open PeriodBounds
local instance ordinaryChoicesArena : Arena.Facts := Arena.Facts.holds

attribute [local instance] JointPlan.Frame.finite JointPlan.Frame.metric

open PassiveWindows ProductDisks

namespace PhysicalLayer

variable {u} {S : MarkedWires.Shape} {width : ℝ} {N l₀ : ℕ}
  {y : PhysicalLayer u N l₀}
  {σ : ℕ → ℝ} {frame : JointPlan.Frame S (2 * f.π.a) d}

/-- For the retained layer, choose both products at one common working radius. Keep the
radius and the two identities so later comparisons can refer to the original flags.
The speed depends on neither that radius nor the retained exponents. -/
theorem Displays.ordinary (g : y.Displays frame width σ) (t₀ : ℕ) :
    ∃ P : ℕ, P + 1 ≤ N ∧
      frame.Displayed (Register.schedule u r.round).scale (Register.retained u r.round).k P
        y.L.toFilter ∧
      frame.common.Room (Register.schedule u r.round).scale (Register.retained u r.round).k P
        y.L.toFilter ∧
      frame.arc.Room (Register.schedule u r.round).scale (Register.retained u r.round).k P
        y.L.toFilter ∧
      ∃ L : frame.LayerDistances (ThermalSamples.input u y.V y.free) y.g width r.window.lambda₀ σ t₀,
      L.common = frame.commonProduct y.g P (Register.retained u r.round).k σ width r.window.lambda₀ ∧
      L.arc = frame.arcProduct y.g P (Register.retained u r.round).k σ width r.window.lambda₀ ∧
      L.AllProductCaps ∧ ProbeReadings.OrdinaryRays frame (ThermalSamples.input u y.V y.free)
        width r.window.lambda₀ t₀ L.rayF L.rayE L.rayGraph L.rayV L.rayH ∧
      L.RayBounds (raySpeed S width r.window.lambda₀ t₀) := by
  obtain ⟨P, hP, hd, hc, ha⟩ := g.ranges
  exact ⟨P, hP, hd, hc, ha, JointPlan.Frame.exists_ordinary y.g σ r.window.positive
    (Register.square u r.round) hP hd.toRanged g.fits⟩

end PhysicalLayer

end

end SectionConjecture.LogBound.CatalogueLevels
