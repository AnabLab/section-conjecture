import SectionConjecture.LogBound.CatalogueLevels.RetainedLayer

/-!
# Sampling the prescribed products and reference rays

Proof-ProbeGrids §§5–6, Lemma 17.1 (trrank 293–360) and pometric
176–218. For the native comparison the successive restrictions can
require particular lift choices. The measured profiles on a layer
are still usable with those choices. Keep both measured points and
all profile data, and obtain the probes again for those points at
the prescribed ordinary distances.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds
open Nonstandard Grid ValuedLattice
open scoped Alphabet
open Filter Topology
open Active Active.Stage Realization MeasuredFlags JointPlan JointPlan.Centres

attribute [local instance] Frame.finite Lifts.finite Wires.mainA Wires.mainB Wires.arcA Wires.arcB

variable {V : Flags.Survey} {sch : V.Schedule} {Q : GridInputs.Input sch} {N : ℕ} {vr : Grid.Rates}
  {G : GridInputs.Layer Q N vr} {S : MarkedWires.Shape} {h d R t : ℕ} {width ε : ℝ}
  {σ : ℕ → ℝ} {B : Scales.Band} {f : Frame S h d}

namespace JointPlan.Frame.LayerDistances

variable (D : f.LayerDistances Q G width ε σ t) (u v : ℕ → ℕ)

/-- The probe conclusion for the actual products and rays of D.
The points of the two sheets are inputs, so the same cells and
profiles can be kept through this change. -/
def ProbesAt : Prop :=
  let F : Bands := ⟨S.format width, S.format width⟩
  let K := f.wires sch.scale width ε
  ∀ {c : ℕ} (U : Ultrafilter (Active.Stage u v c))
    (hU : Tendsto Active.Stage.world U.toFilter World.good),
    indices hU = Q.Z.U → PreservesZero U Q.Z.U →
    ∀ z : ((f.withDistances D.distance).lifts sch.scale width ε t).Sample,
      ((f.withDistances D.distance).lifts sch.scale width ε t).Good z Q.Z.U →
      ∀ (X : Points (F.diagram ε K.P).r sch.scale u v c) (Y : Points K.a sch.scale u v c),
        MeasuredPoints K.b Q f.mainFlags z G.sheet (N - 1) σ U X →
        MeasuredPoints K.e Q f.arcFlags z G.sheet (N - 1) σ U Y →
        Nonempty (Probes (F.diagram ε K.P) z X Y U t
          (slots z ((f.withDistances D.distance).lifts sch.scale width ε t).x))

/-- The measured conclusion on a particular realization of the ordinary
products and rays. It retains the two full point identifications. -/
def OnPhysical (B : Scales.Band) (R : ℕ) : Prop :=
  let A := f.wires sch.scale width ε
  ∀ c : ℕ, 1 ≤ c → ∀ (U : Ultrafilter (Active.Stage u v c))
    (hU : Tendsto Active.Stage.world U.toFilter World.good),
    indices hU = Q.Z.U → PreservesZero U Q.Z.U →
    ∀ z : ((f.withDistances D.distance).lifts sch.scale width ε t).Sample,
      ((f.withDistances D.distance).lifts sch.scale width ε t).Good z Q.Z.U →
      ∀ H : Ranks.Hodge h d R,
        ∃ p : (f.withDistances D.distance).Sampled sch.scale width ε B U R t z,
          p.H = H ∧ OnProfile f.mainFlags z p.main ∧ OnProfile f.arcFlags z p.arc ∧
          MeasuredPoints A.b Q f.mainFlags z G.sheet (N - 1) σ U p.X ∧
          MeasuredPoints A.e Q f.arcFlags z G.sheet (N - 1) σ U p.Y

variable {u v}

/-- Switch only the probes. This requires no equality between the
two choices of restriction charts or even between their readings. -/
theorem replace_probes {L : f.LayerDistances Q G width ε σ t}
    (hl : L.OnPhysical u v B R) (hp : D.ProbesAt u v) :
    D.OnPhysical u v B R := by
  intro c hc U hU he hz z hg H
  obtain ⟨p, hH, hm, ha, hX, hY⟩ := hl c hc U hU he hz z hg H
  obtain ⟨pr⟩ := hp U hU he hz z hg p.X p.Y hX hY
  exact ⟨⟨p.X, p.Y, p.H, p.y, p.bounded, p.main, p.arc, pr⟩, hH, hm, ha, hX, hY⟩

end JointPlan.Frame.LayerDistances

namespace GridInputs.Layer

variable {K : ℕ → ℕ} {x : ℝ} {P : ℕ → Prop} {u : Scales.Rounded K x P}

/-- The choice of the grid and the generic exponent precedes the
specification of the physical charts. Use that choice without
repeating the construction of the points on the grids. -/
theorem Readings.prescribed (hr : G.Readings u B S h d R t width ε σ)
    (D : f.LayerDistances Q G width ε σ t) {M : ℕ} (hM : M + 1 ≤ N)
    (hd : f.Displayed sch.scale u.k M Q.Z.U)
    (hc : f.common.Room sch.scale u.k M Q.Z.U) (ha : f.arc.Room sch.scale u.k M Q.Z.U)
    (hH : f.ArcOrders sch.scale width ε Q.Z.U) (hA : f.ActiveCosts u.k σ Q.Z.U)
    (hf : (f.wires sch.scale width ε).Fits u.k Q.Z.U)
    (hp : D.ProbesAt u.k u.depth) : D.OnPhysical u.k u.depth B R := by
  obtain ⟨L, _, hl⟩ := hr.2 f hM hd hc ha hH hA hf
  exact D.replace_probes (L := L) hl hp

end GridInputs.Layer
end
end SectionConjecture.LogBound
