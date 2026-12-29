import SectionConjecture.LogBound.TraceCharts.DisplayedHot
import SectionConjecture.LogBound.TraceCharts.CuspPort
import SectionConjecture.LogBound.TraceCharts.TablePorts
import SectionConjecture.LogBound.TraceCharts.HotBase

/-!
# The hot vertex on the actual displayed line

Project the position of the original cusp, the action on its sheet
and the identification of both base rings at the same ticket.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors AlgebraicGeometry
open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration Tangent Transport
open SeedEstimates.CircleSeed.GeometricTree SeedEstimates.CircleSeed.GeometricTree.Ordinary
open SeedEstimates.CircleSeed.GeometricTree.Ordinary.SectionPorts
open SeedEstimates.RootedSweep SeedEstimates.RootedSweep.RoomCap SeedEstimates.GeneratingLine
open SeedEstimates.ArchSlice MarkedCharts.HallFrames SeedEstimates.CuspLine EtalePathAction
open HodgeBounds.FourierGates

attribute [local instance] SeedEstimates.CircleSeed.GeometricTree.Ordinary.SectionPorts.hotDigit

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} {σ : k →+* ℂ} {O : OriginChart G}
  {s : V.family.Normalized O} {ι : Type} {z : ι → O.R}

namespace SeedLines

variable {S : Type} {J I H : S → Type} {D : ∀ t, B.Paths (J t) (I t) (H t)}
  {C : (Centre.Paths.jointPaths D).OnCover s z σ} {a : SeedLines C}
  {F : ∀ t, SeedFrames (a.line t).cage.W}
  [Fintype S] {levels : S → ℕ}
  {e₀ : ℕ+} {he₀ : ∀ i, Nat.card (GL (F i).I (ZMod (2 ^ levels i))) ∣ e₀.val}
  [DecidableEq S] [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
  [Nontrivial (C.P.Cover B.ring)]

variable {v₁ v₂ : Σ t, J t} {K' : ℕ} [Tangent.Current]
    (d : a.DisplayedHot F levels e₀ he₀ v₁ v₂ K')

local notation "W₀" => a.actualDesk F levels e₀ he₀ v₁ v₂
local notation "E₀" => rooted d.Fc.C d.Fc.G.cusp d.ℓ.d
local notation "π₀" => projection d.Fc.C d.Fc.G.cusp d.ℓ.d
local notation "x₀" => d.σ₀.comp d.tp.β

omit [Fintype S] [∀ i, Fintype (J i)] in
/-- Project the installed coefficients and the actual frame indices out
of the one displayed record. -/
theorem DisplayedHot.project :
    (⟨(a.line v₂.1).hall, (a.line v₂.1).M.D.toSpread⟩ : Σ J : Hall, J.A →+* B.ring) =
      ⟨d.Fc.J, d.spread⟩ ∧ (F v₂.1).I = (F v₁.1).I := by
  constructor
  · exact congrArg (fun x : (Σ A : Hall, Σ D : Cage A, Σ _ : SeedFrames D.W,
        (A.A →+* B.ring) × A.A × (Fin (d.length + 1) → A.A)) =>
      (⟨x.1, x.2.2.2.1⟩ : Σ J : Hall, J.A →+* B.ring)) d.record
  · exact congrArg (fun x : (Σ A : Hall, Σ D : Cage A, Σ _ : SeedFrames D.W,
        (A.A →+* B.ring) × A.A × (Fin (d.length + 1) → A.A)) => x.2.2.1.I) d.record

/-- At a cusp the given seed produces the actual projected sheet. -/
theorem DisplayedHot.cuspPort :
    Nonempty ((a.line v₂.1).CuspPort (he₀ v₂.1) v₂.2
      (AtOrder.base a F levels e₀ he₀ d.ticket) d.w.M d.tp.table.base
      (AtOrder.point a F levels e₀ he₀ d.ticket v₂)) := by
  have hc := d.cusp
  rw [d.first] at hc
  exact (a.line v₂.1).cusp_port (he₀ v₂.1) v₂.2 d.pos d.fit
    (AtOrder.base a F levels e₀ he₀ d.ticket) d.w.M d.tp.table.base
    (AtOrder.point a F levels e₀ he₀ d.ticket v₂) hc d.bottom_eq d.chart

/-- The reindexed room for the specified occurrence and its original joint point. -/
abbrev DisplayedHot.Port :=
  (a.line v₂.1).CuspPort (he₀ v₂.1) v₂.2 (AtOrder.base a F levels e₀ he₀ d.ticket)
    d.w.M d.tp.table.base (AtOrder.point a F levels e₀ he₀ d.ticket v₂)

/-- Read the right seed of the common desk at the issued table point. -/
theorem DisplayedHot.seedPt (port : d.Port) :
    ((d.σ₀.comp d.ticket).comp (W₀).κ).comp
      (((algebraMap _ (a.Desk v₁ v₂)).comp (a.deskInr v₁.1 v₂.1)).comp port.back.toRingHom) = x₀ := by
  have right := desk_seed_point (a := a) (F := F) (levels := levels) (v₁ := v₁) (v₂ := v₂)
    (d.σ₀.comp (AtOrder.base a F levels e₀ he₀ d.ticket))
  refine RingHom.ext fun z => ?_
  exact (RingHom.congr_fun right (port.back z)).trans
    (congrArg d.σ₀ (RingHom.congr_fun (port.point.trans d.origin.symm) z))

/-- The full displayed record gives the correct spread map after passing
through the inverse of the actual base identification. -/
theorem DisplayedHot.spreadBack (port : d.Port) :
    (a.line v₂.1).M.D.toSpread.comp port.back.toRingHom = d.spread := by
  refine table_spread (H := (a.line v₂.1).hall) (J := d.Fc.J) _ _ d.project.1 port.back.symm ?_
  intro r
  let y := port.back.symm r
  exact (heq_of_eq (d.tp.table.base.apply_symm_apply y).symm).trans
    ((d.original.1 (d.tp.table.base.symm y)).trans
      ((port.back_eq y).symm.trans (heq_of_eq (port.back.apply_symm_apply r))))

set_option maxHeartbeats 400000 in
/-- Each actual arm has the same face at the hot tip and the seed
centre before any choice of a ray. -/
theorem DisplayedHot.face (port : d.Port) (i) (arm : Arm E₀ (d.Fc.O.B i) d.ℓ.d)
    (maps : (π₀).comp (d.Fc.f i).ψ = arm.sq.openMap) :
    (((algebraMap _ (a.Desk v₁ v₂)).comp (a.deskInr v₁.1 v₂.1)).comp
      port.back.toRingHom).comp arm.sq.face =
      (((W₀).tipBase d.hc).comp d.f.ψ).comp (d.dp.face i).ψ := by
  have h := d.valid.2.1 i arm maps
  have pair := tip_cusp_face (a := a) (F := F) (levels := levels) (e₀ := e₀) (he₀ := he₀)
    (v₁ := v₁) (v₂ := v₂) d.hc (d.left.comp (d.dp.face i).ψ)
    (port.back.toRingHom.comp arm.sq.face)
    (RingHom.ext fun z => (RingHom.congr_fun h.symm z).trans
      (RingHom.congr_fun (d.spreadBack port).symm (arm.sq.face z)))
  exact RingHom.ext fun z => (RingHom.congr_fun pair z).trans
    (congrArg ((W₀).tipBase d.hc) (RingHom.congr_fun d.valid.1.symm ((d.dp.face i).ψ z)))

end SeedLines
end SectionConjecture.LogBound.TraceCharts
