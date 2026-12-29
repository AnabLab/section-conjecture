import SectionConjecture.LogBound.TraceCharts.DisplayedPorts
import SectionConjecture.LogBound.SeedEstimates.OpenedSheet

/-!
# The marked opening of a displayed occurrence

Trmark 189–211 and 299–318. The solution on the right of the
desk is the projection of the supplied joint point. Restore the
prefix of the same corrected ray before using the matrix.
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

section Rail

variable [Tangent.Current] {ι₁ : Type} [Fintype ι₁] [DecidableEq ι₁] {nc bound : ℕ}
    (Fc : FrameCover ι₁ nc bound) {Hl : Hall} (dp : SectionPorts Hl Fc.O) (y : Hl.Mark)
    {ℓ : PrescribedBranch ℂ} {τ : qbar →+* ℂ} {Kr : Region}
    {w : SeedEstimates.ArchSlice.Wire ⟨Groups.FI.of ι₁, Kr⟩ ℓ τ}
    (tp : TablePoint Fc.G w) (σ₀ : qbar →+* ℂ) (r : Room w.S.c w.M.F w.M.e)

-- Keep the cusp proof as an argument. The initial frame equation uses it
-- under the path and the solution, where unfolding both paths is expensive.
section
variable (hc : Fc.C.cusp)

local notation "Er" => rooted Fc.C hc ℓ.d
local notation "πr" => projection Fc.C hc ℓ.d
local notation "xr" => σ₀.comp tp.β

set_option genInjectivity false in
set_option genSizeOf false in
set_option genSizeOfSpec false in
/-- The actual arms and the two matrices for this room and rail. -/
structure RailData (j : r.D →+* (Er).A) where
  conn : ConnectedSpace (PrimeSpectrum r.D)
  arms : ∀ i, Arm Er (Fc.O.B i) ℓ.d
  uc : (edge Fc.C hc).Deck ℓ.d →+* ℂ
  ray : Ray (Er).A
  m : Fc.C.W.Mark
  so : Origin (withArcs Fc.O (dp.arcs y))
  e' : Sol (((xr).comp (Er).base).comp j) r.E
  B₀ : GL ι₁ ℤ_[2]
  G₀ : GL ι₁ ℤ_[2]

set_option maxHeartbeats 400000 in
/-- Comparisons in the same room on the chosen ray. -/
def RailData.Agrees (δ : r.E →+* qbar) (hδ : r.Over w.M.q δ)
    (issued : SeedEstimates.ArchSlice.Wire.Ticket (LetterTable.write w tp.rows))
    {j : r.D →+* (Er).A} (v : RailData Fc dp y tp σ₀ r hc j) : Prop :=
  ∃ runs : (Er).Runs v.ray xr v.uc,
    RoomCap.Reads r ∧
    (∀ i, (πr).comp (Fc.f i).ψ = (v.arms i).sq.openMap) ∧
    v.uc.comp (πr) = (Fc.C.W.loc v.m).toRingHom ∧
    AtOrigin (O := Fc.O) (fun k => (v.arms k).sq) xr v.ray
      (α := dp.arcs y) v.so ∧
    v.so.mark = projected Fc.O Fc.f v.m ∧
    j.comp (algebraMap (Polynomial w.S.A) r.D) =
      rail Fc.C hc ℓ.d tp.table.base.toRingHom ∧
    v.e'.toRingHom = σ₀.comp δ ∧
    dp.OpeningOn (F := Fc) tp y σ₀ r
      δ hδ
      (SectionPorts.originalTicket (F := Fc) tp r
        δ hδ) issued v.B₀ v.G₀ ∧
    ∀ [_conn : ConnectedSpace (PrimeSpectrum r.D)],
    let z := sol (sail (runs.path.map (compC j).continuous)) v.e'
    let w := (chosen Fc.G.full).frame tp.n v.m
    ∃ hz, ((Fc.G.levels tp.n).push (ArithmeticSystem.toDigitRing tp.n
      (v.B₀ * (Fc.A.tr v.so.prefix)⁻¹)) w.toRingHom).comp tp.table.read.toRingHom =
        RoomMarks.mark r z.toRingHom hz

-- Give the application of hotArrow the literal equation in its own coordinates.
-- Otherwise the elaborator compares the entire transported solution to unfold
-- the proof arguments for the finite étale room and the continuous map.
private theorem rail_initial (δ : r.E →+* qbar) (hδ : r.Over w.M.q δ)
    (issued : SeedEstimates.ArchSlice.Wire.Ticket (LetterTable.write w tp.rows))
    {j : r.D →+* (Er).A} (v : RailData Fc dp y tp σ₀ r hc j)
    (ok : RailData.Agrees Fc dp y tp σ₀ r hc δ hδ issued v)
    (runs : (Er).Runs v.ray xr v.uc) (hruns : runs = ok.choose)
    [ConnectedSpace (PrimeSpectrum r.D)] :
    let z := sol (sail (runs.path.map (compC j).continuous)) v.e'
    let w := (chosen Fc.G.full).frame tp.n v.m
    ∃ hz, ((Fc.G.levels tp.n).push (ArithmeticSystem.toDigitRing tp.n
      (v.B₀ * (Fc.A.tr v.so.prefix)⁻¹)) w.toRingHom).comp tp.table.read.toRingHom =
        RoomMarks.mark r z.toRingHom hz := by
  subst runs
  exact @ok.choose_spec.2.2.2.2.2.2.2.2 inferInstance

end

local notation "Er" => rooted Fc.C Fc.G.cusp ℓ.d
local notation "xr" => σ₀.comp tp.β

set_option maxHeartbeats 400000 in
/-- Construct the opening before installing this row on a joint desk. -/
private theorem rail_values [IsDomain w.S.A] (full : FullRoom r)
    (δ : r.E →+* qbar) (hδ : r.Over w.M.q δ)
    (issued : SeedEstimates.ArchSlice.Wire.Ticket (LetterTable.write w tp.rows))
    (hd : DisplayedDisk Fc dp y xr) :
    ∃ (j : r.D →+* (Er).A) (v : RailData Fc dp y tp σ₀ r Fc.G.cusp j),
      RailData.Agrees Fc dp y tp σ₀ r Fc.G.cusp δ hδ issued v := by
  obtain ⟨R, ring, alg, ev, b, χ, disk⟩ := hd
  let raw := SectionPorts.originalTicket (F := Fc) tp r δ hδ
  have h := dp.opening_from_disk (F := Fc) tp y
    σ₀ r full δ hδ raw issued rfl ev b χ rfl disk
  obtain ⟨B₀, G₀, o⟩ := h
  obtain ⟨conn, _, hr, _, view, _, _⟩ := id o
  have : ConnectedSpace (PrimeSpectrum r.D) := conn
  obtain ⟨ray, uc, m, so, runs, uc_mark, j, sx, hso, hj, carry⟩ := view
  have top := carry.opened_sheet
    (rail Fc.C Fc.G.cusp ℓ.d tp.table.base.toRingHom) (rail_X Fc.C Fc.G.cusp ℓ.d tp.table.base.toRingHom) hj
    (rail_face Fc.C Fc.G.cusp ℓ.d tp.table.base.toRingHom (xr)) hδ
    (RingHom.ext fun z => congrArg σ₀ (RingHom.congr_fun tp.origin z))
  obtain ⟨e', lifted, initial⟩ := top
  obtain ⟨_, _, _, _, _, _, ds⟩ := disk.2.2.2
  obtain ⟨D₀⟩ := ds ℓ.d
  let v : RailData Fc dp y tp σ₀ r Fc.G.cusp j := ⟨conn, D₀.A, uc, ray, m, so, e', B₀, G₀⟩
  refine ⟨j, v, runs, hr, D₀.maps, uc_mark, hso D₀.A D₀.maps, sx, hj, lifted, o, ?_⟩
  intro _
  exact initial

end Rail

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
local notation "x₀" => d.σ₀.comp d.tp.β

/-- The point of the reindexed room over the original joint ticket. -/
abbrev DisplayedHot.closedPoint (port : d.Port) : port.opened.E →+* qbar :=
  ((AtOrder.point a F levels e₀ he₀ d.ticket v₂).toRingHom.comp
    ((a.line v₂.1).seedRes (he₀ v₂.1) v₂.2)).comp port.φ.toRingHom

/-- Choose the room and the map along the rail together. -/
abbrev DisplayedHot.Rail :=
  Σ port : d.Port, port.opened.D →+* (rooted d.Fc.C d.Fc.G.cusp d.ℓ.d).A

/-- The actual arms and the two matrices for this room and rail. -/
abbrev OpeningData (u : d.Rail) :=
  RailData d.Fc d.dp (d.f.lift d.s₁) d.tp d.σ₀ u.1.opened d.Fc.G.cusp u.2

/-- Use the original projection of this ticket on the desk. -/
def OpeningData.Agrees {u : d.Rail} (v : OpeningData d u) : Prop :=
  RailData.Agrees d.Fc d.dp (d.f.lift d.s₁) d.tp d.σ₀ u.1.opened d.Fc.G.cusp
    (d.closedPoint u.1) u.1.hδ d.issued v

/-- A rail with its values and the proof that they agree on that rail. -/
structure OpeningRecord (R : Type 1) (V : R → Type) (test : ∀ r, V r → Prop) where
  rail : R
  data : V rail
  agree : test rail data

/-- The same ticket and exact frame equation on this ray. -/
abbrev HotOpening :=
  OpeningRecord d.Rail (OpeningData d) (fun _ v => OpeningData.Agrees d v)

namespace HotOpening

variable {d} (o : HotOpening d)

abbrev port := o.rail.1
abbrev j := o.rail.2
abbrev so := o.data.so
abbrev B₀ := o.data.B₀
abbrev G₀ := o.data.G₀
abbrev issued := o.agree.choose_spec.2.2.2.2.2.2.2.1
abbrev initial := @o.agree.choose_spec.2.2.2.2.2.2.2.2 o.data.conn
abbrev r := o.port.opened
abbrev φ := o.port.φ
abbrev φD := o.port.φD
abbrev δ := d.closedPoint o.port

theorem ix (_o : HotOpening d) : (F v₂.1).I = (F v₁.1).I := d.project.2

end HotOpening

section

variable {d}

/-- Matrix in the two frames of a point on this desk. -/
private def reading (o : HotOpening d)
    (x : Sol (EtalePathAction.seat ((d.σ₀.comp d.ticket).comp (W₀).κ)).rv (W₀).Alg) :
    Matrix (F v₂.1).I (F v₁.1).I (ZMod (2 ^ K')) :=
  let comps := PairComparison.ofTipCusp d.hc d.tip ((W₀).rightSheet d.ticket d.σ₀)
  (reduce d.le₂ (comps.cmp₂ x)⁻¹).val * openingMatrix o.B₀ (Equiv.cast o.ix) K' *
    (reduce d.le₁ (comps.cmp₁ x)).val

set_option maxHeartbeats 400000 in
private theorem reading_laws (o : HotOpening d) :
    (∀ (γ : EtPath (EtalePathAction.seat ((d.σ₀.comp d.ticket).comp (W₀).κ))
      (EtalePathAction.seat ((d.σ₀.comp d.ticket).comp (W₀).κ))) x, reading o (γ.trSol x) = reading o x) ∧
    ∀ (g₁ : GL (F v₁.1).I (ZMod (2 ^ levels v₁.1)))
      (g₂ : GL (F v₂.1).I (ZMod (2 ^ levels v₂.1)))
      (x : Sol (EtalePathAction.seat ((d.σ₀.comp d.ticket).comp (W₀).κ)).rv (W₀).Alg),
      reading o (x.comp ((W₀).deck g₁ g₂)) =
        frameChange d.le₁ d.le₂ g₁ g₂ (reading o x) := by
  -- Use the very same run for the initial frame and the arrow. Keeping
  -- the application inside this proof also avoids repeated expansion of
  -- the transport when elaborating the computational fields of the arrow.
  let port : d.Port := o.rail.1
  let j : port.opened.D →+* (rooted d.Fc.C d.Fc.G.cusp d.ℓ.d).A := o.rail.2
  let v : RailData d.Fc d.dp (d.f.lift d.s₁) d.tp d.σ₀ port.opened d.Fc.G.cusp j := o.data
  have ok : RailData.Agrees d.Fc d.dp (d.f.lift d.s₁) d.tp d.σ₀ port.opened d.Fc.G.cusp
      (d.closedPoint port) port.hδ d.issued v := o.agree
  have : ConnectedSpace (PrimeSpectrum port.opened.D) := v.conn
  have hv := ok.choose_spec
  let κ : (a.line v₂.1).M.D.R →+* (W₀).R₀ :=
    (algebraMap _ (a.Desk v₁ v₂)).comp (a.deskInr v₁.1 v₂.1)
  have hclosed := port.closed κ (a.desk_clear₂ v₁ v₂) d.Fc.G.cusp d.ℓ.d j hv.2.2.2.2.2.1
  let runs : (rooted d.Fc.C d.Fc.G.cusp d.ℓ.d).Runs v.ray x₀ v.uc := ok.choose
  have initial := rail_initial d.Fc d.dp (d.f.lift d.s₁) d.tp d.σ₀ port.opened d.Fc.G.cusp
    (d.closedPoint port) port.hδ d.issued v ok runs rfl
  have table : ∀ Q, HEq (d.tp.table.deck.symm Q) (port.τ Q) :=
    fun Q => (d.original.2.2.2 Q).trans (port.index Q)
  have htable := fun Q => table_deck o.ix d.level d.le₂ d.hK (port.τ Q)
    (d.tp.table.deck.symm Q) (table Q)
  let arrow := hotArrow (a := a) (F := F) (levels := levels) (e₀ := e₀) (he₀ := he₀)
    (v₁ := v₁) (v₂ := v₂) (s₁ := d.s₁) (u := (d.σ₀.comp d.ticket).comp (W₀).κ)
    (Nc := d.Nc) (bound := d.bound) (Fc := d.Fc) (ℓ := d.ℓ) (σq := d.σq) (Kr := d.Kr)
    (w := d.w) (Hl := d.Hl) (r := port.opened)
    d.hc d.tip ((W₀).rightSheet d.ticket d.σ₀) d.tp d.dp d.f port.full hv.1
    (fun i => (v.arms i).sq) hv.2.1
    (x := x₀) (uc := v.uc) (b := v.ray) runs (m := v.m) hv.2.2.1 v.so
    hv.2.2.2.1 hv.2.2.2.2.1
    j hv.2.2.2.2.2.1 v.e' v.B₀
    initial (κ.comp port.back.toRingHom) ((W₀).σ₂.comp port.φD.toRingHom)
    (d.seedPt port) (fun i => d.face port i (v.arms i) (hv.2.1 i))
    hclosed (X := d.X)
    d.valid.2.2.1 d.valid.2.2.2.1 d.valid.2.2.2.2.1 (K' := K') d.le₁ d.le₂ d.hK
    port.φ port.φD port.hφ rfl port.τ port.deck
    (hv.2.2.2.2.2.2.1.trans ((W₀).rightSheet_read d.ticket d.σ₀ port.φ)) (Equiv.cast o.ix) htable
  exact ⟨arrow.horizontal, arrow.equivariant⟩

/-- The central arrow from the hot vertex of this occurrence to its
own cusp, with the restored prefix in the original frames. -/
def HotOpening.arrow (o : HotOpening d) : a.CentralArrow F levels e₀ he₀ v₁ v₂ where
  K := K'
  le₁ := d.le₁
  le₂ := d.le₂
  base := EtalePathAction.seat ((d.σ₀.comp d.ticket).comp (W₀).κ)
  matrix := reading o
  horizontal := (reading_laws o).1
  equivariant := (reading_laws o).2

end

variable {d} in
/-- The slot used by the diagram is read from this same arrow. -/
def HotOpening.slot (o : HotOpening d) :
    {i : SpreadIncidence (AtSpread.jointSpread a F levels e₀ he₀) //
      i.Equivariant (AtSpread.decks a F levels e₀ he₀)} :=
  ⟨SpreadIncidence.ofCentralArrow a F levels e₀ he₀ o.arrow,
    SpreadIncidence.ofCentralArrow_equivariant o.arrow⟩

set_option maxHeartbeats 400000 in
/-- Assemble the zero of the displayed row at the prescribed precision,
before making any choice of a second point on the desk. -/
theorem DisplayedHot.opening : Nonempty (HotOpening d) := by
  have : IsDomain d.w.S.A := d.domain
  let port : d.Port := Classical.choice d.cuspPort
  have h := rail_values d.Fc d.dp (d.f.lift d.s₁) d.tp d.σ₀ port.opened port.full
    (d.closedPoint port) port.hδ d.issued d.valid.2.2.2.2.2.2.2.2
  obtain ⟨j, v, hv⟩ := h
  exact ⟨⟨⟨port, j⟩, v, hv⟩⟩

end SeedLines
end SectionConjecture.LogBound.TraceCharts
