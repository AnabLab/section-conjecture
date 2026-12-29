import SectionConjecture.LogBound.TraceCharts.DisplayedHot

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
local notation "R₀" => AtOrder.room a F levels e₀ he₀ v₂

set_option genInjectivity false in
set_option genSizeOf false in
set_option maxHeartbeats 400000 in
/-- The open and closed readings of the same ticket. In particular,
the crossing gets the very matrices used to build the incidence. -/
structure HotOpening where
  r : HodgeBounds.PuiseuxBounds.Room d.w.S.c d.w.M.F d.w.M.e
  [conn : ConnectedSpace (PrimeSpectrum r.D)]
  full : FullRoom r
  hr : RoomCap.Reads r
  arms : ∀ i, Arm E₀ (d.Fc.O.B i) d.ℓ.d
  maps : ∀ i, (π₀).comp (d.Fc.f i).ψ = (arms i).sq.openMap
  uc : (edge d.Fc.C d.Fc.G.cusp).Deck d.ℓ.d →+* ℂ
  ray : Ray (E₀).A
  runs : (E₀).Runs ray x₀ uc
  m : d.Fc.C.W.Mark
  uc_mark : uc.comp (π₀) = (d.Fc.C.W.loc m).toRingHom
  so : Origin (withArcs d.Fc.O (d.dp.arcs (d.f.lift d.s₁)))
  hso : AtOrigin (O := d.Fc.O) (fun k => (arms k).sq) x₀ ray
    (α := d.dp.arcs (d.f.lift d.s₁)) so
  sx : so.mark = projected d.Fc.O d.Fc.f m
  j : r.D →+* (E₀).A
  hj : j.comp (algebraMap (Polynomial d.w.S.A) r.D) =
    rail d.Fc.C d.Fc.G.cusp d.ℓ.d d.tp.table.base.toRingHom
  φ : r.E ≃+* (R₀).E
  φD : r.D ≃+* (R₀).D
  hφ : φ.toRingHom.comp (algebraMap r.D r.E) =
    (algebraMap (R₀).D (R₀).E).comp φD.toRingHom
  δ : r.E →+* qbar
  sheet : δ = ((AtOrder.point a F levels e₀ he₀ d.ticket v₂).toRingHom.comp
    ((a.line v₂.1).seedRes (he₀ v₂.1) v₂.2)).comp φ.toRingHom
  hδ : r.Over d.w.M.q δ
  e' : Sol (((x₀).comp (E₀).base).comp j) r.E
  lifted : e'.toRingHom = d.σ₀.comp δ
  B₀ : GL (F v₁.1).I ℤ_[2]
  G₀ : GL (F v₁.1).I ℤ_[2]
  issued : d.dp.OpeningOn (F := d.Fc) d.tp (d.f.lift d.s₁) d.σ₀ r δ hδ
    (SectionPorts.originalTicket (F := d.Fc) d.tp r δ hδ) d.issued B₀ G₀
  initial : let z := sol (sail (runs.path.map (compC j).continuous)) e'
    let v := (chosen d.Fc.G.full).frame d.tp.n m
    ∃ hz, ((d.Fc.G.levels d.tp.n).push (ArithmeticSystem.toDigitRing d.tp.n
      (B₀ * (d.Fc.A.tr so.prefix)⁻¹)) v.toRingHom).comp d.tp.table.read.toRingHom =
        RoomMarks.mark r z.toRingHom hz
  /-- The displayed line enters the right factor through the table. -/
  back : d.Fc.J.A ≃+* (a.line v₂.1).M.D.R
  back_eq : ∀ y, HEq (back y) (d.tp.table.base.symm y)
  seed : d.Fc.J.A →+* (W₀).R₀
  from_right : seed =
    ((algebraMap _ (a.Desk v₁ v₂)).comp (a.deskInr v₁.1 v₂.1)).comp back.toRingHom
  seedPt : ((d.σ₀.comp d.ticket).comp (W₀).κ).comp seed = x₀
  face : ∀ k, seed.comp (arms k).sq.face =
    (((W₀).tipBase d.hc).comp d.f.ψ).comp (d.dp.face k).ψ
  closed : seed.comp ((E₀).base.comp j) = (W₀).σ₂.comp φD.toRingHom
  τ : d.w.M.G → GL (F v₂.1).I (ZMod (2 ^ levels v₂.1))
  hτ : ∀ Q, φ.toRingHom.comp ((full.deck Q).choose : r.E →ₐ[r.D] r.E).toRingHom =
    (a.roomDeck F levels e₀ he₀ v₂ (τ Q)).toRingHom.comp φ.toRingHom
  ix : (F v₂.1).I = (F v₁.1).I
  htable : ∀ Q, ((reduce d.hK (d.tp.table.deck.symm Q)).val).submatrix
      (Equiv.cast ix) (Equiv.cast ix) = (reduce d.le₂ (τ Q)).val

/-- Assemble the zero of the displayed row at the prescribed precision,
before making any choice of a second point on the desk. -/
theorem DisplayedHot.opening : Nonempty (HotOpening d) := by
  sorry

variable {d} in
set_option maxHeartbeats 400000 in
/-- The incidence and its equivariance for the hot field of the H diagram.
Both use the same opening as the crossing. -/
def HotOpening.slot (o : HotOpening d) :
    {i : SpreadIncidence (AtSpread.jointSpread a F levels e₀ he₀) //
      i.Equivariant (AtSpread.decks a F levels e₀ he₀)} := by
  letI := o.conn
  exact hotSlot a F levels e₀ he₀ (v₁ := v₁) (v₂ := v₂) (Fc := d.Fc) (w := d.w)
    d.hc d.tip ((W₀).rightSheet d.ticket d.σ₀) d.tp d.dp d.f o.full o.hr
    (fun i => (o.arms i).sq) o.maps o.runs o.uc_mark o.so o.hso o.sx o.j o.hj o.e' o.B₀
    o.initial o.seed ((W₀).σ₂.comp o.φD.toRingHom) o.seedPt o.face o.closed d.hX d.hX₁
    d.reads d.le₁ d.le₂ d.hK o.φ o.φD o.hφ rfl o.τ o.hτ
    (o.lifted.trans ((congrArg d.σ₀.comp o.sheet).trans
      ((W₀).rightSheet_read d.ticket d.σ₀ o.φ))) (Equiv.cast o.ix) o.htable

end SeedLines
end SectionConjecture.LogBound.TraceCharts
