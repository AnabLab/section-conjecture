import SectionConjecture.LogBound.TraceCharts.HotOpening
import SectionConjecture.LogBound.TraceCharts.MarkArrows

/-!
# The hot block on the chosen joint tuple

Trmark 197–211 and 309–315. The reference ticket must recover the
cusp point itself. The change at the hot end still includes its dock.
Both endpoints are read along one path from the desk seat.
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

open OAI.NumberTheory.Transcendence.OverPoint
local notation "spread" => AtSpread.jointSpread a F levels e₀ he₀

variable {d}

omit [Fintype S] [∀ i, Fintype (J i)] [Nontrivial (C.P.Cover B.ring)] [Tangent.Current] in
private theorem PairDesk.cusp_at_point (W : a.PairDesk F levels e₀ he₀ v₁ v₂)
    {u : W.R₀ →+* ℂ} (e : Sol (u.comp W.σ₂) (AtOrder.room a F levels e₀ he₀ v₂).E)
    (y : Sol (EtalePathAction.seat u).rv W.Alg)
    (hy : y.toRingHom.comp W.inr₂ = e.toRingHom) :
    (W.cuspComparison₂ e).cmp y = 1 := by
  have he : W.cuspPoint₂ (EtalePathAction.read u y) = e :=
    Sol.ext fun b => RingHom.congr_fun hy b
  change cuspIndex v₂ e (W.cuspPoint₂ (EtalePathAction.read u y)) = 1
  rw [he]
  have h := cuspIndex_comp v₂ e e (cuspIndex v₂ e e)
  rw [cuspIndex_spec, mul_inv_cancel] at h
  exact h

private theorem HotOpening.matrix_at_point (o : HotOpening d)
    (y : Sol (EtalePathAction.seat ((d.σ₀.comp d.ticket).comp (W₀).κ)).rv (W₀).Alg)
    {b : GL (F v₁.1).I (ZMod (2 ^ levels v₁.1))}
    (hl : RoomFramed a F levels e₀ he₀ v₁ d.hc (y.toRingHom.comp (W₀).inl₁) d.s₁ b)
    (hr : y.toRingHom.comp (W₀).inr₂ = ((W₀).rightSheet d.ticket d.σ₀).toRingHom) :
    o.arrow.matrix y = openingMatrix o.B₀ (Equiv.cast o.ix) K' * (reduce d.le₁ b).val := by
  change (reduce d.le₂ (((W₀).cuspComparison₂ ((W₀).rightSheet d.ticket d.σ₀)).cmp y)⁻¹).val *
      openingMatrix o.B₀ (Equiv.cast o.ix) K' *
      (reduce d.le₁ (((W₀).tipComparison d.hc d.tip).cmp y)).val = _
  rw [(W₀).cusp_at_point _ y hr, (W₀).tipComparison_cmp_of_framed d.hc d.tip y hl]
  simp

set_option maxHeartbeats 400000 in
/-- At the original mark the opening has the prescribed cusp point,
and the actual comparison at its ordinary end. -/
theorem HotOpening.at_mark (o : HotOpening d) {w : AtSpread.W a →+* ℂ}
    (t : Sol w (AtSpread.T a F levels e₀ he₀))
    (hu : (d.σ₀.comp d.ticket).comp (W₀).κ = w.comp (AtSpread.deskToW a v₁ v₂))
    {b : GL (F v₁.1).I (ZMod (2 ^ levels v₁.1))}
    (hv₁ : RoomFramed a F levels e₀ he₀ v₁ d.hc
      (t.toRingHom.comp ((spread).frame v₁)) d.s₁ b)
    (hv₂ : t.toRingHom.comp ((spread).frame v₂) =
      (d.σ₀.comp d.ticket).comp (a.roomMap F levels e₀ he₀ v₂)) :
    let α := o.slot.1
    let ζ := t.toRingHom.comp α.θ
    ∃ y : Sol α.inc.base.rv α.inc.P,
      (∃ g : EtPath α.inc.base (ofRing (ζ.comp (algebraMap α.inc.R₀ α.inc.P))),
        g.trSol y = RoomPoints.point ζ) ∧
      α.inc.coord y = openingMatrix o.B₀ (Equiv.cast o.ix) K' * (reduce d.le₁ b).val := by
  intro α ζ
  let u := (d.σ₀.comp d.ticket).comp (W₀).κ
  let ζ' : (W₀).Alg →+* ℂ := ζ
  have hζ : ζ'.comp
      (algebraMap (W₀).R₀
        (W₀).Alg) = u :=
    RingHom.ext fun r => (congrArg t (α.θ_base r)).trans
      ((t.commutes _).trans (RingHom.congr_fun hu.symm r))
  obtain ⟨g, hg⟩ := RoomPoints.exists_seat_path (R := (W₀).R₀)
    (A := (W₀).Alg) ζ' hζ
  have hl : ((EtalePathAction.read u).symm ⟨ζ', fun r => RingHom.congr_fun hζ r⟩).toRingHom.comp
      (W₀).inl₁ =
      t.toRingHom.comp ((AtSpread.jointSpread a F levels e₀ he₀).frame v₁) :=
    RingHom.ext fun x => congrArg t.toRingHom (DeskPairs.pairMap_inl
      (alg₁ := (W₀).σ₁.toAlgebra)
      (alg₂ := (W₀).σ₂.toAlgebra) _ _ x)
  have hr : ((EtalePathAction.read u).symm ⟨ζ', fun r => RingHom.congr_fun hζ r⟩).toRingHom.comp
      (W₀).inr₂ =
      t.toRingHom.comp ((AtSpread.jointSpread a F levels e₀ he₀).frame v₂) :=
    RingHom.ext fun x => congrArg t.toRingHom (DeskPairs.pairMap_inr
      (alg₁ := (W₀).σ₁.toAlgebra)
      (alg₂ := (W₀).σ₂.toAlgebra) _ _ x)
  generalize (EtalePathAction.read u).symm ⟨ζ', fun r => RingHom.congr_fun hζ r⟩ = y at hg hl hr
  refine ⟨y, ⟨g, hg⟩, ?_⟩
  exact o.matrix_at_point y (hl ▸ hv₁) (hr.trans hv₂)

/-- Use the one ticket lifted from the assembled reference tuple.
Any presentation with the same room points gives the same reading. -/
theorem HotOpening.at_reference (o : HotOpening d) {w : AtSpread.W a →+* ℂ}
    (t₀ t : Sol w (AtSpread.T a F levels e₀ he₀))
    (ht : (d.σ₀.comp d.ticket).comp (spread).φ = t₀.toRingHom)
    (same : ∀ v, t.toRingHom.comp ((spread).frame v) = t₀.toRingHom.comp ((spread).frame v))
    {b : GL (F v₁.1).I (ZMod (2 ^ levels v₁.1))}
    (hv₁ : RoomFramed a F levels e₀ he₀ v₁ d.hc
      (t₀.toRingHom.comp ((spread).frame v₁)) d.s₁ b) :
    let α := o.slot.1
    let ζ := t.toRingHom.comp α.θ
    ∃ y : Sol α.inc.base.rv α.inc.P,
      (∃ g : EtPath α.inc.base (ofRing (ζ.comp (algebraMap α.inc.R₀ α.inc.P))),
        g.trSol y = RoomPoints.point ζ) ∧
      α.inc.coord y = openingMatrix o.B₀ (Equiv.cast o.ix) K' * (reduce d.le₁ b).val := by
  refine o.at_mark t ?_ (b := b) ?_ ?_
  · rw [AtSpread.actualDesk_κ]
    refine RingHom.ext fun b => ?_
    let x := AtSpread.deskToW a v₁ v₂ b
    exact (RingHom.congr_fun ht (algebraMap (AtSpread.W a) (AtSpread.T a F levels e₀ he₀) x)).trans
      (t₀.commutes x)
  · rw [same v₁]
    exact hv₁
  · rw [same v₂, ← (spread).frame_joint v₂, ← RingHom.comp_assoc, ht]
    rfl

end SeedLines
end SectionConjecture.LogBound.TraceCharts
end
