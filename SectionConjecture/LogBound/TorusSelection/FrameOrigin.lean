import SectionConjecture.LogBound.TorusSelection.ReferenceSeats

/-!
# Registration after choosing the ticket of the original fibre

Trmark 188–220 and 299–318. The integral comparisons are fixed before
choosing the tuple. The ticket of this tuple may enter the definition
of the hot blocks. Their values retain the comparison on the plan end.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors AlgebraicGeometry
open OAI.NumberTheory.Transcendence.OverPoint EtalePathAction

noncomputable section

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

local notation "spread" => AtSpread.jointSpread a F levels e₀ he₀

open OAI.AlgebraicGeometry.ZilberPink Transport

/-- The point and the comparisons before specifying any incidence.
The embedding of the algebraic closure extends the given embedding. -/
structure FrameOrigin (a : SeedLines C) (F : ∀ t, SeedFrames (a.line t).cage.W)
    (levels : S → ℕ) (e₀ : ℕ+)
    (he₀ : ∀ i, Nat.card (GL (F i).I (ZMod (2 ^ levels i))) ∣ e₀.val) where
  origin : Sol C.P.zeroPoint (C.P.Cover B.ring)
  embedding : k →+* qbar
  σ₀ : qbar →+* ℂ
  hσ : σ₀.comp embedding = σ
  dock : ∀ v : Σ t, J t, GL (F v.1).I ℤ_[2]

namespace FrameOrigin

variable (p : a.FrameOrigin F levels e₀ he₀)

local notation "atF" => markAtFibre a F levels p.origin

/-- Reduce only at the actual level of the vertex. -/
def change (v : Σ t, J t) : GL (F v.1).I (ZMod (2 ^ levels v.1)) :=
  Matrix.GeneralLinearGroup.map (PadicInt.toZModPow _) (p.dock v)

/-- One point per room, used at every incident edge. -/
def vertex (v : Σ t, J t) : Sol ((atF).comp ((spread).centre v))
    (AtOrder.room a F levels e₀ he₀ v).E :=
  (a.reference_points F levels e₀ he₀ p.origin p.change).choose v

/-- The point of an ordinary room has the prescribed comparison. -/
theorem framed (v : Σ t, J t)
    (hc : (a.line v.1).M.centre v.2 ∉ (a.line v.1).M.line.holes) :
    RoomFramed a F levels e₀ he₀ v hc (p.vertex v).toRingHom
      (a.referenceMark F levels e₀ he₀ p.origin v hc) (p.change v) :=
  (a.reference_points F levels e₀ he₀ p.origin p.change).choose_spec v hc

/-- Assemble the tuple before forming its hot columns. -/
def tuple : Sol (atF) (AtSpread.T a F levels e₀ he₀) :=
  (reference_tuple (a := a) (F := F) (levels := levels) (e₀ := e₀)
    (he₀ := he₀) (atF) p.vertex).choose

/-- Restriction to a room recovers the point used to choose the tuple. -/
theorem frame (v : Σ t, J t) :
    p.tuple.toRingHom.comp ((spread).frame v) = (p.vertex v).toRingHom :=
  (reference_tuple (a := a) (F := F) (levels := levels) (e₀ := e₀)
    (he₀ := he₀) (atF) p.vertex).choose_spec v

/-- The common ticket, independent of the diagram. -/
def ticket : AtOrder.joint a F levels e₀ he₀ →+* qbar :=
  (markedReference a F levels e₀ he₀ p.origin p.embedding p.σ₀ p.hσ p.tuple).toRingHom

/-- An incidence on this point takes its actual ticket value. -/
theorem reads (α : SpreadIncidence (spread)) :
    ReadsAtMark a F levels e₀ he₀ p.origin p.vertex α (α.inc.read p.ticket) :=
  (readsAtMark_iff_ticket p.origin p.vertex p.embedding p.σ₀ p.hσ
    p.tuple p.frame α _).mpr rfl

/-- A displayed hot opening on this ticket reads its restored matrix
times the full comparison reduced to the precision of the opening. -/
theorem hot [Tangent.Current] {v₁ v₂ : Σ t, J t} {K' : ℕ}
    {d : a.DisplayedHot F levels e₀ he₀ v₁ v₂ K'} (o : HotOpening d)
    (ht : d.ticket = p.ticket) (hσ : d.σ₀ = p.σ₀)
    (hs : d.s₁ = a.referenceMark F levels e₀ he₀ p.origin v₁ d.hc) :
    ReadsAtMark a F levels e₀ he₀ p.origin p.vertex o.slot.1
      (openingMatrix o.B₀ (Equiv.cast o.ix) K' * (reduce d.le₁ (p.change v₁)).val) := by
  intro t h
  refine o.at_reference p.tuple t ?_ (fun v => (h v).trans (p.frame v).symm) ?_
  · rw [ht, hσ]
    exact markedReference_point p.origin p.embedding p.σ₀ p.hσ p.tuple
  · rw [p.frame, hs]
    exact p.framed v₁ d.hc

variable (G₀ : a.HDiagram F levels e₀ he₀) (M : G₀.Matrices)
  (arrows : ∀ f, ReadsAtMark a F levels e₀ he₀ p.origin p.vertex
    (SpreadIncidence.ofCentralArrow a F levels e₀ he₀ (G₀.arrow f)) (M f))

/-- Register the prescribed matrices and evaluate the hot blocks,
auxiliary columns and roots on the common ticket. -/
def register : a.RegisteredFrames F levels e₀ he₀ :=
  RegisteredFrames.ofKinds G₀ M p.origin p.embedding p.vertex
    (fun h => (G₀.hot h).inc.read p.ticket) (fun c => (G₀.single c).inc.read p.ticket)
    arrows (fun h => p.reads (G₀.hot h)) (fun c => p.reads (G₀.single c))

/-- The issued reference retains the ticket that entered the openings. -/
theorem register_ticket :
    ((p.register G₀ M arrows).markedInstruction p.σ₀ p.hσ).ref.toRingHom = p.ticket :=
  congrArg Sol.toRingHom ((p.register G₀ M arrows).markedInstruction_ref_of_tuple
    p.σ₀ p.hσ p.tuple p.frame)

/-- Recover the exact target at any index, including repeated occurrences. -/
theorem register_reading (i : G₀.Index) :
    (p.register G₀ M arrows).HasReading (G₀.inc i).inc ((G₀.inc i).inc.read p.ticket) := by
  let q := p.register G₀ M arrows
  refine ⟨i, rfl, heq_of_eq ?_⟩
  rw [← p.register_ticket G₀ M arrows]
  exact (q.read_marked p.σ₀ p.hσ i).symm

/-- Any listed opening installed on this ticket has the restored reading.
In particular the change at the source is retained on the right. -/
theorem registered_hot [Tangent.Current] {v₁ v₂ : Σ t, J t} {K' : ℕ}
    {d : a.DisplayedHot F levels e₀ he₀ v₁ v₂ K'} (o : HotOpening d)
    (i : G₀.Index) (hi : (G₀.inc i).inc = o.slot.1.inc)
    (ht : d.ticket = p.ticket) (hσ : d.σ₀ = p.σ₀)
    (hs : d.s₁ = a.referenceMark F levels e₀ he₀ p.origin v₁ d.hc) :
    (p.register G₀ M arrows).HasReading o.slot.1.inc
      (openingMatrix o.B₀ (Equiv.cast o.ix) K' * (reduce d.le₁ (p.change v₁)).val) := by
  have val := (readsAtMark_iff_ticket p.origin p.vertex p.embedding p.σ₀ p.hσ
    p.tuple p.frame o.slot.1 _).mp (p.hot o ht hσ hs)
  have h := p.register_reading G₀ M arrows i
  rw [hi, ticket, val] at h
  exact h

end FrameOrigin
end SeedLines
end
end SectionConjecture.LogBound.TraceCharts
