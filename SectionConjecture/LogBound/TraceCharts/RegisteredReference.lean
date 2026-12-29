import SectionConjecture.LogBound.TraceCharts.HReduction
import SectionConjecture.LogBound.TraceCharts.LiftSpread
import SectionConjecture.LogBound.TraceCharts.ReferenceTuple

/-!
# A single reference ticket for all registered readings

In trmark 189–220 the coordinates of the prepared diagram are fixed together.
A complex reference consists of frames over the connected spread. Transfer
the entire tuple to one fibre of the translated cover before normalizing.
The point used to show that the issuing algebra is nonzero plays no role.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors AlgebraicGeometry
open OAI.NumberTheory.Transcendence.OverPoint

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

namespace HDiagram

variable (Dg : a.HDiagram F levels e₀ he₀)

local notation "spread" => AtSpread.jointSpread a F levels e₀ he₀
local notation "tower" => AtOrder.joint a F levels e₀ he₀

/-- The coordinates read on one system of geometric frames, including the
hot and single-frame coordinates of the reference. -/
def geometric (t : (spread).T →+* ℂ) (α : Dg.Index) : (Dg.inc α).inc.Value :=
  RoomPoints.coordAt (Dg.inc α).inc.base (Dg.inc α).inc.coord (t.comp (Dg.inc α).θ)

/-- The reduction of the registered matrices, with the precision, source
and target of each individual arrow. -/
abbrev Matrices :=
  ∀ f, Matrix (F (Dg.tgt f).1).I (F (Dg.src f).1).I (ZMod (2 ^ (Dg.arrow f).K))

/-- The geometric frames must read all the integral arrows at once. -/
def Registered (t : (spread).T →+* ℂ) (M : Dg.Matrices) : Prop :=
  ∀ f, Dg.geometric t (.inl f) = M f

/-- Obtain one algebraic reference with all the readings of the chosen
geometric reference, at the prescribed lift.

Transport the whole point of the spread by one étale path. Lift its room
restrictions to a joint ticket by the product equivalence of the sheets.
Show that the map back to the spread is the transported point on every
factor. Use invariance of each incidence along that same path. -/
theorem reference_ticket (x : C.P.Cover B.ring →+* qbar) (t : (spread).T →+* ℂ) :
    ∃ u₀ : Sol x (tower), ∀ α, (Dg.inc α).inc.read u₀.toRingHom = Dg.geometric t α := by
  obtain ⟨u₀, h⟩ := lift_reference (a := a) (F := F) (levels := levels) (e₀ := e₀)
    (he₀ := he₀) x t
  exact ⟨u₀, fun α => h (Dg.inc α)⟩

/-- The fixed reference, chosen before any ordered positions. Keep the
actual algebraic point, the whole page and the normalization on that
point. In particular the action at the reference need not be trivial. -/
structure Instruction (x : C.P.Cover B.ring →+* qbar) (t : (spread).T →+* ℂ)
    (M : Dg.Matrices) where
  ref : Sol x (tower)
  read : ∀ α, (Dg.inc α).inc.read ref.toRingHom = Dg.geometric t α
  registered : ∀ f, (Dg.inc (.inl f)).inc.read ref.toRingHom = M f
  rule : a.TicketInstruction F levels e₀ he₀
  normalized : rule.Normalizes Dg.diagram (fun α => (Dg.inc α).inc.read ref.toRingHom)
  prepared : ∀ (u : (tower) →+* qbar) f,
    Dg.diagram.act (rule.shift.raw u) (.inl f) (Dg.diagram.coord u (.inl f)) = M f

/-- Use the same reference for both lists and for every incidence of the
prepared page. This includes the final arrow to the output. -/
theorem issue (x : C.P.Cover B.ring →+* qbar) {t : (spread).T →+* ℂ}
    {M : Dg.Matrices} (h : Dg.Registered t M) : Nonempty (Dg.Instruction x t M) := by
  obtain ⟨u₀, read⟩ := Dg.reference_ticket x t
  have reg : ∀ f, (Dg.inc (.inl f)).inc.read u₀.toRingHom = M f :=
    fun f => (read (.inl f)).trans (h f)
  obtain ⟨δ, norm, prepared⟩ := Dg.normalizes_registered u₀.toRingHom M reg
  exact ⟨⟨u₀, read, reg, δ, norm, prepared⟩⟩

/-- The nominated values on the three kinds of data. -/
def targets (M : Dg.Matrices) (hot : ∀ h, (Dg.hot h).inc.Value)
    (single : ∀ c, (Dg.single c).inc.Value) : ∀ i, (Dg.inc i).inc.Value
  | .inl f => M f
  | .inr (.inl h) => hot h
  | .inr (.inr c) => single c

end HDiagram

/-- The joint mark uses a single family of vertex frames. Its prescribed
values include the hot block with its opening and the single-frame data
of that very mark. The distinguished vertices of an arrow carry enough
precision by `CentralArrow`.

The plan producer supplies the common mark, the room frames and both
dock comparisons of each edge using `arrowOfHall_at_mark`. The opening
producer restores the hot prefix at that mark. The single-frame readings
are the auxiliary columns and roots on the same family of frames. The
term `at_mark` uses one transport of both endpoints of each incidence. -/
structure RegisteredFrames (a : SeedLines C)
    (F : ∀ t, SeedFrames (a.line t).cage.W) (levels : S → ℕ) (e₀ : ℕ+)
    (he₀ : ∀ i, Nat.card (GL (F i).I (ZMod (2 ^ levels i))) ∣ e₀.val) where
  code : a.HDiagram F levels e₀ he₀
  matrix : code.Matrices
  origin : Sol C.P.zeroPoint (C.P.Cover B.ring)
  embedding : k →+* qbar
  vertex : ∀ v, Sol ((markAtFibre a F levels origin).comp
    ((AtSpread.jointSpread a F levels e₀ he₀).centre v))
    (AtOrder.room a F levels e₀ he₀ v).E
  hot : ∀ h, (code.hot h).inc.Value
  single : ∀ c, (code.single c).inc.Value
  at_mark : ∀ t : Sol (markAtFibre a F levels origin) (AtSpread.T a F levels e₀ he₀),
    (∀ v, t.toRingHom.comp ((AtSpread.jointSpread a F levels e₀ he₀).frame v) =
      (vertex v).toRingHom) →
    ∀ i : code.Index,
      let α := code.inc i
      let z := t.toRingHom.comp α.θ
      ∃ y : Sol α.inc.base.rv α.inc.P,
        (∃ g : EtPath α.inc.base (ofRing (z.comp (algebraMap α.inc.R₀ α.inc.P))),
          g.trSol y = RoomPoints.point z) ∧
        α.inc.coord y = code.targets matrix hot single i

namespace RegisteredFrames

variable (p : a.RegisteredFrames F levels e₀ he₀)

local notation "spread" => AtSpread.jointSpread a F levels e₀ he₀

/-- The two evaluations use the same point of the original fibre. -/
def mark : AtSpread.W a →+* ℂ := markAtFibre a F levels p.origin

/-- The algebraic base of the reference ticket. -/
def fibre : C.P.Cover B.ring →+* qbar := p.embedding.comp p.origin.toRingHom

/-- The original geometric point, before passage to the prescribed fibre. -/
def geometric : Sol p.mark (AtSpread.T a F levels e₀ he₀) :=
  (reference_tuple (a := a) (F := F) (levels := levels)
    (e₀ := e₀) (he₀ := he₀) p.mark p.vertex).choose

/-- Both ends of every edge use the projection of the same point. -/
theorem frame (v : Σ t, J t) :
    p.geometric.toRingHom.comp ((spread).frame v) = (p.vertex v).toRingHom :=
  (reference_tuple (a := a) (F := F) (levels := levels)
    (e₀ := e₀) (he₀ := he₀) p.mark p.vertex).choose_spec v

/-- Identify the registered values on the common geometric tuple. -/
theorem read (i : p.code.Index) :
    p.code.geometric p.geometric.toRingHom i = p.code.targets p.matrix p.hot p.single i := by
  obtain ⟨y, ⟨g, hg⟩, hm⟩ := p.at_mark p.geometric p.frame i
  exact (RoomPoints.coordAt_path (p.code.inc i).inc.invariant y g hg).trans hm

/-- Fix one reference and instruction before forming any of the lists. -/
def instruction :
    p.code.Instruction p.fibre p.geometric.toRingHom p.matrix :=
  Classical.choice (p.code.issue p.fibre (t := p.geometric.toRingHom) (M := p.matrix)
    (fun f => p.read (.inl f)))

/-- At the nominated ticket itself the raw readings are exactly the
registered values, including the hot block and all single-frame data. -/
theorem at_reference (i : p.code.Index) :
    (p.code.inc i).inc.read p.instruction.ref.toRingHom =
      p.code.targets p.matrix p.hot p.single i :=
  (p.instruction.read i).trans (p.read i)

/-- The opening and single-frame data stay at the nominated values on the
same instruction as the registered matrices. No change is assumed to be
the identity on the reference ticket. -/
theorem normalized :
    p.instruction.rule.Normalizes p.code.diagram (p.code.targets p.matrix p.hot p.single) :=
  fun u i => (p.instruction.normalized u i).trans (p.at_reference i)

end RegisteredFrames
end SeedLines
end SectionConjecture.LogBound.TraceCharts
end
