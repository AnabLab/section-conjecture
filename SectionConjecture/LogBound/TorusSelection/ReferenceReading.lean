import SectionConjecture.LogBound.TorusSelection.PlanReference
import SectionConjecture.LogBound.TraceCharts.MarkedInstruction

/-!
# Reading the registered diagram on one ticket

Trmark 188–220 and 299–318. Fix the room points before choosing any
incidences. Their joint tuple is unique. Thus the three families of
`ReadsAtMark` in `planRegisteredDisplayed` can all be checked on one
ticket, even when a displayed opening uses that ticket in its definition.
The values to be checked still come from the geometry of each incidence.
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

/-- Uniqueness in `reference_tuple`. Restrict first to each sheet of the
tensor product and then from the sheet to its room. -/
theorem reference_tuple_ext {w : AtSpread.W a →+* ℂ}
    (t u : Sol w (AtSpread.T a F levels e₀ he₀))
    (h : ∀ v, t.toRingHom.comp ((spread).frame v) = u.toRingHom.comp ((spread).frame v)) :
    t = u := by
  let e := (MarkingAlgebra.solEquiv (A := AtSpread.sheet a F levels e₀ he₀) w).trans
    (Equiv.piCongrRight fun v => SheetAlgebras.solEquiv (AtOrder.room a F levels e₀ he₀ v)
      (AtSpread.clearW a v) w)
  exact e.injective (funext fun v => Sol.ext fun x => RingHom.congr_fun (h v) x)

section

variable (origin : Sol C.P.zeroPoint (C.P.Cover B.ring))
    (vertex : ∀ v, Sol ((markAtFibre a F levels origin).comp
      ((AtSpread.jointSpread a F levels e₀ he₀).centre v))
      (AtOrder.room a F levels e₀ he₀ v).E)
    (embedding : k →+* qbar) (σ₀ : qbar →+* ℂ) (hσ : σ₀.comp embedding = σ)

/-- A reading at the prescribed room points is equivalent to the ticket
equality. The reverse implication uses one étale path for the entire
incidence, including both ends when the incidence is an arrow. -/
theorem readsAtMark_iff_ticket
    (t : Sol (markAtFibre a F levels origin) (AtSpread.T a F levels e₀ he₀))
    (proj : ∀ v, t.toRingHom.comp ((spread).frame v) = (vertex v).toRingHom)
    (α : SpreadIncidence (spread)) (x : α.inc.Value) :
    ReadsAtMark a F levels e₀ he₀ origin vertex α x ↔
      α.inc.read (markedReference a F levels e₀ he₀ origin embedding σ₀ hσ t).toRingHom = x := by
  rw [markedReference_read origin embedding σ₀ hσ t α]
  constructor
  · intro read
    obtain ⟨y, ⟨g, hy⟩, hx⟩ := read t proj
    exact (RoomPoints.coordAt_path α.inc.invariant y g hy).trans hx
  · intro hx u hu
    have eq : u = t := reference_tuple_ext u t fun v => (hu v).trans (proj v).symm
    subst u
    let z := t.toRingHom.comp α.θ
    let g := Classical.choice
      (EtSite.path_nonempty α.inc.base (ofRing (z.comp (algebraMap α.inc.R₀ α.inc.P))))
    exact ⟨g.trSol.symm (RoomPoints.point (R := α.inc.R₀) z),
      ⟨g, Equiv.apply_symm_apply _ _⟩, hx⟩

/-- Choose one tuple before the diagram. Its ticket realizes the prescribed
room points and tests every incidence over this spread. -/
theorem exists_marked_readings :
    ∃ t : Sol (markAtFibre a F levels origin) (AtSpread.T a F levels e₀ he₀),
      (∀ v, t.toRingHom.comp ((spread).frame v) = (vertex v).toRingHom) ∧
      let u := markedReference a F levels e₀ he₀ origin embedding σ₀ hσ t
      (∀ v, (σ₀.comp u.toRingHom).comp (a.roomMap F levels e₀ he₀ v) =
        (vertex v).toRingHom) ∧
      ∀ (α : SpreadIncidence (spread)) (x : α.inc.Value),
        ReadsAtMark a F levels e₀ he₀ origin vertex α x ↔ α.inc.read u.toRingHom = x := by
  obtain ⟨t, ht⟩ := reference_tuple (a := a) (F := F) (levels := levels)
    (e₀ := e₀) (he₀ := he₀) (markAtFibre a F levels origin) vertex
  refine ⟨t, ht, fun v => ?_, readsAtMark_iff_ticket origin vertex embedding σ₀ hσ t ht⟩
  exact (frame_at_mark (markedReference_point origin embedding σ₀ hσ t) v).trans (ht v)

end

/-- Registration on these room points recovers the very ticket used
before the hot blocks were selected. -/
theorem RegisteredFrames.markedInstruction_ref_of_tuple
    (p : a.RegisteredFrames F levels e₀ he₀) (σ₀ : qbar →+* ℂ) (hσ : σ₀.comp p.embedding = σ)
    (t : Sol p.mark (AtSpread.T a F levels e₀ he₀))
    (proj : ∀ v, t.toRingHom.comp ((spread).frame v) = (p.vertex v).toRingHom) :
    (p.markedInstruction σ₀ hσ).ref =
      markedReference a F levels e₀ he₀ p.origin p.embedding σ₀ hσ t := by
  have eq : p.geometric = t :=
    reference_tuple_ext p.geometric t fun v => (p.frame v).trans (proj v).symm
  subst t
  exact p.markedInstruction_ref σ₀ hσ

end SeedLines
end
end SectionConjecture.LogBound.TraceCharts
