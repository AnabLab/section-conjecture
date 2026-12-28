import SectionConjecture.LogBound.TraceCharts.SeedIssue
import SectionConjecture.LogBound.TraceCharts.SeedPositions
import SectionConjecture.LogBound.TraceCharts.OrderedSheets
import SectionConjecture.LogBound.TraceCharts.SeedVertices

/-!
# The raw H positions in the per-seed trace graph

Trmark 189–219 and trmean 217–250. Each seed retains its own rooms.
The trace samples a joint point and the receiver samples its projections,
using the same marking and the same final window. The root order for each
request and alternative is specified before the assignment to lifts. It
can cover a whole range of levels.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts.SpreadSheets

open OAI.NumberTheory.Transcendence PeriodBounds
open TorusCharts JointPlan.Centres OperandLetters

variable {B E S K : Type} [CommRing B] [CommRing E] {φ : B →+* E} {h d : ℕ}
  {A T : Type} {J : T → Type} [Fintype T] [∀ t, Fintype (J t)]

namespace SeedFactors

variable (b : SeedFactors φ h d A J) (ξ : E →+* ℂ)
variable [Field K] (ν : Request h d) (y : A)
variable (exts : ∀ v, (b.sheet ν y v).Extends K)
  [IsDomain B] [Nontrivial E] [CommRing S] [Algebra S E]
  [Module.Free S E] [Module.Finite S E] [Algebra.Etale S E] [Fintype A] [IsAlgClosed K]
  {k : ℝ} (P : LiftPairing (S := S) E K) (delay : ℕ → ℕ) (hk : 1 < k) (i : ℕ)
  {p : S →+* K} (base : P.Γ i ≃ Sol p E)
  {M : (E →+* K) → Type} (split : ∀ x, M x ≃ b.Sheets ν y x)

attribute [local instance] Family.baseAlgebra domain fibreFintype LiftPairing.fibreNonempty

local notation "r" => b.graphOrder ξ ν y exts P delay hk i base split

open SheetAlgebras TorusCharts.LevelMarkings
attribute [local instance] SpreadSheets.Family.baseAlgebra
  SpreadFrames.ring SpreadFrames.algebra

set_option maxHeartbeats 400000 in
private theorem graph_entry {L : Type} [Field L] (v : K →+* L)
    (ix : Fin (r).marks) (x : P.Γ i)
    (copy : Fin ((b.family.spread ξ).count P delay hk i ν y))
    (hix : (r).index ix = (x, copy)) (t : T) (j : J t)
    (g : (b.sheet ν y ⟨t, j⟩).room.E) :
    let s₀ := b.sheet ν y ⟨t, j⟩
    v ((split _ (((r).marked ix).2) ⟨t, j⟩) (res s₀.room s₀.sep g)) =
      pullback ((b.family.spread ξ).F ν y) (v.comp (base x).toRingHom)
        ((b.family.spread ξ).send P delay hk i ν y (base x).toRingHom v copy) ((), ⟨t, j⟩)
        (res s₀.room (SpreadSheets.clear s₀.sep) g) := by
  intro s₀
  have e := b.graph_read ξ ν y exts P delay hk i base split ix t j
  refine (congrArg (fun f : Sol _ s₀.actual => v (f (res s₀.room s₀.sep g))) e).trans ?_
  have eq := b.family.frame_at ξ ν y (fun _ => exts) P delay hk i
    (fun y => (base y).toRingHom) v ((r).index ix).1 ((r).index ix).2 () ⟨t, j⟩ g
  refine eq.trans ?_
  rw [hix]
  rfl

end SeedFactors
end SectionConjecture.LogBound.TraceCharts.SpreadSheets

namespace SectionConjecture.LogBound.TraceCharts.SeedLines.AtOrder

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open TorusCharts SAV AV Vertical MarkedCharts Polynomial
open JointPlan.Centres OperandLetters SpreadSheets

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} {σ : k →+* ℂ} {O : OriginChart G}
  {s : V.family.Normalized O} {ι : Type} {z : ι → O.R}

variable {S : Type} {J I H : S → Type} {D : ∀ t, B.Paths (J t) (I t) (H t)}
  {C : (Centre.Paths.jointPaths D).OnCover s z σ} (a : SeedLines C)

local notation "N₁" => C.P.Cover B.ring
local notation "φ" => C.P.fromSpread B.ring

variable {h d : ℕ} {Alt : Type} [Fintype S] [∀ t, Fintype (J t)]
  (F : ∀ (_ : Request h d) (_ : Alt) t, SeedFrames (a.line t).cage.W)
  (levels : Request h d → Alt → S → ℕ)
  (e : Request h d → Alt → ℕ+)
  (he : ∀ ν y t, Nat.card (GL (F ν y t).I (ZMod (2 ^ levels ν y t))) ∣ (e ν y).val)
  (five : Request h d → Alt → Five)

/-- The family sees the actual rooms on the translated spread. -/
def issueFactors : SeedFactors φ h d Alt J where
  sheet ν y := spreadSheet a (F ν y) (levels ν y) (e ν y) (he ν y)
  five := five

variable (ξ : C.P.Cover B.ring →+* ℂ) [Fintype Alt] (ν : Request h d) (y : Alt)
  [IsDomain B.ring] [Nontrivial (C.P.Cover B.ring)]
  [Module.Free (Localization.Away C.P.d) (C.P.Cover B.ring)]
  [Module.Finite (Localization.Away C.P.d) (C.P.Cover B.ring)]
  [Algebra.Etale (Localization.Away C.P.d) (C.P.Cover B.ring)]
  (Z : LiftPairing (S := Localization.Away C.P.d) (C.P.Cover B.ring) k)
  (delay : ℕ → ℕ) {κ : ℝ} (hk : 1 < κ) (i w : ℕ)

attribute [local instance] fibreFintype LiftPairing.fibreNonempty SpreadSheets.domain

local notation "tbl" => issueFactors a F levels e he five
local notation "exts" => (fun v => SpreadSheet.extends_field (SeedFactors.sheet tbl ν y v) k)
local notation "cnt" => sheetCount a (F ν y) (levels ν y) (e ν y) (he ν y) w

variable (lifts : ℕ+) (hlifts : (lifts : ℕ) = Module.finrank (Localization.Away C.P.d)
  (C.P.Cover B.ring)) (m : ℕ)

local notation "issued" => TorusLevels.PreparedPlan.FramesAt.table
  (SpreadFrames.generic (SpreadSheets.Family.spread (SeedFactors.family tbl) ξ)) lifts

/-- Agreement of the two row counts, including the last window. -/
def IssuedSize : Prop := (((issued).terms delay hk).marks m ν y : ℕ) * w = cnt

include Z i hlifts in
/-- The issued count is exactly the number of rows of the trace graph. -/
theorem issueSize : IssuedSize a F levels e he five ξ ν y delay hk w lifts m := by
  have hsize := (tbl).issued_length ξ ν y exts Z delay hk i lifts hlifts m w
    (fun v => Module.finrank (room a (F ν y) (levels ν y) (e ν y) (he ν y) v).D
      (room a (F ν y) (levels ν y) (e ν y) (he ν y) v).E)
    (fun v x => sheet_card a (F ν y) (levels ν y) (e ν y) (he ν y) v x)
  rw [finrank_cover C (ξ.comp (algebraMap (Localization.Away C.P.d) N₁))] at hsize
  exact hsize

variable [DecidableEq S] [∀ t, DecidableEq (J t)] {z' : Localization.Away C.P.d →+* k}
  (base : Z.Γ i ≃ Sol z' (C.P.Cover B.ring))
local notation "towers" => joint a (F ν y) (levels ν y) (e ν y) (he ν y)
local notation "split" => fibre a (F ν y) (levels ν y) (e ν y) (he ν y)

/-- One lift and one full set of vertex sheets per joint marking. -/
def issueOrder : MarkingOrder (Z.Γ i) (fun x : Sol z' N₁ => Sol x.toRingHom towers) :=
  (tbl).graphOrder ξ ν y exts Z delay hk i base split

local notation "ord" => issueOrder a F levels e he five ξ ν y Z delay hk i base

/-- Number the joint points before the eventual choice of a lift pairing
by the receiver. This does not depend on the replica. -/
def issueWindows : Fin cnt ≃ Fin (ord).marks × Fin w :=
  let l : ℕ+ := ⟨Module.finrank (Localization.Away C.P.d) N₁,
    LiftPairing.degree_pos (E := N₁) (Z.common i)⟩
  (finCongr (Eq.symm (issueSize a F levels e he five ξ ν y Z delay hk i w l rfl 0))).trans
    ((tbl).graphWindows ξ ν y exts Z delay hk i base split l rfl 0 w)

/-- The last coordinate is the same on the two sides of the program. -/
def WindowResidues : Prop :=
  ∀ j : Fin cnt, (issueWindows a F levels e he five ξ ν y Z delay hk i w base j).2.val = j.val % w

/-- Read the window from the original ordinal. -/
theorem issueWindows_mod : WindowResidues a F levels e he five ξ ν y Z delay hk i w base :=
  fun _ => rfl

local notation "pos" => SeedFactors.positions tbl ξ ν y exts Z delay hk i base lifts hlifts m w

/-- The original position recovers the lift, window and all sheets on the actual
joint marking, including after scalar extension to the arithmetic sample. -/
def IssuedSheets : Prop :=
  ∀ (hs : (((issued).terms delay hk).marks m ν y : ℕ) * w = cnt)
    (a₀ : Fin ((((issued).terms delay hk).marks m ν y : ℕ) * w)) (χ : k →+* qbar),
    let z₀ := issueWindows a F levels e he five ξ ν y Z delay hk i w base (finCongr hs a₀)
    let f := (pos) a₀
    f.1.1 = (ord).lift z₀.1 ∧ f.2 = z₀.2 ∧ ∀ t j,
      (point a (F ν y) (levels ν y) (e ν y) (he ν y) (orderedSheet z' χ ord z₀.1) ⟨t, j⟩).toRingHom =
        χ.comp (f.1.2 t j).toRingHom

/-- Identify all sheets of each issued position on the joint graph. -/
theorem issueSheet : IssuedSheets a F levels e he five ξ ν y Z delay hk i w lifts hlifts m base := by
  intro hs a₀ χ
  have h := (tbl).physical ξ ν y exts Z delay hk i base split lifts hlifts m w a₀
  exact ⟨h.1, h.2.1, fun t j => congrArg χ.comp (h.2.2 t j)⟩

open SheetAlgebras TorusCharts.LevelMarkings
attribute [local instance] SpreadSheets.Family.baseAlgebra
  SpreadFrames.ring SpreadFrames.algebra

local notation "frm" => SpreadSheets.Family.spread (SeedFactors.family tbl) ξ

/-- The room functions used by an ordered ticket are exactly the issued
ones after both changes of scalars. The premise on the index is the
conclusion of `TraceCharts.mark_entry` on the planted list. -/
def IssuedEntries : Prop :=
  ∀ (ix : Fin (ord).marks) (x : Z.Γ i)
    (copy : Fin ((frm).count Z delay hk i ν y))
    (_hix : (ord).index ix = (x, copy)) (χ : k →+* qbar) (arch : qbar →+* ℂ)
    (t : S) (j : J t) (g : (room a (F ν y) (levels ν y) (e ν y) (he ν y) ⟨t, j⟩).E),
    let u := (base x).toRingHom
    let v := arch.comp χ
    let ticket := orderedSheet (D := towers) (N := N₁) z' χ ord ix
    let s₀ := (tbl).sheet ν y ⟨t, j⟩
    arch ((point a (F ν y) (levels ν y) (e ν y) (he ν y) ticket ⟨t, j⟩) (res s₀.room s₀.sep g)) =
      pullback ((frm).F ν y) (v.comp u)
        ((frm).send Z delay hk i ν y u v copy) ((), ⟨t, j⟩)
        (res s₀.room (SpreadSheets.clear s₀.sep) g)

set_option maxHeartbeats 400000 in
/-- Identify the actual room entry after both extensions of scalars. -/
theorem issue_at_entry : IssuedEntries a F levels e he five ξ ν y Z delay hk i base := by
  intro ix x copy hix χ arch t j g
  exact (tbl).graph_entry ξ ν y exts Z delay hk i base (M := fun x => Sol x towers)
    split (arch.comp χ) ix x copy hix t j g


private theorem read_of_sheet {A₀ E₀ V₀ : Type} [CommRing E₀] [CommRing A₀]
    [Algebra A₀ E₀]
    {x x' : A₀ →+* qbar} (s : Sol x E₀) (s' : Sol x' E₀)
    (read : ∀ x : A₀ →+* qbar, Sol x E₀ → V₀)
    (e : s.toRingHom = s'.toRingHom) : read x s = read x' s' := by
  have h : x = x' := RingHom.ext fun a => (s.commutes a).symm.trans <|
    (RingHom.congr_fun e (algebraMap A₀ E₀ a)).trans (s'.commutes a)
  subst x'
  exact congrArg (read x) (Sol.ext (RingHom.congr_fun e))

/-- At a ticket selected by the graph, recover the formal vertex marking
on the receiver sheet. Its base may include a round trip through the
event pairing. The hypothesis on δ is exactly `reindexSeeds_read`.
The right side is the zeroth reading of `SeedLine.seedIssuedList`. -/
def IssuedVertices : Prop :=
  ∀ (hs : (((issued).terms delay hk).marks m ν y : ℕ) * w = cnt)
    (a₀ : Fin ((((issued).terms delay hk).marks m ν y : ℕ) * w)) (χ : k →+* qbar)
    (t : S) (j : J t) {b₀ : ℕ} (h₀ : 1 ≤ b₀) (hb : b₀ ≤ levels ν y t)
    {β : N₁ →+* k}
    (δ : Sol β (sheet a (F ν y) (levels ν y) (e ν y) (he ν y) ⟨t, j⟩))
    (_hδ : δ.toRingHom = (((pos) a₀).1.2 t j).toRingHom),
    let z₀ := issueWindows a F levels e he five ξ ν y Z delay hk i w base (finCongr hs a₀)
    let ticket := orderedSheet z' χ ord z₀.1
    ((a.line t).seedSampledVertex (he ν y t) j h₀ hb
      (AtOrder.base a (F ν y) (levels ν y) (e ν y) (he ν y) ticket)
      (point a (F ν y) (levels ν y) (e ν y) (he ν y) ticket ⟨t, j⟩)).1 =
    ((a.line t).seedSampledVertex (he ν y t) j h₀ hb (χ.comp β) (δ.map χ)).1

/-- Recover the formal marking at every receiver vertex. -/
theorem issueVertex : IssuedVertices a F levels e he five ξ ν y Z delay hk i w lifts hlifts m base := by
  intro hs a₀ χ t j b₀ h₀ hb β δ hδ z₀ ticket
  have hp := (issueSheet a F levels e he five ξ ν y Z delay hk i w lifts hlifts m base
    hs a₀ χ).2.2 t j
  let V₀ := ((F ν y t).level (levels ν y t)).A →+*
    VolumeComparison.Puiseux ((a.line t).M.D.coords (a.line t).M.line (a.line t).M.cusp
      ((F ν y t).level b₀)).Var qbar
  exact @read_of_sheet N₁ _ V₀ _ _ _ _ _
    (point a (F ν y) (levels ν y) (e ν y) (he ν y) ticket ⟨t, j⟩) (δ.map χ)
    (fun b s => ((a.line t).seedSampledVertex (he ν y t) j h₀ hb b s).1)
    (hp.trans (congrArg χ.comp hδ.symm))

end SectionConjecture.LogBound.TraceCharts.SeedLines.AtOrder
