import SectionConjecture.LogBound.TraceCharts.SeedRooms
import SectionConjecture.LogBound.TraceCharts.SeedLines

/-!
# The full marking cover of the moving seeds

Trmark 189–219. On the common sampling base, a seed keeps its own
punctured line and its own integral frames. There is one factor per
seed and named vertex. Returning to a vertex reads the same projection
of the same joint point. In `AtOrder` the order may be fixed before
the individual levels, provided it covers all their frame groups.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open TorusCharts SAV AV Vertical MarkedCharts Polynomial
open scoped TensorProduct

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} {σ : k →+* ℂ} {O : OriginChart G}
  {s : V.family.Normalized O} {ι : Type} {z : ι → O.R}

namespace SeedLines

variable {S : Type} {J I H : S → Type} {D : ∀ t, B.Paths (J t) (I t) (H t)}
  {C : (Centre.Paths.jointPaths D).OnCover s z σ} (a : SeedLines C)
  (F : ∀ t, SeedFrames (a.line t).cage.W)
  [Fintype S] (levels : S → ℕ)

/-- All occurrences refer back to the system of the chosen seed. -/
def family : a.Frames S := ⟨F, id⟩

omit [Fintype S] in
include F levels in
/-- Expose the common base explicitly for type class inference. -/
theorem clear (v : Σ t, J t) : SheetAlgebras.ClearOver (a.line v.1).M.line
    ((a.line v.1).M.centre v.2) (a.coverBase v.1) :=
  ((a.line v.1).spread ((F v.1).level (levels v.1))).clearOver _

/-- The common order chosen before the levels covers every seed at every
allowed level. This is the divisibility input to the graph and the issue. -/
theorem dvd_orderUpTo {top : ℕ} (h : ∀ i, levels i ≤ top) (i : S) :
    Nat.card (GL (F i).I (ZMod (2 ^ levels i))) ∣ ((a.family F).orderUpTo top).val :=
  (a.family F).dvd_orderUpTo i (h i)

namespace AtOrder

variable (e : ℕ+) (he : ∀ i, Nat.card (GL (F i).I (ZMod (2 ^ levels i))) ∣ e.val)

/-- The room on the seed's original line uses the joint root order. -/
abbrev room (v : Σ t, J t) :=
  (a.line v.1).seedRoom (he v.1) v.2

/-- The factor at a vertex, over the common translated cover. -/
abbrev sheet (v : Σ t, J t) :=
  SheetAlgebras.Sheet (room a F levels e he v) (a.clear F levels v)

local notation "N₁" => C.P.Cover B.ring

omit [Fintype S] in
/-- Count a full fibre at a vertex, with no choice of embedding. -/
theorem sheet_card (v : Σ t, J t) {Ω : Type} [Field Ω] [IsAlgClosed Ω] (χ : N₁ →+* Ω) :
    Nat.card (Sol χ (sheet a F levels e he v)) =
      Module.finrank (room a F levels e he v).D (room a F levels e he v).E := by
  have := (a.line v.1).M.D.isDomain
  exact SheetAlgebras.sheet_card (room a F levels e he v)
    (a.clear F levels v) χ

variable [DecidableEq S] [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]

/-- One joint marking algebra for both orders of the sampled sheets. -/
abbrev joint := ⨂[N₁] v, sheet a F levels e he v

/-- All choices of sheets over one lift occur in the joint fibre. -/
def fibre {Ω : Type} [CommRing Ω] (χ : N₁ →+* Ω) :
    Sol χ (joint a F levels e he) ≃ ∀ v, Sol χ (sheet a F levels e he v) :=
  MarkingAlgebra.solEquiv χ

variable {Ω Ω' : Type} [CommRing Ω] [CommRing Ω']

/-- Restrict the joint marking to the common translated cover. -/
abbrev base (u : joint a F levels e he →+* Ω) : N₁ →+* Ω :=
  u.comp (algebraMap N₁ (joint a F levels e he))

/-- Select a sheet by the original seed and named vertex. -/
def point (u : joint a F levels e he →+* Ω) (v : Σ t, J t) :
    Sol (base a F levels e he u) (sheet a F levels e he v) :=
  fibre a F levels e he (base a F levels e he u) ⟨u, fun _ => rfl⟩ v

theorem point_apply (u : joint a F levels e he →+* Ω) (v : Σ t, J t) (f : sheet a F levels e he v) :
    point a F levels e he u v f =
      u (PiTensorProduct.singleAlgHom (R := N₁) (A := sheet a F levels e he) v f) := rfl

theorem point_map (u : joint a F levels e he →+* Ω) (τ : Ω →+* Ω') (v : Σ t, J t) :
    point a F levels e he (τ.comp u) v = (point a F levels e he u v).map τ := rfl

open Trace TraceRows

variable [FiniteDimensional K L] {g : ℕ} {Λ : Trace.Basis g} {Z : Set (Space g)}
  (ev : Evaluation C Λ Z) {x₀ : Space g} (hx : x₀ ∈ Z) (windows : ℕ)

/-- The physical row count retains all sheets, including unused factors. -/
abbrev sheetCount (windows : ℕ) :=
  Module.finrank K L *
    (∏ v, Module.finrank (room a F levels e he v).D (room a F levels e he v).E) * windows

/-- The joint trace graph with precisely the given number of windows per marking. -/
def graph : GraphData g Λ Z (sheetCount a F levels e he windows) :=
  graphData (sheet a F levels e he) ev hx _ (fun v => sheet_card a F levels e he v) windows

theorem graph_joint : (graph a F levels e he ev hx windows).D = joint a F levels e he := rfl

theorem graph_adjoin :
    Algebra.adjoin (graph a F levels e he ev hx windows).R
      (Set.range (graph a F levels e he ev hx windows).coord) = ⊤ :=
  graphData_adjoin _ _ _ ev hx windows

/-- The graph counts every lift and every joint marking before the windows
are repeated. This also applies if a seed has no named vertices. -/
theorem sheetCount_eq (χ : Localization.Away C.P.d →+* ℂ) :
    Nat.card (Sol χ (joint a F levels e he)) * windows = sheetCount a F levels e he windows :=
  congrArg (· * windows) (card_joint C (sheet a F levels e he)
    (fun v => Module.finrank (room a F levels e he v).D (room a F levels e he v).E)
    (fun v => sheet_card a F levels e he v) χ)

end AtOrder

/-! The order computed from the selected levels is the original special case. -/

local notation "ord" => SeedFamily.order (a.family F) levels
local notation "dvdAt" => SeedFamily.dvd_order (a.family F) levels

/-- The room on the original line at the order of the selected levels. -/
abbrev room (v : Σ t, J t) := AtOrder.room a F levels ord dvdAt v

/-- The central sheet of a named vertex over the common translated cover. -/
abbrev sheet (v : Σ t, J t) := AtOrder.sheet a F levels ord dvdAt v

local notation "N₁" => C.P.Cover B.ring

/-- The full fibre has cardinality equal to the degree of its room. -/
theorem sheet_card (v : Σ t, J t) {Ω : Type} [Field Ω] [IsAlgClosed Ω] (χ : N₁ →+* Ω) :
    Nat.card (Sol χ (sheet a F levels v)) =
      Module.finrank (room a F levels v).D (room a F levels v).E :=
  AtOrder.sheet_card a F levels ord dvdAt v χ

variable [DecidableEq S] [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]

/-- Tensor all vertex sheets over the translated cover. -/
abbrev joint := AtOrder.joint a F levels ord dvdAt

/-- A joint marking amounts to one sheet per vertex over a common lift. -/
def fibre {Ω : Type} [CommRing Ω] (χ : N₁ →+* Ω) :
    Sol χ (joint a F levels) ≃ ∀ v, Sol χ (sheet a F levels v) :=
  AtOrder.fibre a F levels ord dvdAt χ

variable {Ω Ω' : Type} [CommRing Ω] [CommRing Ω']

/-- The underlying lift of a joint marking. -/
abbrev base (u : joint a F levels →+* Ω) : N₁ →+* Ω :=
  AtOrder.base a F levels ord dvdAt u

/-- Read the sheet at one named vertex of the joint marking. -/
def point (u : joint a F levels →+* Ω) (v : Σ t, J t) :
    Sol (base a F levels u) (sheet a F levels v) :=
  AtOrder.point a F levels ord dvdAt u v

theorem point_apply (u : joint a F levels →+* Ω) (v : Σ t, J t) (f : sheet a F levels v) :
    point a F levels u v f =
      u (PiTensorProduct.singleAlgHom (R := N₁) (A := sheet a F levels) v f) := rfl

theorem point_map (u : joint a F levels →+* Ω) (τ : Ω →+* Ω') (v : Σ t, J t) :
    point a F levels (τ.comp u) v = (point a F levels u v).map τ := rfl

open Trace TraceRows

variable [FiniteDimensional K L] {g : ℕ} {Λ : Trace.Basis g} {Z : Set (Space g)}
  (ev : Evaluation C Λ Z) {x₀ : Space g} (hx : x₀ ∈ Z) (windows : ℕ)

/-- Count every lift, every marked sheet and every window. -/
abbrev sheetCount (windows : ℕ) := AtOrder.sheetCount a F levels ord dvdAt windows

/-- The trace graph at the order of the selected levels. -/
def graph : GraphData g Λ Z (sheetCount a F levels windows) :=
  AtOrder.graph a F levels ord dvdAt ev hx windows

theorem graph_joint : (graph a F levels ev hx windows).D = joint a F levels := rfl

theorem graph_adjoin :
    Algebra.adjoin (graph a F levels ev hx windows).R
      (Set.range (graph a F levels ev hx windows).coord) = ⊤ :=
  AtOrder.graph_adjoin a F levels ord dvdAt ev hx windows

/-- The joint fibre gives the same row count, also for an empty family. -/
theorem sheetCount_eq (χ : Localization.Away C.P.d →+* ℂ) :
    Nat.card (Sol χ (joint a F levels)) * windows = sheetCount a F levels windows :=
  AtOrder.sheetCount_eq a F levels ord dvdAt windows χ

end SeedLines
end SectionConjecture.LogBound.TraceCharts
