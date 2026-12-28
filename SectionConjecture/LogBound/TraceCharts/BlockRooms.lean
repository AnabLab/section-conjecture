import SectionConjecture.Ported.OAI.FullRoom
import SectionConjecture.LogBound.TraceCharts.BlockLevel
import SectionConjecture.LogBound.TraceCharts.RoomSheets
import SectionConjecture.LogBound.TraceCharts.RoomEndpoint
import SectionConjecture.LogBound.TraceCharts.MarkingCover

/-!
# Sheets at the vertices of the Legendre frame tower

Trmark 189–209. Choose each root room once per block, level and vertex,
before any choice of point on the translated cover. Its central fibre
is finite étale there. The number of sheets comes from the room over
its domain base, so no global freeness of the central fibre is needed.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors Polynomial LegendreBlock

namespace SheetAlgebras

variable {A G E : Type} [CommRing A] [Group G] [CommRing E] {C : PuncturedLineData A}
  {c : A} {F : Torsor C.B G} {e : ℕ+} {base : A →+* E}
  (r : Room c F e) (h : ClearOver C c base)

/-- The number of points in a geometric fibre is constant, even if the
translated cover on which the sheets live has several components. -/
theorem sheet_card [IsDomain A] {Ω : Type} [Field Ω] [IsAlgClosed Ω] (χ : E →+* Ω) :
    Nat.card (Sol χ (Sheet r h)) = Module.finrank r.D r.E := by
  have := isDomain r
  let := (χ.comp (central r h)).toAlgebra
  rw [Nat.card_congr (solEquiv r h χ)]
  exact (Nat.card_congr Sol.equivAlgHom).trans (ReturnBounds.etale_card r.D r.E Ω)

/-- Every central point of the sheet algebra gives the prescribed
algebraic point of the room, with root coordinate zero. -/
theorem over_res {χ : E →+* qbar} (x : Sol χ (Sheet r h)) :
    r.Over (χ.comp base) (x.toRingHom.comp (res r h)) := by
  refine RingHom.ext fun p => ?_
  change x (res r h (r.rail p)) = p.eval₂ (χ.comp base) 0
  rw [res_rail, Sol.commutes, Polynomial.hom_eval₂, map_zero]

include h in
theorem clear_comp (χ : E →+* qbar) : Clear C c (χ.comp base) := by
  intro a ha hne
  have ht := ((h a ha hne.symm).map χ).ne_zero
  rw [map_sub, sub_ne_zero] at ht
  exact ht

/-- Above every algebraic point, the central fibre has a sheet. -/
theorem sheet_nonempty (χ : E →+* qbar) : Nonempty (Sol χ (Sheet r h)) := by
  obtain ⟨δ, hδ⟩ := r.center (clear_comp h χ)
  have hh : δ.comp (algebraMap r.D r.E) = χ.comp (central r h) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (shade C c e))
    refine RingHom.ext fun P => ?_
    change δ (r.rail P) = χ (central r h (algebraMap A[X] r.D P))
    rw [central_algebraMap, Polynomial.hom_eval₂, map_zero]
    exact RingHom.congr_fun hδ P
  exact ⟨(solEquiv r h χ).symm ⟨δ, fun d => RingHom.congr_fun hh d⟩⟩

end SheetAlgebras

variable {k : Type} [Field k] [CharZero k] {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} {J I H : Type} {D : B.Paths J I H}
  {σ : k →+* ℂ} {O : OriginChart G} {s : V.family.Normalized O}
  {ι : Type} {z : ι → O.R} {C : D.OnCover s z σ}
  {T : Type} [CommRing T] {p : B.ring[X] →+* T} {q : T →+* B.ring}
  {P : PuncturedLineData B.ring} {Q : PuncturedLineData T}

open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily Transport

namespace BlockModel

variable [IsAlgClosed k] [IsDomain T]
  {A : Type} {Y : A → T} (R : BlockModel C p q P Q Y)
  {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {c : E} {a : LegendreBlock.Pair c} {f : Pass R.cage.W (chart c).U}
  (F : BlockFrames R.cage a f)

local notation "N₁" => C.P.Cover B.ring
local notation "Γ" b => GL (Ix × Ix) (ZMod (2 ^ b))

open Classical in
/-- The ordinary vertices use order one. At the cusp use the order
of the actual frame group at this level. -/
def order (b : ℕ) (j : J) : ℕ+ :=
  if R.M.centre j = R.M.cusp then ⟨Nat.card (Γ b), Nat.card_pos⟩ else 1

include F in
theorem pitch (b : ℕ) (j : J) : Pitch R.M.line (R.M.centre j) (Γ b) (R.order b j) := by
  intro h
  have he : R.M.centre j = R.M.cusp := (R.spread (F.level b)).centre_eq_cusp _ h
  simp [order, he]

/-- The actual level, regarded as a torsor over the descended line. -/
abbrev lineLevel (b : ℕ) : Torsor R.M.line.B (Γ b) := F.level b

/-- One room reused at all visits to this vertex. Neither the room nor
its root order depends on a chosen centre or on a bottom frame level. -/
def room (b : ℕ) (j : J) :
    Room (C := R.M.line) (R.M.centre j) (R.lineLevel F b) (R.order b j) := by
  have := rootLaw
  exact (full_room_exists (C := R.M.line) (c := R.M.centre j)
    (R.lineLevel F b) (R.pitch F b j)).choose

/-- The chosen room distinguishes frame readings and extends every change of frame. -/
theorem room_full (b : ℕ) (j : J) : FullRoom (R.room F b j) := by
  have := rootLaw
  exact (full_room_exists (C := R.M.line) (c := R.M.centre j)
    (R.lineLevel F b) (R.pitch F b j)).choose_spec

theorem room_domain (b : ℕ) (j : J) : IsDomain (R.room F b j).D := by
  have := R.M.D.isDomain
  exact SheetAlgebras.isDomain (R.room F b j)

/-- The central base is the same for every block and every level. -/
def coverBase : R.M.D.R →+* N₁ := (C.P.fromSpread B.ring).comp R.M.D.toSpread

theorem coverBase_eq (b₀ : ℕ) : R.coverBase = (R.spread (F.level b₀)).base := rfl

omit [IsAlgClosed k] [IsDomain T] in
theorem coverBase_sigma : R.coverBase (R.M.D.u 0) = 0 := by
  change C.P.fromSpread B.ring (R.M.D.toSpread (R.M.D.ψ Polynomial.X)) = 0
  rw [R.M.D.toSpread_ψ, eval_X, map_zero, map_zero]

omit [IsAlgClosed k] [IsDomain T] in
theorem coverBase_centre (j : J) :
    R.coverBase (R.M.centre j) = C.P.fromSpread B.ring (C.w j) := by
  rw [coverBase, RingHom.comp_apply, R.M.centre_eq]

variable (b : ℕ) (j : J)

local notation "r" => R.room F b j

include F b in
theorem clear_vertex : SheetAlgebras.ClearOver R.M.line (R.M.centre j) R.coverBase :=
  (R.spread (F.level b)).clearOver j

local notation "sepV" => R.clear_vertex F b j

/-- The component indexed by this block, level and named vertex in the
finite étale cover. Its ring, algebra and étale instances are inherited. -/
abbrev sheet := SheetAlgebras.Sheet r sepV

abbrev centreMap := SheetAlgebras.central r sepV

abbrev res := SheetAlgebras.res r sepV

theorem central_rail :
    (R.centreMap F b j).comp (algebraMap R.M.D.R[X] (r).D) = eval₂RingHom R.coverBase 0 :=
  SheetAlgebras.central_rail r sepV

theorem res_algebraMap (x : (r).D) :
    R.res F b j (algebraMap (r).D (r).E x) =
      algebraMap N₁ (R.sheet F b j) (R.centreMap F b j x) :=
  SheetAlgebras.res_algebraMap r sepV x

theorem res_rail (P : R.M.D.R[X]) :
    R.res F b j ((r).rail P) = algebraMap N₁ (R.sheet F b j) (P.eval₂ R.coverBase 0) :=
  SheetAlgebras.res_rail r sepV P

/-- The sheet count needed by `graphData`. -/
theorem sheet_card {Ω : Type} [Field Ω] [IsAlgClosed Ω] (χ : N₁ →+* Ω) :
    Nat.card (Sol χ (R.sheet F b j)) = Module.finrank (r).D (r).E := by
  have := R.M.D.isDomain
  exact SheetAlgebras.sheet_card r sepV χ

/-- In particular, the count at a complex marking is positive. -/
theorem rank_pos (χ : N₁ →+* ℂ) : 0 < Module.finrank (r).D (r).E := by
  rw [← R.sheet_card F b j χ]
  have : Nonempty (Sol χ (R.sheet F b j)) :=
    ((r).full _).map (SheetAlgebras.solEquiv r sepV χ).symm
  exact Nat.card_pos_iff.mpr ⟨this, LocalFree.finite_sol χ⟩

theorem central_point (χ : N₁ →+* ℂ) :
    RoomMarks.basePoint r (χ.comp R.coverBase) 0 (RoomSheets.shade_ne_zero sepV χ) =
      χ.comp (R.centreMap F b j) :=
  RoomSheets.basePoint_central r sepV χ

theorem res_above {Ω : Type} [CommRing Ω] {ψ : N₁ →+* Ω} (δ : Sol ψ (R.sheet F b j)) :
    (δ.toRingHom.comp (R.res F b j)).comp (algebraMap (r).D (r).E) =
      ψ.comp (R.centreMap F b j) := by
  refine RingHom.ext fun d => ?_
  change δ (R.res F b j (algebraMap (r).D (r).E d)) = ψ (R.centreMap F b j d)
  rw [res_algebraMap, Sol.commutes]

/-- Restrict an algebraic sheet at the origin and apply the embedding.
This is above the same central base point as the analytic room. -/
theorem complex_origin {φ : k →+* qbar} {τ : qbar →+* ℂ} (hτ : τ.comp φ = σ)
    (x : Sol C.P.zeroPoint N₁) (δ : Sol (φ.comp x.toRingHom) (R.sheet F b j)) :
    (τ.comp (δ.toRingHom.comp (R.res F b j))).comp (algebraMap (r).D (r).E) =
      RoomMarks.basePoint r ((σ.comp x.toRingHom).comp R.coverBase) 0
        (RoomSheets.shade_ne_zero sepV (σ.comp x.toRingHom)) := by
  rw [central_point, RingHom.comp_assoc, res_above, ← RingHom.comp_assoc,
    ← RingHom.comp_assoc, hτ]

variable {b₀ : ℕ} (h₀ : 1 ≤ b₀) (hb : b₀ ≤ b) (χ : C.P.Cover B.ring →+* qbar)

local notation "S₀" => R.M.D.bottom R.M.line R.M.cusp (F.level b₀)
local notation "U₀" => R.M.D.coords R.M.line R.M.cusp (F.level b₀)
local notation "X₀" => R.spread (F.level b₀)

theorem order_eq :
    R.order b j = (X₀).rootOrder (R.marked F h₀ hb (χ.comp R.coverBase)) j := rfl

theorem marked_over : (R.marked F h₀ hb (χ.comp R.coverBase)).q = χ.comp (X₀).base := rfl

/-- At a point over the origin this is the original route marking. -/
theorem marked_origin (φ : k →+* qbar) (x : Sol C.P.zeroPoint N₁) :
    R.marked F h₀ hb ((φ.comp x.toRingHom).comp R.coverBase) =
      (X₀).levelAt φ x R.cusp_mem (F.level b) (F.reduces h₀ hb) :=
  R.marked_atLift F h₀ hb φ x

theorem sheet_nonempty : Nonempty (Sol χ (R.sheet F b j)) :=
  SheetAlgebras.sheet_nonempty r sepV χ

/-- Put this same marked chart at the named vertex, retaining the level
and frames. Only the order of the root changes at an ordinary vertex. -/
def vertexChart : MarkedChart ((S₀).withVertex (R.M.centre j)) :=
  (R.marked F h₀ hb (χ.comp R.coverBase)).atVertex (R.M.centre j)
    (SheetAlgebras.clear_comp sepV χ) (R.order b j) (R.pitch F b j)

/-- The point of the room is the restriction of the chosen sheet on
the translated cover. -/
theorem sheet_over (δ : Sol χ (R.sheet F b j)) :
    (r).Over (R.marked F h₀ hb (χ.comp R.coverBase)).q (δ.toRingHom.comp (R.res F b j)) :=
  SheetAlgebras.over_res r sepV δ

/-- Lift through the chosen central sheet, using the very room that
defines the finite étale cover. -/
def roomLift (δ : Sol χ (R.sheet F b j)) :
    (R.vertexChart F b j h₀ hb χ).RoomLift ((U₀).withVertex (R.M.centre j)) :=
  RoomEndpoint.liftThrough (R.vertexChart F b j h₀ hb χ) ((U₀).withVertex (R.M.centre j))
    r (δ.toRingHom.comp (R.res F b j))
    (R.sheet_over F b j h₀ hb χ δ)

theorem roomLift_room (δ : Sol χ (R.sheet F b j)) :
    (R.roomLift F b j h₀ hb χ δ).r = r := rfl

theorem roomLift_constant (δ : Sol χ (R.sheet F b j)) (x : (r).E) :
    MvPowerSeries.constantCoeff ((R.roomLift F b j h₀ hb χ δ).δ x) = δ (R.res F b j x) :=
  RoomEndpoint.constantCoeff_liftThrough (R.vertexChart F b j h₀ hb χ)
    ((U₀).withVertex (R.M.centre j))
    r (δ.toRingHom.comp (R.res F b j))
    (R.sheet_over F b j h₀ hb χ δ) x

section Graph

open Trace TraceRows
variable [FiniteDimensional K L] {Λ₀ : Type} [Fintype Λ₀] [DecidableEq Λ₀]
  (paths : Λ₀ → Pass R.cage.W (chart c).U)
  (frames : ∀ i, BlockFrames R.cage a (paths i))
  (levels : Λ₀ → ℕ) (vertices : Λ₀ → J)

/-- The cover to use in the window construction. The finite index
can enumerate the required triples of block, level and named vertex. -/
abbrev sheetGraph {g : ℕ} {Λ : Trace.Basis g} {S : Set (Space g)}
    (ev : Evaluation C Λ S) {x₀ : Space g} (hx : x₀ ∈ S) (nWindows : ℕ) :=
  graphData (fun i => R.sheet (frames i) (levels i) (vertices i)) ev hx
    (fun i => let room := R.room (frames i) (levels i) (vertices i)
      Module.finrank room.D room.E)
    (fun i χ => R.sheet_card (frames i) (levels i) (vertices i) χ) nWindows

variable {g : ℕ} {Λ : Trace.Basis g} {S : Set (Space g)}
  (ev : Evaluation C Λ S) {x₀ : Space g} (hx : x₀ ∈ S) (nWindows : ℕ)

local notation "Dg" => R.sheetGraph paths frames levels vertices ev hx nWindows

theorem sheetGraph_adjoin :
    Algebra.adjoin (Dg).R (Set.range (Dg).coord) = ⊤ :=
  graphData_adjoin _ _ _ ev hx nWindows

omit [DecidableEq Λ₀] in
/-- The degree of the graph cover is positive as soon as there is
at least one window per marking. -/
theorem degree_pos (hw : 0 < nWindows) :
    0 < Module.finrank K L * (∏ i, let room := R.room (frames i) (levels i) (vertices i)
      Module.finrank room.D room.E) * nWindows := by
  have h : 0 < Nat.card (Sol (σ.comp C.P.zeroPoint) (C.P.Cover B.ring)) := by
    rw [C.card_at]
    exact Module.finrank_pos
  obtain ⟨⟨χ⟩, -⟩ := Nat.card_pos_iff.mp h
  exact Nat.mul_pos (Nat.mul_pos Module.finrank_pos (Finset.prod_pos fun i _ =>
    R.rank_pos (frames i) (levels i) (vertices i) χ.toRingHom)) hw

end Graph

end BlockModel
end SectionConjecture.LogBound.TraceCharts
