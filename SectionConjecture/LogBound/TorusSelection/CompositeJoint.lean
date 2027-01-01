import SectionConjecture.LogBound.TorusSelection.CodeDisplay

/-!
# Register all composite codes of the finite displays

Trmark 95–119, 163–220 and trcal 238–258. Choose the frames once
for the whole display family, before a model or an occupied bin.
Use the translated graph with all slot, composite and desk indices.
-/

set_option autoImplicit false
set_option maxHeartbeats 130000

namespace SectionConjecture.LogBound.TorusSelection.Coverage

open SAV AV Vertical TorusCharts TorusCharts.Centre MarkedCharts MvPolynomial GenericData
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds
open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open SeedEstimates.CircleSeed.GeometricTree

attribute [local instance] Counterexample.Coordinates.completedAlgebra

noncomputable section

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {X : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {c₀ : Counterexample G X m y} {c : c₀.Coordinates} {o : c₀.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {l : o.Charts f.π.toProjector}
  {U : ScalarOpen l.φ.W.family}
  {N : ℕ} {K L' : Type} [Field K] [Field L']
  [Algebra (MvPolynomial (Fin f.π.a) U.C.R) K] [Algebra K L']
  {B : Centre U N K L'} {σ : k →+* ℂ}

open SeedEstimates.GeneratingLine
open scoped Polynomial

open SeedEstimates SeedEstimates.RootedSweep MarkedCharts.HallFrames
open Transport
open SectionConjecture.LogBound.LegendreBlock

variable [CharZero k] [IsAlgClosed k]

omit [IsAlgClosed k] in
/-- Reindex a line by a new list of sections, retaining its two charts. The cusp is lifted
by zero. -/
private def replaceSections {E T J J' : Type} [CommRing E] [CommRing T] {g : ℕ}
    {f : MvPolynomial (Fin g) k →+* E} {p : Polynomial E →+* T} {q : T →+* E}
    {N : PuncturedLineData T} {w : J → E} (M : LineModel f p q N 0 w)
    (v : J' → E) (a : J' → M.A.R) (ha : ∀ j, M.A.incl (a j) = v j) :
    LineModel f p q N 0 v :=
  ⟨M.A, M.D, M.line, M.aux_eq, M.holes_eq, 0, map_zero _, a, ha⟩

omit [IsAlgClosed k] in
/-- With the cusp lifted by zero, every centre is the constant polynomial of its lift. -/
private theorem centre_at_zero {E T J : Type} [CommRing E] [CommRing T] {g : ℕ}
    {f : MvPolynomial (Fin g) k →+* E} {p : Polynomial E →+* T} {q : T →+* E}
    {N : PuncturedLineData T} {w : J → E}
    (M : LineModel f p q N 0 w) (h : M.cusp = 0) (j : J) :
    M.centre j = M.D.ψ (Polynomial.C (M.lift j)) := by
  unfold LineModel.centre
  split
  · rename_i hw
    have hz : M.lift j = 0 := M.A.inj <|
      (M.lift_eq j).trans (hw.trans ((map_zero q).trans (map_zero M.A.incl).symm))
    rw [h, hz, map_zero, map_zero]
  · rfl

/-- Two records with the same hall, cage, specialization and cusp agree once their levels and
their centres do. -/
private theorem record_eq {V R : Type} [CommRing R] {J : Hall} {C : Cage J}
    {F F' : SeedFrames C.W} (s : J.A →+* R) (z : J.A) {v v' : V → J.A}
    (hF : F = F') (hv : v = v') :
    (⟨J, C, F, s, z, v⟩ : LineRecord V R) = ⟨J, C, F', s, z, v'⟩ := by
  subst hF hv
  rfl

omit [IsAlgClosed k] in
/-- The centres of a line whose cusp is lifted by zero, read along `v`, are the function `c`
once `c` is given by the lifts. All comparisons are between functions. -/
private theorem centres_heq {E T J : Type} [CommRing E] [CommRing T] {g : ℕ}
    {f : MvPolynomial (Fin g) k →+* E} {p : Polynomial E →+* T} {q : T →+* E}
    {N : PuncturedLineData T} {w : J → E} (M : LineModel f p q N 0 w) (h0 : M.cusp = 0)
    {α γ : Type} (v : α → J) {l' : α → M.A.R} {c : α → γ}
    (hJ : J = α) (hγ : M.D.R = γ) (hl : HEq M.lift l') (hv : HEq v (id : α → α))
    (hsec : ∀ x, HEq (c x) (M.D.ψ (Polynomial.C (l' x)))) :
    HEq (fun x => M.centre (v x)) c := by
  subst hJ hγ
  obtain rfl := eq_of_heq hl
  obtain rfl := eq_of_heq hv
  exact heq_of_eq (funext fun x => (centre_at_zero M h0 x).trans (eq_of_heq (hsec x)).symm)

/-- Apply two functions that agree to two arguments that agree. -/
private theorem apply_heq_apply {α α' β β' : Type} {f : α → β} {g : α' → β'} {x : α} {y : α'}
    (hα : α = α') (hβ : β = β') (hf : HEq f g) (hx : HEq x y) : HEq (f x) (g y) := by
  subst hα hβ
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hx
  rfl

section Rows

open TraceCharts ArchSlice.Wire.ReferenceFeet

omit [CharZero k] [IsAlgClosed k] in
private theorem finite_vertex (I : Type) [Finite I] (m : ℕ) : Finite (Vertex I m) :=
  inferInstance

omit [CharZero k] [IsAlgClosed k] in
private theorem finite_edges (I : Type) [Finite I] (m : ℕ) : Finite (I × Fin (m + 2)) :=
  inferInstance

omit [CharZero k] [IsAlgClosed k] in
private theorem finite_tests (I : Type) [Finite I] (m : ℕ) {Q : Type} [Finite Q] (q₀ : Q) :
    Finite (Tests I m q₀) :=
  inferInstance

variable [Algebra.IsAlgebraic ℚ k] (σ) (e : Setup l) {T : Type} [CommRing T] [IsDomain T]
    (lift : B.ring[X] →+* T) (spec : T →+* B.ring) (P : PuncturedLineData B.ring) (c : B.ring)
    (Q : PuncturedLineData T) (c₀ : T) (J₀ : Hall) (C₀ : Cage J₀) (ψ : J₀.A →+* T)

/-- One row of `SeedBase.Tables`: the data of the table at a single seed. The rows of the
displays are built one at a time, and `tablesOfRows` collects them. -/
private structure Row where
  J : Type
  I : Type
  H : Type
  fj : Finite J
  fi : Finite I
  fh : Finite H
  D : B.Paths J I H
  tour : D.OnCover l.sectionAtZero (fun g : e.Y => g.val) σ
  listed : tour.Listed P c
  line : SeedLine tour lift spec P Q c₀
  base : Hom line.hall J₀
  base_eq : line.M.D.incl.comp base.ψ = ψ
  cage_eq : line.cage = C₀.pull base
  pass : Pass line.cage.W C₀.W
  pass_base : C₀.baseHom.comp pass.toHom = base.comp line.cage.baseHom
  pass_w : pass.ψ C₀.w = line.cage.w

variable {σ e lift spec P c Q c₀ J₀ C₀ ψ}

/-- The prescribed system of a row, as in `SeedBase.Tables.ledger`. -/
private def Row.ledger (r : Row σ e lift spec P c Q c₀ J₀ C₀ ψ) (frames : SeedFrames C₀.W) :
    Σ J, SeedFrames J :=
  ⟨r.line.cage.W, frames.pull r.pass⟩

/-- A table is a family of rows. -/
private def tablesOfRows (S : SeedBase B σ)
    (R : ∀ t, Row σ e (S.lift t) (S.spec t) (S.line t) (S.cusp t) (S.Q t) (S.lifted t)
      (S.J₀ t) (S.C₀ t) (S.ψ t)) : S.Tables e where
  J t := (R t).J
  I t := (R t).I
  H t := (R t).H
  fj t := (R t).fj
  fi t := (R t).fi
  fh t := (R t).fh
  D t := (R t).D
  tour t := (R t).tour
  listed t := (R t).listed
  line t := (R t).line
  base t := (R t).base
  base_eq t := (R t).base_eq
  cage_eq t := (R t).cage_eq
  pass t := (R t).pass
  pass_base t := (R t).pass_base
  pass_w t := (R t).pass_w

/-- The hall of a line model at the chosen point of the fibre, as in `CodeSeed.hallAt`. -/
private abbrev hallOf {Z : Type} {w₀ : Z → B.ring} (σ : k →+* ℂ)
    (M : LineModel B.spreadChart lift spec Q 0 w₀) (fibre : Nonempty B.Fibre) : Hall :=
  M.D.orderedHall σ (σ.comp fibre.some.toRingHom) (fibre_point_spreadChart fibre.some)

/-- The line of the model as a cage over that hall, as in `CodeSeed.cageAt`. -/
private abbrev cageOf {Z : Type} {w₀ : Z → B.ring} (σ : k →+* ℂ)
    (M : LineModel B.spreadChart lift spec Q 0 w₀) (fibre : Nonempty B.Fibre) :
    Cage (hallOf σ M fibre) :=
  M.line

variable {J I H : Type} {D : B.Paths J I H}
    {Cv : D.OnCover l.sectionAtZero (fun g : e.Y => g.val) σ}
    {fj : Finite J} {fi : Finite I} {fh : Finite H}
    {Z : Type} {w₀ : Z → B.ring} {M : LineModel B.spreadChart lift spec Q 0 w₀}
    {s : J → M.A.R} {hs : ∀ j, M.A.incl (s j) = Cv.w j}
    {fibre : Nonempty B.Fibre} {hole : (0 : T) ∈ Q.holes}
    {central : spec '' (Q.holes : Set T) = P.holes} {listed : Cv.Listed P 0}
    {g : Hom (hallOf σ M fibre) J₀} {hg : M.D.incl.comp g.ψ = ψ}
    {cage : cageOf σ M fibre = C₀.pull g}
    {r : Pass (cageOf σ M fibre).W C₀.W}
    {base : C₀.baseHom.comp r.toHom = g.comp (cageOf σ M fibre).baseHom}
    {par : r.ψ C₀.w = (cageOf σ M fibre).w}

variable (Cv fj fi fh M s hs fibre hole central listed g hg cage r base par) in
/-- The row over a line model whose sections are replaced by those of a tour. The comparison
data are stated over the ordered hall of the model. -/
private def Row.ofModel : Row σ e lift spec P 0 Q 0 J₀ C₀ ψ where
  J := J
  I := I
  H := H
  fj := fj
  fi := fi
  fh := fh
  D := D
  tour := Cv
  listed := listed
  line := ⟨replaceSections M Cv.w s hs, fibre, hole, central, by rw [map_zero]; exact listed⟩
  base := g
  base_eq := hg
  cage_eq := cage
  pass := r
  pass_base := base
  pass_w := par

omit [Algebra.IsAlgebraic ℚ k] in
private theorem Row.ofModel_ledger (frames : SeedFrames C₀.W) :
    (Row.ofModel Cv fj fi fh M s hs fibre hole central listed g hg cage r base par).ledger frames =
      ⟨(cageOf σ M fibre).W, frames.pull r⟩ :=
  rfl

end Rows

namespace CodeSeed

variable {I₀ : Type} [Fintype I₀] [DecidableEq I₀] {O₀ : VariationTuple}
    {V₀ : TensorPresentation O₀ I₀} (a : CodeSeed σ B.spreadChart V₀)

open Matrix Polynomial ArchSlice.Wire.ReferenceFeet
local instance jointDisplayDigit : Digit := ⟨2, Nat.prime_two⟩

variable [Algebra.IsAlgebraic ℚ k]


variable {a} {e : Setup l} {n det : ℕ}

/-- Any windows chosen by the price menu give the very same ledger. -/
def Display.Names (d : a.Display e n det) (entry : Σ J, SeedFrames J) : Prop :=
  ∀ {Tag : Type} (W : Tag → Set (a.hallAt d.M d.fibre).Pt),
    (⟨(d.frame.cover d.cov W).C.W, (d.frame.cover d.cov W).toSeedFrames⟩ :
      Σ J, SeedFrames J) = entry

/-- The cover, specialization to the spread, and the centres of the displayed tour. -/
def Display.record (d : a.Display e n det) {Tag : Type}
    (W : Tag → Set (a.hallAt d.M d.fibre).Pt) : LineRecord (Vertex I₀ d.u.tour.m) B.ring :=
  ⟨a.hallAt d.M d.fibre, a.cageAt d.M d.fibre, (d.frame.cover d.cov W).toSeedFrames,
    d.M.D.toSpread, 0, d.u.X.centre⟩

/-- The displayed tour on the actual pullback. The point, names,
order, raw functions, lifts and centres are the original ones. -/
def Display.Reads (d : a.Display e n det) (P : B.chart.Pullback l.sectionAtZero) : Prop :=
  ∃ v : TowerStops (H := B) σ l.sectionAtZero (fun g : e.Y => g.val)
      d.M.D d.frame 1 d.h.aux, v.tour.R.P = P ∧ d.u.SameStops v

/-- A single equivalence of the vertex sets, with the whole specialized
line on all window families and the original point at each vertex. -/
def Display.vertices (d : a.Display e n det) {S : SeedBase B σ}
    (A : S.Tables e) (t : S.Seed) : Prop :=
  ∃ v : Vertex I₀ d.u.tour.m ≃ A.J t,
    (∀ {Tag : Type} (W : Tag → Set (a.hallAt d.M d.fibre).Pt),
      A.record t v = d.record W) ∧ ∀ j,
      (A.tour t).w (v j) = d.u.tour.R.w j ∧
        HEq (A.coord t (v j)) (d.u.X.centre j)

/-- The table keeps the original frame and vertices. A pullback with
the same marked sections reads the very same ordered tour. -/
def Display.atSeed (d : a.Display e n det) {S : SeedBase B σ}
    (A : S.Tables e) (t : S.Seed) : Prop :=
  d.Names (A.ledger t) ∧ d.vertices A t ∧
    ∀ W : (A.D t).OnCover l.sectionAtZero (fun g : e.Y => g.val) σ,
      W.w = (A.tour t).w → d.Reads W.P

variable {Λ : Type} [Finite Λ] {O : Λ → VariationTuple} {I : Λ → Type}
    [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)] {V : ∀ j, TensorPresentation (O j) (I j)}
    {N₀ det₀ : Λ → ℕ} {D : ∀ j, CodeSeed σ B.spreadChart (V j)}
    (F : ∀ j, (D j).Display e (N₀ j) (det₀ j))

/-- Compare each display with the corresponding summand of the original seed base. -/
def TableAt (A : (base D).Tables e) (t : Λ) : Prop :=
  (F t).atSeed A t

/-- One table for the whole finite family, chosen before the windows. -/
def HasTables : Prop := ∃ A : (base D).Tables e, ∀ t : Λ, TableAt F A t

/-- The table construction is uniform in the displayed tensor data.
The system, order, coefficient field and all vertex indices are those
of the supplied family. -/
def Installs (B : Centre U N K L') (σ : k →+* ℂ) (e : Setup l) : Prop :=
  ∀ {Λ : Type} [Finite Λ] {O : Λ → VariationTuple} {I : Λ → Type}
    [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)] {V : ∀ j, TensorPresentation (O j) (I j)}
    {N₀ det₀ : Λ → ℕ} {D : ∀ j, CodeSeed σ B.spreadChart (V j)}
    (F : ∀ j, (D j).Display e (N₀ j) (det₀ j)), HasTables F

omit [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k] in
/-- The holes of the specialized line are the images of the holes. -/
private theorem central (a : CodeSeed σ B.spreadChart V₀) :
    a.spec '' (a.Q.holes : Set a.T) = (a.Q.map a.spec).holes := by
  ext y
  exact (Set.mem_image _ _ _).trans (PuncturedLineData.mem_map_iff _).symm

namespace Display

open TraceCharts

variable (d : a.Display e n det)

/- The terms of a display are large, with much sharing. The linter for section variables walks
the proofs below without using the sharing, so it is switched off for them, as in
`TowerStops.change_cover`. For the same reason the proofs below do not rewrite, and they compare
the row with the display by `rfl` on functions that are not yet applied. -/

set_option linter.unusedSectionVars false in
include d in
/-- The order contains a first leg even if no individual slot has been selected. -/
private theorem inhabited : Nonempty I₀ := by
  have hn : 0 < d.u.tour.n := lt_of_lt_of_le (by decide : 0 < 2) d.u.tour.order.long
  exact ⟨(d.u.tour.order.leg ⟨0, hn⟩).choose⟩

set_option linter.unusedSectionVars false in
/-- Every hole in this chart is a puncture of its own spread line. -/
private theorem listed :
    d.u.tour.R.Listed (a.Q.map a.spec) 0 := by
  have := d.inhabited
  apply d.u.lists_line
  exact d.M.holes_specialize.trans (central a)

set_option linter.unusedSectionVars false in
/-- Equality of the complete levels on the original cage. -/
private theorem levels {Tag : Type} (W : Tag → Set (a.hallAt d.M d.fibre).Pt) :
    (d.frame.cover d.cov W).toSeedFrames =
      (SeedFrames.ofIntegral (composite_integral V₀ a.legs.arm)).pull d.h.r :=
  eq_of_heq (Sigma.mk.inj (d.ledger W)).2

/-- The row of the table at the displayed tour: the line of `d.M` with the lifts of `d.u`, and
the pass of `d.h`. -/
private def row : Row σ e a.lift a.spec (a.Q.map a.spec) 0 a.Q 0 a.J a.C a.ψ :=
  Row.ofModel d.u.tour.R (finite_vertex _ _) (finite_edges _ _) (finite_tests _ _ _) d.M d.u.lift
    (fun j => (d.u.sections j).1) d.fibre a.hole (central a) d.listed d.h.g d.h.hg d.h.cage d.h.r
    d.h.base d.h.par

set_option linter.unusedSectionVars false in
/-- The ledger of the row is the one of the display. -/
private theorem row_names :
    d.Names (d.row.ledger (SeedFrames.ofIntegral (composite_integral V₀ a.legs.arm))) := by
  intro Tag W
  exact (d.ledger W).trans (Row.ofModel_ledger _).symm

set_option linter.unusedSectionVars false in
/-- A pullback with the same marked sections reads the tour of the row. -/
private theorem row_reads (W : d.row.D.OnCover l.sectionAtZero (fun g : e.Y => g.val) σ)
    (hw : W.w = d.row.tour.w) : d.Reads W.P := by
  have := d.inhabited
  exact d.u.change_cover W hw

/-- The table with the single row of `d`. -/
private def single : (base fun _ : Unit => a).Tables e :=
  tablesOfRows (base fun _ : Unit => a) fun _ => d.row

/-- The vertices of the row are those of the displayed tour. -/
private def va : Vertex I₀ d.u.tour.m ≃ d.row.J := Equiv.refl _

set_option linter.unusedSectionVars false in
/-- The centres of the row are those of the displayed tour, by `d.u.sections`. They are
compared as functions: on applied terms the comparison does not terminate in practice. -/
private theorem row_centres : HEq (fun x => d.row.line.M.centre (d.va x)) d.u.X.centre :=
  centres_heq d.row.line.M (by rfl) (⇑d.va) (by rfl) (by rfl) (by rfl) (by rfl)
    (fun x => heq_of_eq (d.u.sections x).2)

set_option linter.unusedSectionVars false in
/-- The table with the single row of `d` reads the display. -/
private theorem atSeed_row : d.atSeed d.single () := by
  refine ⟨d.row_names, ⟨d.va, ?_, fun j => ⟨?_, ?_⟩⟩, d.row_reads⟩
  · intro Tag W
    exact record_eq _ _ (d.levels W).symm (eq_of_heq d.row_centres)
  · rfl
  · exact apply_heq_apply (f := fun x => d.row.line.M.centre (d.va x)) (x := j)
      (by rfl) (by rfl) d.row_centres HEq.rfl

end Display

/-- Install the preliminary diagram of each displayed tour with the
line of `d.M` and the pass of `d.h`. For the new vertex lifts use
`d.u.lift` with `d.u.sections`. Apply `TowerStops.lists_line` by
`D.toSpread_eq` and `M.holes_eq`, then use `d.ledger` and
`TowerStops.change_cover` on that same chart. No reindexing by degree
or replacement by an isomorphic frame suffices. -/
theorem tables (B : Centre U N K L') (σ : k →+* ℂ) (e : Setup l) : Installs B σ e := by
  intro Λ _ O I _ _ V N₀ det₀ D F
  exact ⟨tablesOfRows (base D) fun t : Λ => (F t).row, fun t : Λ => (F t).atSeed_row⟩

end CodeSeed
end
end SectionConjecture.LogBound.TorusSelection.Coverage
