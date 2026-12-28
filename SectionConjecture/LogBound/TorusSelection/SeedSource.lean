import SectionConjecture.LogBound.TorusSelection.SeedPrefix
import SectionConjecture.LogBound.TorusCharts.AuxiliaryRoutes
import SectionConjecture.LogBound.MarkedCharts.SeedFrames

/-!
# The seed data of the prefix, from the ordinary diagram on a centre

Doubt 13 (#3672), source of `Coverage.SeedInput`. Trmark 153–209, [M] 4880–4888,
6262–6275 and 7140–7181. The finite seed family comes from the ordinary generation
diagram (for a live plan: the occurrences `Σ c, (q c).Slot` of the requests
`Ordinary.requests`), spread to one centre `B`. Per seed the diagram supplies, as in
(D1)–(D4) of #3672 (comment 8133359563):

* (D2) its own punctured line on `B.ring` at `σ = 0`, with a named cusp among its holes;
* (D4) its auxiliary sections, separated from the holes (units), and the actual paths
  at the working parameter from the moving base point to them;
* (D1) the actual lifts of the line over its line chart: an étale `T` over `B.ring[X]`
  with the specialization at `X = 0`, the moving line `Q` and the lifted cusp `c₀`;
* (D3) the frames of its integral system on its original hall.

The link from the diagram to these data on `B` is kept explicit (`SeedSpread`): there is
no map from an abstract plan to a centre, since it needs the actual étale bases and
retractions, the boundary coordinates and the joint shrink. The line `P` alone does not
determine `Q` or a pass, so the lifts are part of the link. Repeated occurrences of one
system read the same seed (`kind`), as in `SeedFamily` (#4383).

From the link, everything else in `SeedInput B ε` is derived here, for every `ε > 0`:
the routes are those of the given paths (`LineData.Paths.routes`, with (R1)–(R3)), the
boxes are a subdivision at `ε` (`PathBoxes.exists_boxes`), the fixed sections are the
cusp and the auxiliary sections, and `FixedClear` holds by `fixedClear_of_units`. Only
the boxes depend on `ε`.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusCharts.Centre.LineData

open SAV AV Vertical OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems

variable {k : Type} [Field k] {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L] {B : Centre U N K L}

/-- The line data of a punctured line with a named cusp among its holes and a
family of auxiliary sections clear of the holes. -/
def ofLine (C : PuncturedLineData B.ring) (c : B.ring) (hc : c ∈ C.holes) {J : Type}
    (aux : J → B.ring) (clear : ∀ j, ∀ y ∈ C.holes, IsUnit (aux j - y)) :
    B.LineData C.holes J where
  holes q := q
  cusp := ⟨c, hc⟩
  sep q q' h := C.sep q q.2 q' q'.2 fun e => h (Subtype.ext e)
  aux := aux
  clear j q := clear j q q.2

end SectionConjecture.LogBound.TorusCharts.Centre.LineData

namespace SectionConjecture.LogBound.TorusSelection.Coverage

open SAV AV Vertical TorusCharts TorusCharts.Centre MarkedCharts
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open scoped Polynomial

attribute [local instance] Counterexample.Coordinates.completedAlgebra

noncomputable section

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k]
  [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {X : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {c₀ : Counterexample G X m y} {c : c₀.Coordinates} {o : c₀.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {l : o.Charts f.π.toProjector}
  {U : ScalarOpen l.φ.W.family}
  {N : ℕ} {K L' : Type} [Field K] [Field L']
  [Algebra (MvPolynomial (Fin f.π.a) U.C.R) K] [Algebra K L']

/-- **The ordinary seeds spread to the centre `B`** (the explicit link). For each seed
(an underlying system of the diagram): its punctured line on `B.ring` with its cusp
(D2), its auxiliary sections and actual paths at the working parameter (D4), the actual
lifts of its line over its line chart (D1), and the frames on its original hall (D3).
The occurrences `Λ` (for a live plan, `Σ c, (q c).Slot`) read their seed by `kind`. -/
structure SeedSpread (B : Centre U N K L') (σ : k →+* ℂ) where
  /-- The underlying systems of the diagram. -/
  Seed : Type
  [finite : Finite Seed]
  /-- (D2) The punctured line of the seed at `σ = 0` and its cusp. -/
  line : Seed → PuncturedLineData B.ring
  cusp : Seed → B.ring
  cusp_mem : ∀ t, cusp t ∈ (line t).holes
  /-- (D4) The auxiliary sections, clear of the holes. -/
  J : Seed → Type
  [finJ : ∀ t, Finite (J t)]
  aux : ∀ t, J t → B.ring
  aux_clear : ∀ t j, ∀ y ∈ (line t).holes, IsUnit (aux t j - y)
  /-- (D4) The actual paths at the working parameter, from the moving base point
  `cusp + param` to the auxiliary section `target a`, at every lift. -/
  A : Seed → Type
  [finA : ∀ t, Finite (A t)]
  target : ∀ t, A t → J t
  param : Seed → ℂ
  paths : ∀ t, (LineData.ofLine (line t) (cusp t) (cusp_mem t) (aux t)
    (aux_clear t)).Paths σ (param t) (target t)
  /-- (D1) The actual lifts of the line over its line chart. -/
  T : Seed → Type
  [ring : ∀ t, CommRing (T t)]
  [domain : ∀ t, IsDomain (T t)]
  lift : ∀ t, B.ring[X] →+* T t
  spec : ∀ t, T t →+* B.ring
  etale : ∀ t, (lift t).Etale
  spec_lift : ∀ t, (spec t).comp (lift t) = Polynomial.evalRingHom 0
  Q : ∀ t, PuncturedLineData (T t)
  lifted : ∀ t, T t
  hole : ∀ t, lifted t ∈ (Q t).holes
  central : ∀ t, spec t '' ((Q t).holes : Set (T t)) = (line t).holes
  cusp_eq : ∀ t, spec t (lifted t) = cusp t
  /-- (D3) The frames of the integral system of the seed on its original hall. How the
  system reaches the line chart is open with oai-miner (#475057). -/
  H : Seed → Hall
  frames : ∀ t, SeedFrames (H t)
  /-- The occurrences, each reading the seed of its underlying system. -/
  Λ : Type
  [finΛ : Finite Λ]
  kind : Λ → Seed

attribute [instance] SeedSpread.finite SeedSpread.finJ SeedSpread.finA SeedSpread.ring
  SeedSpread.domain SeedSpread.finΛ

namespace SeedSpread

variable {B : Centre U N K L'} {σ : k →+* ℂ} (S : SeedSpread B σ)

/-- The line data of a seed. -/
abbrev lineData (t : S.Seed) : B.LineData (S.line t).holes (S.J t) :=
  LineData.ofLine (S.line t) (S.cusp t) (S.cusp_mem t) (S.aux t) (S.aux_clear t)

/-- The routes of a seed: its actual paths, with the disks in its punctured line as
patches. They do not depend on `ε`. -/
def routes (t : S.Seed) : B.Routes (Option (S.J t)) (S.A t) (S.line t).holes :=
  (S.paths t).routes

/-- The routes satisfy (R1)–(R3) as soon as the line has two holes. -/
def auxiliary (t : S.Seed) (h2 : ∃ q q' : (S.line t).holes, q ≠ q') :
    (S.routes t).Auxiliary σ :=
  (S.paths t).auxiliary h2

/-- One subdivision at `ε` per seed. -/
theorem exists_boxes {ε : ℝ} (hε : 0 < ε) :
    ∃ depth : S.Seed → ℕ,
      Nonempty (∀ t, PathBoxes (S.routes t).path (S.routes t).patches ε (depth t + 2)) := by
  let : Finite B.Fibre := CentreFibre.finite B.chart.centre B.ring
  choose depth hb using fun t => PathBoxes.exists_boxes (S.routes t).cont (S.routes t).cover hε
  exact ⟨depth, ⟨fun t => (hb t).some⟩⟩

/-- The literal fixed sections at the endpoints: the cusp at the base point and the
auxiliary sections at the ends. The interior vertices are interpolated later. -/
def w₀ (t : S.Seed) (depth : ℕ) : Routes.Vertex (Option (S.J t)) (S.A t) depth → B.ring :=
  Sum.elim (S.routes t).fixed fun _ => 0

/-- At the prescribed endpoints the fixed sections are those of the routes. -/
theorem w₀_fixed (t : S.Seed) {ε : ℝ} {depth : ℕ}
    (bx : PathBoxes (S.routes t).path (S.routes t).patches ε (depth + 2)) (x : B.Fibre)
    (j : Routes.Vertex (Option (S.J t)) (S.A t) depth)
    (hj : j ∉ ((S.routes t).diagram bx).move) :
    x (S.w₀ t depth j) = ((S.routes t).diagram bx).fixed x j := by
  cases j with
  | inl e => rfl
  | inr q => exact (hj ⟨q, rfl⟩).elim

/-- A prescribed endpoint is the cusp or clear of all the holes. -/
theorem w₀_unit (t : S.Seed) {depth : ℕ} (j : Routes.Vertex (Option (S.J t)) (S.A t) depth)
    (hj : j ∉ Routes.moving (Option (S.J t)) (S.A t) depth) :
    S.w₀ t depth j = S.cusp t ∨ ∀ y ∈ (S.line t).holes, IsUnit (S.w₀ t depth j - y) := by
  cases j with
  | inl e =>
    cases e with
    | none => exact .inl rfl
    | some j => exact .inr (S.aux_clear t j)
  | inr q => exact (hj ⟨q, rfl⟩).elim

/-- **The seed input on `B` at `ε`.** Lines, cusps, lifts and routes are those of the
link; only the boxes depend on `ε`. -/
def input {ε : ℝ} (depth : S.Seed → ℕ)
    (boxes : ∀ t, PathBoxes (S.routes t).path (S.routes t).patches ε (depth t + 2)) :
    SeedInput B ε where
  Seed := S.Seed
  E t := Option (S.J t)
  A := S.A
  Qh t := (S.line t).holes
  routes := S.routes
  depth := depth
  boxes := boxes
  line := S.line
  cusp := S.cusp
  w₀ t := S.w₀ t (depth t)
  clear t := Paths.fixedClear_of_units _ _ _ _ (S.cusp_mem t) (S.w₀_fixed t (boxes t))
    (S.w₀_unit t)
  fixed t x j hj := S.w₀_fixed t (boxes t) x j hj
  T := S.T
  lift := S.lift
  spec := S.spec
  etale := S.etale
  spec_lift := S.spec_lift
  Q := S.Q
  c₀ := S.lifted
  hole := S.hole
  central := S.central
  cusp_eq := S.cusp_eq

/-- **Source of the seed data.** For every `ε > 0` the link gives a seed input on `B`
with the same seeds, lines, cusps, lifts and routes, together with the occurrences and
the frames on the original halls. -/
theorem exists_input {ε : ℝ} (hε : 0 < ε) :
    ∃ I : SeedInput B ε, I.Seed = S.Seed ∧ I.line ≍ S.line ∧ I.T ≍ S.T := by
  obtain ⟨depth, ⟨boxes⟩⟩ := S.exists_boxes hε
  exact ⟨S.input depth boxes, rfl, HEq.rfl, HEq.rfl⟩

end SeedSpread

end
end SectionConjecture.LogBound.TorusSelection.Coverage
