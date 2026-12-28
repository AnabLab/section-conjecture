import SectionConjecture.LogBound.TorusSelection.SeedRealization
import SectionConjecture.LogBound.TorusCharts.AuxiliaryRoutes
import SectionConjecture.LogBound.TorusCharts.AuxiliaryGeneration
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
* (D3) its original cage over its own hall, the frames of its integral system on the
  total space of the cage, and the base map to `T` (`SeedSystems`, #4476).

The link from the diagram to these data on `B` is kept explicit (`SeedSpread`): there is
no map from an abstract plan to a centre, since it needs the actual étale bases and
retractions, the boundary coordinates and the joint shrink. The line `P` alone does not
determine `Q` or a pass, so the lifts are part of the link. Each occurrence reads a seed
through `kind`, as in `SeedFamily` (#4383), and several occurrences may read one seed. Nothing
identifies the seeds of occurrences whose requests or systems merely agree: different passes,
slopes or charts can occur, and the occurrences keep their own addresses.

From the link, everything else in `SeedInput B ε` is derived here, for every `ε > 0`:
the routes are those of the given paths (`LineData.Paths.routes`, with (R1)–(R3)), the
boxes are a subdivision at `ε` (`PathBoxes.exists_boxes`), the fixed sections are the
cusp and the auxiliary sections, and `FixedClear` holds by `fixedClear_of_units`. Only
the boxes depend on `ε`.

The bare record `SeedSpread` is a container: it allows empty path sets, frames unrelated
to the lines and an arbitrary `kind`. The auxiliary paths enter as a conditional input,
the separate named structure `SeedSpread.Actual` on the same `S`: two holes, one small
working parameter `0 < c < c' < 1` with a smooth punctured disc at every lift
([M] 7145–7148), for each auxiliary section the local system on a cover of the punctured
lines with spanning sections, and (R4) on the given paths with a full-rank ordered
selection at every lift for each auxiliary section (the literal basis slots;
[M] 7148–7151). For the paired system of a generating line there is one auxiliary section,
read in both directions (`GeneratingLine.Diagonal.bell`); both selections are kept.

## Scope

Not proved or assumed here, and still required (#3672, comment 8135672668):
* the comparison of the seeds with the requests of the plan (the occurrence assignment
  and the agreement of each request with the system of its seed);
* the realization of the sections of the marked covers by the integral system of the seed
  on the punctured total space of its original line (through `Q.B`, not the base alone),
  with the auxiliary section, the cusp chart and the starting marking;
* for several auxiliary sections, the comparison of their vectors in one basis at the
  marked point;
* the centre `B` together with `S` from the ordinary diagram (the joint geometric source);
* the systems, maps, residue lattices and output quotients at `σ = 0` (trmark 194–196).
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
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds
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

/-- **The path-free data of the ordinary seeds spread to the centre `B`**: for each seed (an
underlying system of the diagram) its punctured line on `B.ring` with its cusp (D2), the actual
lifts of its line over its line chart (D1), and its original cage with frames (D3); the
occurrences `Λ` (for a live plan, `Σ c, (q c).Slot`) read their seed by `kind`. The auxiliary
sections and paths (D4) are added in `SeedSpread`. -/
structure SeedBase (B : Centre U N K L') (σ : k →+* ℂ) where
  /-- The underlying systems of the diagram. -/
  Seed : Type
  [finite : Finite Seed]
  /-- (D2) The punctured line of the seed at `σ = 0` and its cusp. -/
  line : Seed → PuncturedLineData B.ring
  cusp : Seed → B.ring
  cusp_mem : ∀ t, cusp t ∈ (line t).holes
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
  /-- (D3) The original cage of the seed over its own hall, the frames of its integral
  system on the total space of the cage, and the base map to the lift ring, as in
  `SeedSystems`: the cage goes to the moving line (`line_eq`), its auxiliary section
  specializes to that of the line (`aux_eq`), and the constants are those of `k` under `σ`
  (`const`). The comparison of the frames with the moving line on the punctured total
  space (through `Q.B`) is not part of this record. -/
  J₀ : Seed → Hall
  C₀ : ∀ t, Cage (J₀ t)
  frames : ∀ t, SeedFrames (C₀ t).W
  ψ : ∀ t, (J₀ t).A →+* T t
  line_eq : ∀ t, (C₀ t).map (ψ t) = Q t
  aux_eq : ∀ t, spec t (Q t).aux = (line t).aux
  const : ∀ t, ∀ x : (J₀ t).E, ∃ a : k, σ a = x ∧
    ψ t (algebraMap (J₀ t).E (J₀ t).A x) =
      lift t (Polynomial.C (B.spreadChart (MvPolynomial.C a)))
  /-- The occurrences, each reading the seed of its underlying system. -/
  Λ : Type
  [finΛ : Finite Λ]
  kind : Λ → Seed

/-- **The ordinary seeds spread to the centre `B`** (the explicit link): the path-free data
(`SeedBase`) with, for each seed, its auxiliary sections and actual paths at the working
parameter (D4). -/
structure SeedSpread (B : Centre U N K L') (σ : k →+* ℂ) extends SeedBase B σ where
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

attribute [instance] SeedBase.finite SeedBase.ring SeedBase.domain SeedBase.finΛ
  SeedSpread.finJ SeedSpread.finA

namespace SeedBase

variable {B : Centre U N K L'} {σ : k →+* ℂ}

/-- **The path data on given path-free seed data** (D4): auxiliary sections and actual paths
at the working parameter, as in `SeedSpread`. -/
structure Paths (Sb : SeedBase B σ) where
  J : Sb.Seed → Type
  [finJ : ∀ t, Finite (J t)]
  aux : ∀ t, J t → B.ring
  aux_clear : ∀ t j, ∀ y ∈ (Sb.line t).holes, IsUnit (aux t j - y)
  A : Sb.Seed → Type
  [finA : ∀ t, Finite (A t)]
  target : ∀ t, A t → J t
  param : Sb.Seed → ℂ
  paths : ∀ t, (LineData.ofLine (Sb.line t) (Sb.cusp t) (Sb.cusp_mem t) (aux t)
    (aux_clear t)).Paths σ (param t) (target t)

/-- The seed data with the given paths; its path-free data are `Sb` by definition. -/
def complete (Sb : SeedBase B σ) (P : Sb.Paths) : SeedSpread B σ where
  toSeedBase := Sb
  J := P.J
  finJ := P.finJ
  aux := P.aux
  aux_clear := P.aux_clear
  A := P.A
  finA := P.finA
  target := P.target
  param := P.param
  paths := P.paths

end SeedBase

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

/-- **The systems of the seeds** on the seed input at `ε`: the original cages, their frames
and the base maps of `S` (logbound-helper-2's `SeedSystems`, #4476). -/
def systems {ε : ℝ} (depth : S.Seed → ℕ)
    (boxes : ∀ t, PathBoxes (S.routes t).path (S.routes t).patches ε (depth t + 2)) :
    SeedSystems (S.input depth boxes) σ where
  J₀ := S.J₀
  C₀ := S.C₀
  frames := S.frames
  ψ := S.ψ
  line_eq := S.line_eq
  aux_eq := S.aux_eq
  const := S.const

/-- **The projection to a seed input.** For every `ε > 0` there is a seed input on `B`
with the seeds, lines and lift rings of `S`. Only these three are exposed here; the
other choices (cusps, lifts, routes, fixed sections) are those of `S.input depth boxes`,
which consumers should use with `S` in scope. -/
theorem exists_input {ε : ℝ} (hε : 0 < ε) :
    ∃ I : SeedInput B ε, I.Seed = S.Seed ∧ I.line ≍ S.line ∧ I.T ≍ S.T := by
  obtain ⟨depth, ⟨boxes⟩⟩ := S.exists_boxes hε
  exact ⟨S.input depth boxes, rfl, HEq.rfl, HEq.rfl⟩

section Actual

variable [TopologicalSpace B.Fibre]

/-- **The compatibility of the link with the actual diagram** (trmark 163–186,
[M] 7143–7151). The working parameter and the radius of the smooth punctured disc about
the cusp are common to all seeds and lifts. For each auxiliary section the local system of
the seed lives on a cover of the punctured lines, marked over the moving base point in the
cusp chart, with integral sections indexed by the rank of the seed's integral system that
span the rational fibre. Along the given paths (finitely many names per seed, the same at
every lift), for each auxiliary section, a full-rank ordered selection of its paths at every
lift generates a subgroup of finite index: (R4) with the literal basis slots. Each
auxiliary section spans on its own; one basis for several auxiliary sections at the marked
point is not included. That the sections are those of the integral system of `S.frames t`
on the punctured total space of the original line is a further obligation (see the
module docstring). -/
structure Actual where
  /-- (R3) Every line has at least two holes. -/
  two : ∀ t, ∃ q q' : (S.line t).holes, q ≠ q'
  /-- The working parameter `c` and the radius `c'` of the smooth punctured disc. -/
  work : ℝ
  radius : ℝ
  work_pos : 0 < work
  work_lt : work < radius
  radius_lt : radius < 1
  param_eq : ∀ t, S.param t = work
  /-- Adding `w` to the cusp gives a point of the punctured line for `0 < |w| ≤ c'`. -/
  smooth : ∀ t (x : B.Fibre) (w : ℂ), w ≠ 0 → ‖w‖ ≤ radius →
    σ (x (S.cusp t)) + w ∈ (S.lineData t).line σ x
  /-- The cover of the punctured lines for each auxiliary section, with its sections. -/
  P : ∀ t, S.J t → MarkedLines B.Fibre
  gen : ∀ t j, Bell (P t j) (S.frames t).I
  lines : ∀ t j x, ((P t j).U x : Set ℂ) = (S.lineData t).line σ x
  aux_eq : ∀ t j x, (P t j).aux x = σ (x (S.aux t j))
  spans : ∀ t j, (gen t j).Spans
  /-- The marked points over the moving base point, in the cusp chart. -/
  y₀ : ∀ t j, B.Fibre → (P t j).Y
  marked : ∀ t j x, (P t j).co (y₀ t j x) = (x, (S.lineData t).basePoint σ (S.param t) x)
  /-- The name of the section read along each path. -/
  name : ∀ t (a : S.A t), (gen t (S.target t a)).Name
  /-- The ordered selection of `card I` paths to each auxiliary section at each lift. -/
  slot : ∀ t, S.J t → B.Fibre → Fin (Fintype.card (S.frames t).I) → S.A t
  slot_target : ∀ t j x k, S.target t (slot t j x k) = j
  /-- (R4) on the selected paths. -/
  generates : ∀ t j x, (AddSubgroup.closure (Set.range fun k =>
    (gen t (S.target t (slot t j x k))).note (name t (slot t j x k))
      (liftEnd (P t (S.target t (slot t j x k))) (y₀ t (S.target t (slot t j x k)) x)
        ((S.paths t).γ x (slot t j x k))))).FiniteIndex

variable {S}

/-- The transport of the sections along a path of a seed, from the marked point. -/
def Actual.transport (h : S.Actual) (t : S.Seed) (x : B.Fibre) (a : S.A t)
    (γ : unitInterval → ℂ) : (S.frames t).I → ℤ :=
  (h.gen t (S.target t a)).note (h.name t a)
    (liftEnd (h.P t (S.target t a)) (h.y₀ t (S.target t a) x) γ)

/-- (R4) for all the paths of a seed with at least one auxiliary section. -/
theorem Actual.generates_routes (h : S.Actual) (t : S.Seed) (j : S.J t) :
    LineData.Generates (h.transport t) (S.routes t).path := by
  intro x
  have : (AddSubgroup.closure (Set.range fun k =>
      h.transport t x (h.slot t j x k) ((S.paths t).γ x (h.slot t j x k)))).FiniteIndex :=
    h.generates t j x
  exact AddSubgroup.finiteIndex_of_le (H := AddSubgroup.closure (Set.range fun k =>
      h.transport t x (h.slot t j x k) ((S.paths t).γ x (h.slot t j x k))))
    (AddSubgroup.closure_mono (Set.range_subset_iff.2 fun k => ⟨h.slot t j x k, rfl⟩))

/-- (R1)–(R3) for the routes of a seed. -/
def Actual.auxiliary (h : S.Actual) (t : S.Seed) : (S.routes t).Auxiliary σ :=
  S.auxiliary t (h.two t)

/-- The moving base point lies on the punctured line at every lift. -/
theorem Actual.base_mem (h : S.Actual) (t : S.Seed) (x : B.Fibre) :
    (S.lineData t).basePoint σ (S.param t) x ∈ (S.lineData t).line σ x := by
  have hw : (h.work : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h.work_pos.ne'
  have hn : ‖(h.work : ℂ)‖ ≤ h.radius := by
    rw [Complex.norm_real, Real.norm_of_nonneg h.work_pos.le]
    exact h.work_lt.le
  rw [h.param_eq t]
  exact h.smooth t x _ hw hn

end Actual

end SeedSpread

end
end SectionConjecture.LogBound.TorusSelection.Coverage
