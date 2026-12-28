import SectionConjecture.LogBound.TorusSelection.GatePrefix
import SectionConjecture.LogBound.TorusCharts.SeedPaths
import SectionConjecture.LogBound.TorusCharts.SubdividedPaths
import SectionConjecture.LogBound.TorusCharts.SeparatedCentre

/-!
# The prefix of `gate_lists`, one line per seed

Doubt 13 (#3672), Prefix steps 1–3. Trmark 153–209, [M] 4880–4888 and 6264–6275.
The finite seed family comes from the ordinary generation diagram, with
independent lines. Each seed brings its punctured line on the ring of the
centre, its named cusp, its routes subdivided in boxes, the literal fixed
sections of its endpoints, and the actual lifts `Q`, `c₀`, `p`, `q` of its line
over the line chart. The prefix translates the finite family of all seeds once
(`Centre.Paths.translate_seeds`), before any stage: every seed keeps its
restriction with the same pullback, its fixed sections and the holes of its own
line, and one slack works for the routes of all seeds (`SeedInput.Translated`).
The realization of the lines on that cover (matched lines with the given lifts,
passes and frame comparison) is a named hypothesis `good r` on the same cover.
The register of every stage is the register of that one cover
(`RegisterAt.onCover`), so the chart keeps the cover uniform in the stage.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusCharts.Centre.Paths

open SAV AV Vertical OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems

variable {k : Type} [Field k] {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L] {B : Centre U N K L}
  {J I H : Type} {D₀ : B.Paths J I H} {O : OriginChart G} {s : V.family.Normalized O}
  {ι : Type} {z : ι → O.R} {σ : k →+* ℂ}

/-- Forget the puncture tests of an installed line. The vertices, the
pullback and its presentation are unchanged. -/
def OnCover.dropLine {P : PuncturedLineData B.ring} {c : B.ring} {w₀ : J → B.ring}
    {hc : D₀.FixedClear P c w₀} (C : (D₀.withLine P c w₀ hc).OnCover s z σ) :
    D₀.OnCover s z σ where
  w := C.w
  P := C.P
  presentation := C.presentation
  endpoint := C.endpoint
  interior := C.interior
  edge := C.edge
  puncture h := C.puncture (.inl h)

end SectionConjecture.LogBound.TorusCharts.Centre.Paths

namespace SectionConjecture.LogBound.TorusCharts.Centre.Routes

open SAV AV Vertical OAI.NumberTheory.Transcendence

variable {k : Type} [Field k] {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L] {B : Centre U N K L}
  {E A Q : Type} {d : B.Routes E A Q} {m : ℕ} {ε : ℝ}
  {b : PathBoxes d.path d.patches ε (m + 2)} {O : OriginChart G}
  {s : V.family.Normalized O} {ι : Type} {z : ι → O.R} {σ : k →+* ℂ}

/-- A smaller slack is easier to follow. -/
theorem Follows.mono {R : (d.diagram b).OnCover s z σ} {δ δ' : ℝ} (h : d.Follows b R δ)
    (hle : δ' ≤ δ) : d.Follows b R δ' := by
  intro x a
  refine ⟨(h x a).1, fun i => ?_⟩
  obtain ⟨W, hW, hmap, h₁, h₂⟩ := (h x a).2 i
  exact ⟨W, hW, hmap, (Metric.closedBall_subset_closedBall (by linarith)).trans h₁,
    (Metric.closedBall_subset_closedBall (by linarith)).trans h₂⟩

end SectionConjecture.LogBound.TorusCharts.Centre.Routes

namespace SectionConjecture.LogBound.TorusSelection.Coverage

open SAV AV Vertical TorusCharts TorusCharts.Centre
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open TorusLevels OAI.NumberTheory.Transcendence.Groups JointPlan.Centres
open scoped Polynomial
open Filter Topology Set

attribute [local instance] Counterexample.Coordinates.completedAlgebra

noncomputable section

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Algebra.IsAlgebraic ℚ k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {X : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {c₀ : Counterexample G X m y} {c : c₀.Coordinates} {o : c₀.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {l : o.Charts f.π.toProjector}
  {U : ScalarOpen l.φ.W.family} {e : Setup l}
  {N : ℕ} {K L' : Type} [Field K] [Field L']
  [Algebra (MvPolynomial (Fin f.π.a) U.C.R) K] [Algebra K L']

/-- **The seeds of the prefix, on a given centre** ([M] 6264–6275). Each seed
has its own punctured line on `B.ring` at `σ = 0` with a named cusp, its routes
subdivided in boxes of size `ε`, the literal fixed sections of its endpoints, and
the actual lifts of its line over the line chart `T`. Nothing is shared between
seeds except the centre. -/
structure SeedInput (B : Centre U N K L') (ε : ℝ) where
  /-- The seeds of the ordinary generation diagram. -/
  Seed : Type
  [finite : Finite Seed]
  /-- Endpoint names, paths and punctures of the routes of a seed. -/
  E : Seed → Type
  A : Seed → Type
  Qh : Seed → Type
  [finE : ∀ t, Finite (E t)]
  [finA : ∀ t, Finite (A t)]
  [finQ : ∀ t, Finite (Qh t)]
  routes : ∀ t, B.Routes (E t) (A t) (Qh t)
  depth : Seed → ℕ
  boxes : ∀ t, PathBoxes (routes t).path (routes t).patches ε (depth t + 2)
  /-- The punctured line of the seed on the ring of the centre, and its cusp. -/
  line : Seed → PuncturedLineData B.ring
  cusp : Seed → B.ring
  /-- The literal fixed sections at the endpoints. -/
  w₀ : ∀ t, Routes.Vertex (E t) (A t) (depth t) → B.ring
  clear : ∀ t, ((routes t).diagram (boxes t)).FixedClear (line t) (cusp t) (w₀ t)
  fixed : ∀ t, ∀ x : B.Fibre, ∀ j ∉ ((routes t).diagram (boxes t)).move,
    x (w₀ t j) = ((routes t).diagram (boxes t)).fixed x j
  /-- The actual lifts of the line over its line chart. -/
  T : Seed → Type
  [ring : ∀ t, CommRing (T t)]
  [domain : ∀ t, IsDomain (T t)]
  lift : ∀ t, B.ring[X] →+* T t
  spec : ∀ t, T t →+* B.ring
  etale : ∀ t, (lift t).Etale
  spec_lift : ∀ t, (spec t).comp (lift t) = Polynomial.evalRingHom 0
  Q : ∀ t, PuncturedLineData (T t)
  c₀ : ∀ t, T t
  hole : ∀ t, c₀ t ∈ (Q t).holes
  central : ∀ t, spec t '' ((Q t).holes : Set (T t)) = (line t).holes
  cusp_eq : ∀ t, spec t (c₀ t) = cusp t

attribute [instance] SeedInput.finite SeedInput.finE SeedInput.finA SeedInput.finQ
  SeedInput.ring SeedInput.domain

variable {B : Centre U N K L'} {ε : ℝ}

/-- The joint diagram of all seeds, each with the punctures of its own line. -/
abbrev SeedInput.joint (S : SeedInput B ε) :=
  Paths.jointPaths (Paths.seedTests (fun t => (S.routes t).diagram (S.boxes t))
    S.line S.cusp S.w₀ S.clear)

/-- **The translation of all seeds, before any stage.** One cover of the joint
diagram: every seed keeps its literal fixed sections and lists the holes of its
own line; one slack `δ` works for the routes of all seeds; and the separated
coordinate `i` stays a unit different from `1` at the origin. -/
def SeedInput.Translated (S : SeedInput B ε) (σ : k →+* ℂ)
    (i : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim))
    (r : S.joint.OnCover l.sectionAtZero (fun g : e.Y => g.val) σ) : Prop :=
  (∀ t, ∀ j ∉ ((S.routes t).diagram (S.boxes t)).move, (r.atSeed t).w j = S.w₀ t j) ∧
  (∀ t, (r.atSeed t).Listed (S.line t) (S.cusp t)) ∧
  (∃ δ > 0, ∀ t, (S.routes t).Follows (S.boxes t) (r.atSeed t).dropLine δ) ∧
  IsUnit ((r.P.values.coord i).val - 1) ∧ r.P.values.atOrigin i ≠ 1

omit [Algebra.IsAlgebraic ℚ k] in
/-- **Geometric translation step.** On a centre whose chart coordinate `i`
is separated, the seeds are translated once (`Paths.translate_seeds`). -/
theorem SeedInput.exists_translated (S : SeedInput B ε) (σ : k →+* ℂ)
    (i : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim))
    (hi : IsUnit ((B.chart.y i).val - 1)) :
    ∃ r : S.joint.OnCover l.sectionAtZero (fun g : e.Y => g.val) σ, S.Translated σ i r := by
  classical
  obtain ⟨r, b₀, -, -, h⟩ := Paths.translate_seeds
    (fun t => (S.routes t).diagram (S.boxes t)) S.line S.cusp S.w₀ S.clear σ
    l.sectionAtZero (fun g : e.Y => g.val) e.gen S.fixed
  have follows (t : S.Seed) : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      (S.routes t).Follows (S.boxes t) (r.atSeed t).dropLine δ := by
    obtain ⟨δ, hδ, hf⟩ := (S.routes t).uniform (S.boxes t) (s := l.sectionAtZero)
      (z := fun g : e.Y => g.val) (σ := σ)
    filter_upwards [Ioo_mem_nhdsGT hδ] with δ' hδ'
    exact (hf _).mono hδ'.2.le
  obtain ⟨δ, hδ, hpos⟩ :=
    ((Filter.eventually_all.mpr follows).and self_mem_nhdsWithin).exists
  exact ⟨r, fun t => (h t).1, fun t => (h t).2.1, ⟨δ, hpos, hδ⟩, B.translated_unit r.P hi,
    B.translated_ne_one r.P hi _ (isUnit_iff_ne_zero.mpr r.P.values.regular)⟩

/-- **The prefix chart on one translated cover.** The cover `r` is fixed
before all stages, and the same `r` carries the realization `good` (the matched
lines with their lifts, the passes and the frame comparison, supplied jointly).
The register of a stage is the one of `r` with the band of the stage, and the
separated coordinate is its anchor. -/
def SeedChart (S : SeedInput B ε) (σ : k →+* ℂ)
    (i : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim))
    (good : S.joint.OnCover l.sectionAtZero (fun g : e.Y => g.val) σ → Prop)
    (r : S.joint.OnCover l.sectionAtZero (fun g : e.Y => g.val) σ)
    (base : StageAt e → FI) (P : StageAt e → ℕ) (energy bound extra : StageAt e → ℝ)
    (a : StageAt e) (u : RegisterAt a) : Prop :=
  S.Translated σ i r ∧ good r ∧
    u = RegisterAt.onCover a r (base a) (P a) (energy a) (bound a) (extra a) ∧
    IsUnit ((u.V.coord (chartIndex.symm i)).val - 1) ∧ u.V.atOrigin (chartIndex.symm i) ≠ 1

omit [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k] in
/-- **Prefix of `gate_lists`, one line per seed.** A translated cover with
its realization gives the register of every stage on that same cover. -/
theorem seed_prefix (S : SeedInput B ε) (σ : k →+* ℂ)
    (i : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim))
    (good : S.joint.OnCover l.sectionAtZero (fun g : e.Y => g.val) σ → Prop)
    (r : S.joint.OnCover l.sectionAtZero (fun g : e.Y => g.val) σ)
    (hr : S.Translated σ i r) (hg : good r)
    (base : StageAt e → FI) (P : StageAt e → ℕ) (energy bound extra : StageAt e → ℝ) :
    Prefix (SeedChart S σ i good r base P energy bound extra) := fun a =>
  ⟨_, hr, hg, rfl, RegisterAt.onCover_anchor a r (base a) (P a) (energy a) (bound a) (extra a)
    i hr.2.2.2.1 hr.2.2.2.2⟩

end
end SectionConjecture.LogBound.TorusSelection.Coverage
