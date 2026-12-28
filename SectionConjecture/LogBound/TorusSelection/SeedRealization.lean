import SectionConjecture.LogBound.TorusSelection.SeedPrefix
import SectionConjecture.LogBound.TraceCharts.SeedLines

/-!
# Realization of the seed lines on the translated cover

Doubt 13 (#3672), the hypothesis `good r` of `SeedChart`. Trmark 186–209,
[M] 6264–6275. Each seed of the ordinary diagram carries its integral system on
the total space of an original cage `C₀ t` over its own hall `J₀ t`. The base of
the cage reaches the line chart of the seed by `ψ t : (J₀ t).A →+* T t`, which
carries the holes, the auxiliary section and the cusp of `C₀ t` to those of the
moving line `Q t`; the line coordinate is kept. On the one translated cover `r`
the line of every seed is descended to a finite model (`TraceCharts.SeedLine`),
the base map descends to a morphism of halls `f t`, the descended line is the
pullback of the original cage along `f t`, and the induced morphism of total
spaces is lifted to a pass. The systems pulled along these passes, with frames
chosen anew for the same pullback, are the frames of the seeds on their lines
(`SeedFamily.ofPasses`), the same for all occurrences. The comparison at a cusp
vertex is separate.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusSelection.Coverage

open SAV AV Vertical TorusCharts TorusCharts.Centre
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open TorusLevels OAI.NumberTheory.Transcendence.Groups JointPlan.Centres
open TraceCharts MarkedCharts
open scoped Polynomial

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
  {B : Centre U N K L'} {ε : ℝ}

/-- **The systems of the seeds in their original halls** (ordinary diagram, trmark 189–208).
The integral system of a seed lives on the total space of its cage `C₀ t` over its own hall
`J₀ t` (`frames t`). The base map `ψ t` carries the cage to the moving line of the seed over its
line chart (holes and auxiliary section, `line_eq`; the line coordinate is kept), and the
constants of `J₀ t` to the constants of `k` under `σ` (`const`). The auxiliary section of the
moving line specializes to that of the line (`aux_eq`). The cusp of `C₀ t` is a hole above
`S.c₀ t`; its comparison is separate. -/
structure SeedSystems (S : SeedInput B ε) (σ : k →+* ℂ) where
  J₀ : S.Seed → Hall
  C₀ : ∀ t, Cage (J₀ t)
  frames : ∀ t, SeedFrames (C₀ t).W
  ψ : ∀ t, (J₀ t).A →+* S.T t
  line_eq : ∀ t, (C₀ t).map (ψ t) = S.Q t
  aux_eq : ∀ t, S.spec t (S.Q t).aux = (S.line t).aux
  const : ∀ t, ∀ x : (J₀ t).E, ∃ a : k, σ a = x ∧
    ψ t (algebraMap (J₀ t).E (J₀ t).A x) =
      S.lift t (Polynomial.C (B.spreadChart (MvPolynomial.C a)))

variable {S : SeedInput B ε} {σ : k →+* ℂ}

/-- **The realization on one translated cover** ([M] 6264–6275). For every seed: the descended
line with the given lifts (`line`); a morphism of halls `base t` from its hall to the original
hall through which `ψ t` factors (`base_eq`); the descended line is the pullback of the original
cage (`cage_eq`); and one pass `pass t` from the total space of the descended line to that of the
original cage, over `base t` and keeping the line coordinate (`pass_base`, `pass_w`), i.e. the
pass lifts `Cage.pullHom`. The pass is kept with its lift, hence with its starting mark. -/
structure SeedSystems.Realization (Y : SeedSystems S σ)
    (r : S.joint.OnCover l.sectionAtZero (fun g : e.Y => g.val) σ) where
  line : ∀ t, SeedLine (r.atSeed t) (S.lift t) (S.spec t) (S.line t) (S.Q t) (S.c₀ t)
  base : ∀ t, Hom (line t).hall (Y.J₀ t)
  base_eq : ∀ t, (line t).M.D.incl.comp (base t).ψ = Y.ψ t
  cage_eq : ∀ t, (line t).cage = (Y.C₀ t).pull (base t)
  pass : ∀ t, Pass (line t).cage.W (Y.C₀ t).W
  pass_base : ∀ t, (Y.C₀ t).baseHom.comp (pass t).toHom = (base t).comp (line t).cage.baseHom
  pass_w : ∀ t, (pass t).ψ (Y.C₀ t).w = (line t).cage.w

namespace SeedSystems.Realization

variable {Y : SeedSystems S σ} {r : S.joint.OnCover l.sectionAtZero (fun g : e.Y => g.val) σ}
  (R : Y.Realization r)

/-- The descended lines of all the seeds over the one cover `r`. -/
def lines : SeedLines r := ⟨S.T, S.lift, S.spec, S.line, S.Q, S.c₀, R.line⟩

/-- The frames of the seeds on the halls of their lines: the systems pulled along the passes,
with frames chosen anew for the same pullback (`SeedFrames.pull`). -/
def frames (t : S.Seed) : SeedFrames (R.lines.line t).cage.W := (Y.frames t).pull (R.pass t)

omit [Algebra.IsAlgebraic ℚ k] in
/-- The frame comparison: the system on the line is the pullback of the original system along
the pass, and its frames are frame torsors of this pullback. -/
theorem frames_system (t : S.Seed) :
    (R.frames t).system = (Y.frames t).system.pull (R.pass t) := rfl

/-- The seeds on their lines, one occurrence for each seed (`SeedFamily.ofPasses`). -/
def family : R.lines.Frames S.Seed := SeedFamily.ofPasses Y.frames R.pass id

end SeedSystems.Realization

/-- **The seed lines are realized on every translated cover.** Descend each line with
`exists_lineModel_over`, with the field of `J₀ t` inside the field of the model and the images
under `ψ t` of finitely many generators of `(J₀ t).A` in the finite list of the model; then
`ψ t` factors through the descended base, the descended line is the pullback by injectivity, and
`Hom.through` lifts `Cage.pullHom`. -/
theorem SeedSystems.exists_realization (Y : SeedSystems S σ)
    (r : S.joint.OnCover l.sectionAtZero (fun g : e.Y => g.val) σ)
    (hl : ∀ t, (r.atSeed t).Listed (S.line t) (S.cusp t)) (hB : Nonempty B.Fibre) :
    Nonempty (Y.Realization r) := by
  sorry

end
end SectionConjecture.LogBound.TorusSelection.Coverage
