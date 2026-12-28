import SectionConjecture.LogBound.TorusCharts.SeedPaths
import SectionConjecture.LogBound.MarkedCharts.SeedFamily
import SectionConjecture.LogBound.TraceCharts.SeedLine

/-!
# The lines of all the moving seeds over one translated cover

Trmark 153–209 and M 4880–4888. The path data of all the seeds are imposed together
(`Centre.Paths.jointPaths`), with only the edges and puncture pairs within each seed, and
translated once: `r : (Centre.Paths.jointPaths D).OnCover s z σ`. Each seed `t` has its own line
`line t : SeedLine (r.atSeed t) …` over the restricted cover. The restriction keeps the same
`P`, hence the same `P.Cover` and `fromSpread` (`Centre.Paths.OnCover.atSeed_P`). So the
central bases of all the seeds land in the one ring `r.P.Cover B.ring` (`SeedLines.coverBase`),
over which the sheets of all the seeds are tensored. The frames of the seeds form a
`SeedFamily` over the halls of their own lines (`SeedLines.Frames`).
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors Polynomial

variable {k : Type} [Field k] [CharZero k] {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} {Seed : Type} {J I H : Seed → Type}
  {D : ∀ t, B.Paths (J t) (I t) (H t)}
  {σ : k →+* ℂ} {O : OriginChart G} {s : V.family.Normalized O}
  {ι : Type} {z : ι → O.R}

/-- The lines of the seeds, each over the restriction of one translated cover of the joint
path data, with its own étale neighbourhood, punctures and cusp. -/
structure SeedLines (r : (Centre.Paths.jointPaths D).OnCover s z σ) where
  T : Seed → Type
  [ring : ∀ t, CommRing (T t)]
  [domain : ∀ t, IsDomain (T t)]
  p : ∀ t, B.ring[X] →+* T t
  q : ∀ t, T t →+* B.ring
  P : Seed → PuncturedLineData B.ring
  Q : ∀ t, PuncturedLineData (T t)
  c₀ : ∀ t, T t
  line : ∀ t, SeedLine (r.atSeed t) (p t) (q t) (P t) (Q t) (c₀ t)

attribute [instance] SeedLines.ring SeedLines.domain

namespace SeedLines

variable {r : (Centre.Paths.jointPaths D).OnCover s z σ} (L : SeedLines r)

/-- The central base of a seed, as a map into the translated cover shared by all seeds. -/
def coverBase (t : Seed) : (L.line t).M.D.R →+* r.P.Cover B.ring := (L.line t).coverBase

theorem coverBase_eq (t : Seed) : L.coverBase t = (L.line t).coverBase := rfl

variable [IsAlgClosed k]

/-- The frames of the seeds on the halls of their own lines, and the seed of each occurrence. -/
abbrev Frames (Λ : Type) := SeedFamily (fun t => (L.line t).cage.W) Λ

end SeedLines
end SectionConjecture.LogBound.TraceCharts
