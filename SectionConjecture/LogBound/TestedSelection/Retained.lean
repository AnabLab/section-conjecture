import SectionConjecture.LogBound.TestedSelection.Receiver
import SectionConjecture.LogBound.TestedSelection.Filling
import SectionConjecture.LogBound.MarkedSelection.Retained

/-!
# The local systems on a retained schedule

Sections 17 and 23. The thinning maps and local price systems
are those of the joint experiment. The same template list
supplies the complex sequence.
-/

namespace SectionConjecture.LogBound.TestedSelection

noncomputable section

open SAV AV SmallDivision Counterexample.Coordinates.Prepared
open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open Filter Topology Flags JointPlan Realization RowAssembly.Lists ThermalSamples
open Schanuel.Presentation

attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}
  {B : Disk l.T ℂ_[p]} {t : ℕ}

variable [NumberField f.π.F] [Algebra f.π.F ℂ]
  {d : ℕ} {R : Roof qbar Set.univ}

local instance : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance : Digit := ⟨2, Nat.prime_two⟩

variable {a : RowAssembly.Lists r E D B t d R} {place : Reverse.Place p}
  {ha : r.Affine} {hc : a.Costs place} {z : Construction.Regime} {sel : ℕ → ℕ → ℕ → ℕ}
  (u : ((RowAssembly.Lists.design ha hc z).plan.experiments sel).s.Schedule)
  {q : Pair p R} (hs : (design ha hc z).plan.Selected sel)

/-- Strictly increasing retained days for the marked outcome. -/
theorem increasing (h : (design ha hc z).plan.Selected sel) (i : ℕ) :
    StrictMono (thin u i) := (h _ _ (u.valid (i + 2))).1

/-- The local system for the retained schedule, with no
further choice of valuation, price, or subsequence. -/
def localSystem (i : ℕ) (ν : Request (2 * f.π.a) d) (b₀ : (retained u i).params.Λ)
    (side : ℕ → Side) : PriceSystem ℕ :=
  charged (retained u i) (thin u i) (result u i) ν b₀ place (increasing u hs i) side

/-- The comparison applies to each charged level, for all
requests, on the same outcomes as the complex comparison. -/
theorem local_laws (h : Tested a q) (i : ℕ) (ν : Request (2 * f.π.a) d)
    (b₀ : (retained u i).params.Λ) (side : ℕ → Side) :
    FlagTests.Ceiling R (VolumeComparison.JointSampling.prime p) (localSystem u hs i ν b₀ side) ∧
      FlagTests.FlagTemplateLaws (localSystem u hs i ν b₀ side) :=
  charged_laws (retained u i) (thin u i) (result u i) ν b₀ place (increasing u hs i)
    side q (h _ _ _)

end
end SectionConjecture.LogBound.TestedSelection
