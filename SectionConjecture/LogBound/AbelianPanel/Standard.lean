import SectionConjecture.LogBound.AbelianPanel.AdaptedLie
import SectionConjecture.LogBound.AbelianPanel.Matching
import SectionConjecture.LogBound.AbelianPanel.Moderate

/-!
# The abelian panel in the two adapted frames

Use the same logarithm for the Betti marking and the growth bound. The
projection to the abelian variety determines both the Hodge grades and
the absolute de Rham frame before any level cover is chosen.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems GeometricFamilies FlagInterpolation
open AGp Cell Module Matrix
open OAI.AlgebraicGeometry.ZilberPink

namespace SectionConjecture.LogBound.AbelianPanel

variable {H : Hall} {G : AGp (Sp H.E)} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The boundary, the absolute frame and the period row are retained
along with the standard filtration equalities used by the seed bridge. -/
structure Standard (E : G.VecExt) (Z : E.total.pt (Sp.pt (algebraMap H.E H.A)))
    (a : Basis ι ℚ ((single G.alg).HB (base H) ℚ 1))
    (L : C(H.Mark, E.total.Lie (base H))) where
  b : Basis ι H.E E.total.ratLie
  d : Basis ι H.E ((single G.alg).HN 1)
  match_d : ∀ j, (single G.alg).fromN 1 (d j) = E.deRham (b.coord j)
  F : Framed (E.p.pt _ Z) a d
  Ω : GL ι ℂ
  absolute : FitsPeriod (base H) a d Ω
  row : ∀ v, (F.P.P v).val = Matrix.fromBlocks 1
    (Matrix.of fun _ j => (extendBasis (base H) b).repr (L v) j) 0 Ω.val
  regular : Coefficients.Moderate F.P.P
  support : Set ι
  weight : ∀ v p, (F.P.fiber v).W p = std (-relativeWeight) (-p)
  filtration : ∀ v, (F.P.fiber v).F = push (F.P.P v).val (std (relativeGrade support))
  floor : ∀ v, (F.P.fiber v).F 0 = ⊤

/-- Construct the adapted abelian panel from the abelian variety,
universal vector extension, section, Betti basis and continuous logarithm. -/
theorem standard (E : G.VecExt) (Z : E.total.pt (Sp.pt (algebraMap H.E H.A)))
    (h : G.AbVar) (hu : E.Universal)
    (a : Basis ι ℚ ((single G.alg).HB (base H) ℚ 1))
    (L : C(H.Mark, E.total.Lie (base H)))
    (hL : ∀ v, E.total.exp (base H) (L v) = atMark E.total Z v) :
    Nonempty (Standard E Z a L) := by
  obtain ⟨b, I, hb⟩ := adapted_lie E (matching_rank E h hu a)
  obtain ⟨d, hd⟩ := exists_matching_d E h hu b
  obtain ⟨F, Ω, ho, hr, hw, hf⟩ := calibrated_periods E Z h hu a d b hd L hL
  have hp : Coefficients.Moderate F.P.P := moderate E Z h L hL (extendBasis (base H) b) Ω F.P.P hr
  obtain ⟨weight, filtration, floor⟩ := standard_shapes F.P I hw (by
    intro v p x
    rw [hf, hb (fun j => x (.inr j))])
  exact ⟨b, d, hd, F, Ω, ho, hr, hp, I, weight, filtration, floor⟩

end SectionConjecture.LogBound.AbelianPanel
