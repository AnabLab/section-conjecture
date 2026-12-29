import SectionConjecture.LogBound.AbelianPanel.Calibration
import SectionConjecture.LogBound.AbelianPanel.Invariant
import SectionConjecture.LogBound.AbelianPanel.Transport

/-!
# Choosing the relative de Rham lifts using the vector extension

Pull back the two marked sections to the chosen lift of the moving point.
On the vector extension the absolute de Rham classes are represented by
invariant forms. Their canonical relative classes fix the boundary ambiguity
of the lifts on the abelian variety.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Cell Module
open OAI.NumberTheory.Transcendence.PeriodBounds MarkedSystems

namespace SectionConjecture.LogBound.AbelianPanel

variable {H : Hall} {G : AGp (Sp H.E)} (E : G.VecExt)

attribute [local irreducible] DiffSpace.derived LogFam.space LogFam.Map.space LogFam.spaceScalar

private lemma pull_fromN {K : Type} [Field K] {X Y : Cell (SchFT K)}
    (f : X ⟶ Y) (v : Y.HN 1) :
    X.fromN 1 (pullN 1 f v) = pullD 1 f (Y.fromN 1 v) :=
  (pullD_fromN (i := 1) f v).symm

/-- Identify the pullback already in naive de Rham cohomology. -/
lemma extension_pull (h : G.AbVar) (ℓ : Dual H.E E.total.ratLie)
    (v : (single G.alg).HN 1) (hv : (single G.alg).fromN 1 v = E.deRham ℓ) :
    pullN 1 (singleMap E.p.alg) v = invariantN ℓ := by
  have := AGp.ExpTheory.assembled
  have := AGp.GeometryTheory.assembled
  have := Geo.Comparison.assembled
  apply (fromN_bijective (single E.total.alg) (algebraMap H.E ℂ)
    (fun _ => (E.good h.toGood).smooth) 1).1
  rw [pull_fromN, hv, fromN_invariantN]
  exact E.pullD_deRham (algebraMap H.E ℂ) h.toGood ℓ

variable (Z : E.total.pt (Sp.pt (algebraMap H.E H.A)))

/-- Projection of the two-section cell of the vector extension. -/
def extensionMap : relative Z ⟶ relative (E.p.pt _ Z) :=
  onSections (section_zero E.p) (section_map E.p Z)

/-- The de Rham coordinate lifts on the abelian variety can be chosen to
give exactly the relative invariant forms on the vector extension. -/
theorem extension_frame (h : G.AbVar) {ι : Type} [Fintype ι] [DecidableEq ι]
    (a : Basis ι ℚ ((single G.alg).HB (base H) ℚ 1))
    (d : Basis ι H.E ((single G.alg).HN 1)) (ℓ : ι → Dual H.E E.total.ratLie)
    (hd : ∀ j, (single G.alg).fromN 1 (d j) = E.deRham (ℓ j)) :
    ∃ F : Framed (E.p.pt _ Z) a d,
      ∀ j, pullN 1 (extensionMap E Z) (F.c (.inr j)) = relativeInvariant (ℓ j) Z := by
  apply calibrated h a d (section_zero E.p) (section_map E.p Z)
    (fun j => relativeInvariant (ℓ j) Z)
  intro j
  rw [restrict_relativeInvariant, pull_absolute, extension_pull E h _ _ (hd j)]

end SectionConjecture.LogBound.AbelianPanel
