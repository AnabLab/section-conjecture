import SectionConjecture.LogBound.AbelianPanel.Extension
import SectionConjecture.LogBound.AbelianPanel.Fibre
import SectionConjecture.LogBound.AbelianPanel.Normalize
import SectionConjecture.LogBound.AbelianPanel.Reading

/-!
# Relative periods of the abelian generator

Choose an actual lift of the section to a universal vector extension.
Pullback to this extension fixes the de Rham lifts. A path with the chosen
logarithm fixes the initial Betti marking. In these common frames the top row
of the period matrix is given by the logarithm at every marking.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodBounds MarkedSystems GeometricFamilies
open Cell Geo AGp Module Matrix

namespace SectionConjecture.LogBound.AbelianPanel

variable {H : Hall} {G : AGp (Sp H.E)} (E : G.VecExt)
    (Z : E.total.pt (Sp.pt (algebraMap H.E H.A)))
    [ExpTheory] (v : H.Mark) (z : E.total.Lie (base H))
    (hz : E.total.exp (base H) z = atMark E.total Z v)

/-- Read relative cohomology on the auxiliary group, along the line to the chosen lift. -/
def logRead (R : Type) [CommRing R] :
    (relative (E.p.pt _ Z)).HB (H.seat (H.loc v)) R 1 →ₗ[R] R :=
  TwoMarks.reading (extensionMap E Z) (fieldAlong Z (H.eval v)) (logRoute v Z z hz) R

lemma logRead_unit :
    logRead E Z v z hz ℚ (boundaryB (sectionOf G 0) (sectionOf G (E.p.pt _ Z))
      (H.seat (H.loc v)) (unitB (H.seat (H.loc v)) ℚ 1)) = 1 := by
  change TwoMarks.read (fieldMarks Z (H.eval v)) _ ℚ (logRoute v Z z hz)
    ((fieldAlong Z (H.eval v)).pullB ℚ 1 (hol_pt_comp (RingHom.id_comp (H.eval v)))
      (pullB (Sp.pt (H.eval v)) ℚ 1 (onSections (section_zero E.p) (section_map E.p Z))
        (δB (Sp.pt (H.eval v)) ℚ (difference (sectionOf G 0) (sectionOf G (E.p.pt _ Z)))
          (show (0 : ℤ) + 1 = 1 from rfl) (unitB (Sp.pt (H.eval v)) ℚ 1)))) = 1
  rw [pullB_boundary]
  have e := TwoMarks.pullB_boundary _ (fieldMarks_comm Z (H.eval v)) ℚ
    (hol_pt_comp (RingHom.id_comp (H.eval v))) 1
  exact (congrArg (TwoMarks.read _ _ ℚ (logRoute v Z z hz)) e).trans
    (TwoMarks.read_boundary _ _ _ _ _)

attribute [local irreducible] DiffSpace.derived DiffSpace.sections DiffSpace.into
  LogFam.space LogFam.Map.space LogFam.spaceScalar dRforms toForm

/-- Evaluate a relative class by its prescribed pullback to the vector extension. -/
lemma logRead_period (h : G.AbVar) (hb : E.total.Balanced (base H))
    (ℓ : Dual H.E E.total.ratLie) (y : (relative (E.p.pt _ Z)).HN 1)
    (hy : pullN 1 (extensionMap E Z) y = relativeInvariant ℓ Z) :
    logRead E Z v z hz ℂ ((relative (E.p.pt _ Z)).periodN (H.eval v) 1 y) =
      extendDual (base H) ℓ z := by
  have := Geo.Comparison.assembled
  have := AGp.GeometryTheory.assembled
  have he := fromN_fieldAlong Z v ℓ
  rw [← hy] at he
  exact (TwoMarks.reading_period (extensionMap E Z) (fieldAlong Z (H.eval v))
    (logRoute v Z z hz) y _ he).trans (read_log v Z z hz (E.good h.toGood) hb ℓ)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Invariant coordinates of a continuous logarithm of the section. -/
def logCoordinates (ℓ : ι → Dual H.E E.total.ratLie) (L : C(H.Mark, E.total.Lie (base H))) :
    C(H.Mark, ι → ℂ) :=
  ⟨fun v j => extendDual (base H) (ℓ j) (L v), continuous_pi fun j =>
    (extendDual (base H) (ℓ j)).continuous_of_finiteDimensional.comp L.continuous⟩

omit [ExpTheory] in
/-- The relative row is calibrated by the actual lifted section. The
absolute matrix can be supplied after the marking has been chosen. -/
theorem logarithmic_frame (h : G.AbVar) (hu : E.Universal)
    (a : Basis ι ℚ ((single G.alg).HB (base H) ℚ 1))
    (d : Basis ι H.E ((single G.alg).HN 1)) (ℓ : ι → Dual H.E E.total.ratLie)
    (hd : ∀ j, (single G.alg).fromN 1 (d j) = E.deRham (ℓ j))
    (L : C(H.Mark, E.total.Lie (base H)))
    (hL : ∀ v, E.total.exp (base H) (L v) = atMark E.total Z v) :
    ∃ F : Framed (E.p.pt _ Z) a d,
      (∀ j, pullN 1 (extensionMap E Z) (F.c (.inr j)) = relativeInvariant (ℓ j) Z) ∧
      ∀ Ω : GL ι ℂ, FitsPeriod (base H) a d Ω → ∀ v,
        (F.P.P v).val = Matrix.fromBlocks 1
          (Matrix.of fun _ j => extendDual (base H) (ℓ j) (L v)) 0 Ω.val := by
  have := UVETheory.assembled
  have := AGp.ExpTheory.assembled
  obtain ⟨F, hc⟩ := extension_frame E Z h a d ℓ hd
  obtain ⟨F', he, hp⟩ := F.normalized h (logCoordinates E ℓ L)
    (fun v => logRead E Z v (L v) (hL v) ℚ) (fun v => logRead E Z v (L v) (hL v) ℂ)
    (fun v => logRead_unit E Z v (L v) (hL v))
    (fun v => TwoMarks.reading_cast (extensionMap E Z) (fieldAlong Z (H.eval v))
      (logRoute v Z (L v) (hL v)))
    (fun v j => logRead_period E Z v (L v) (hL v) h (hu.balanced h.semi _) (ℓ j) _ (hc j))
  exact ⟨F', by rw [he]; exact hc, hp⟩

end SectionConjecture.LogBound.AbelianPanel
