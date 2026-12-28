import SectionConjecture.LogBound.AbelianPanel.LogLatticeExistence
import SectionConjecture.LogBound.AbelianPanel.Standard

/-!
# The integral logarithmic frame in the standard filtration

The two filtration calculations must be made on the very frame used
for division transport. Retain the invariant forms and the integral
lattice when choosing the adapted Lie basis.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems GeometricFamilies FlagInterpolation
open AGp Cell Module Matrix Groups Geo
open OAI.AlgebraicGeometry.ZilberPink

namespace SectionConjecture.LogBound.AbelianPanel

variable {H : Hall} {G : AGp (Sp H.E)} {ι : Type} [Fintype ι] [DecidableEq ι]

set_option maxHeartbeats 400000 in
/-- A single standard panel with the integral cycle marking and the
relative invariant on each of its lifted columns. -/
theorem integral_standard (E : G.VecExt) (Z : E.total.pt (Sp.pt (algebraMap H.E H.A)))
    (h : G.AbVar) (hu : E.Universal) (m : G.Mark (base H) ι) (hm : m.Integral)
    (L : C(H.Mark, E.total.Lie (base H)))
    (hL : ∀ v, E.total.exp (base H) (L v) = atMark E.total Z v) :
    letI := ExpTheory.assembled
    letI := h.toGood.connected (base H)
    ∃ A : Standard E Z m.betti L, A.F.m.Lattice ∧ A.F.P.toArithmeticSystem.Integral ∧
      ∀ j, pullN 1 (extensionMap E Z) (A.F.c (.inr j)) = relativeInvariant (A.b.coord j) Z := by
  have := UVETheory.assembled
  letI := ExpTheory.assembled
  letI := h.toGood.connected (base H)
  obtain ⟨b, I, hb⟩ := adapted_lie E (matching_rank E h hu m.betti)
  obtain ⟨d, hd⟩ := exists_matching_d E h hu b
  obtain ⟨F, lat, ha, -, hc, hp⟩ := integral_logarithmic_frame E Z h hu m hm d b.coord hd L hL
  obtain ⟨Ω, ho⟩ := ground_period h m.betti d
  have row : ∀ v, (F.P.P v).val = Matrix.fromBlocks 1
      (Matrix.of fun _ j => (extendBasis (base H) b).repr (L v) j) 0 Ω.val := by
    intro v
    simpa only [extend_coord, Basis.coord_apply] using hp Ω ho v
  have reg : Coefficients.Moderate (H := H) F.P.P :=
    moderate E Z h L hL (extendBasis (base H) b) Ω F.P.P row
  obtain ⟨N, hn, hs⟩ := F.exists_steps h
  have absF := absolute_F_one h ho hn (cotangent E b) (fun φ => cotangent_absolute E b φ h hd)
  obtain ⟨weight, filtration, floor⟩ := standard_shapes F.P I (fun v => (hs v).weight) (by
    intro v p x
    have he := (hs v).mem_filtration (hp Ω ho v)
      (fun φ j => algebraMap H.E ℂ (cotangent E b φ j)) absF
      (cotangent_mem E Z F b hd hc h (hu.balanced h.semi _) v (L v) (hL v)) p x
    simp only [mem_cotangent_span] at he
    rw [he, hb (fun j => x (.inr j))])
  exact ⟨⟨b, d, hd, F, Ω, ho, row, reg, I, weight, filtration, floor⟩, lat, ha, hc⟩

end SectionConjecture.LogBound.AbelianPanel
