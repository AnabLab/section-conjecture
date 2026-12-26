import SectionConjecture.LogBound.AbelianPanel.Shape
import SectionConjecture.LogBound.AbelianPanel.Shift

/-!
# From the absolute periods to the marked abelian generator

In the marking of the abelian quotient, the constant block is the matrix
of its lifted periods. Over one point the rational shift is the period
coordinate of the projected difference of the two logarithms.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodBounds MarkedSystems GeometricFamilies
open Cell AGp Module Matrix

namespace SectionConjecture.LogBound.AbelianPanel

variable {H : Hall} {G : AGp (Sp H.E)} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The same geometric frame realizes the logarithm, the two filtrations and the
Betti shifts. The only period calculation required as input is on the absolute variety. -/
theorem marked_periods (h : G.AbVar) (E : G.VecExt) (hu : E.Universal)
    (Z : E.total.pt (Sp.pt (algebraMap H.E H.A)))
    (m : G.Mark (base H) ι) (b : Basis ι H.E E.total.ratLie)
    (ha : letI := ExpTheory.assembled
          letI := h.toGood.connected (base H)
          ∃ d : Basis ι H.E ((single G.alg).HN 1),
            (∀ j, (single G.alg).fromN 1 (d j) = E.deRham (b.coord j)) ∧
            ∀ Ω : GL ι ℂ, FitsPeriod (base H) m.betti d Ω →
              ∀ i j, Ω.val i j = extendDual (base H) (b.coord j)
                (E.liftQ (base H) (m.basisRat i)))
    (L : C(H.Mark, E.total.Lie (base H)))
    (hL : ∀ v, E.total.exp (base H) (L v) = atMark E.total Z v) :
    letI := ExpTheory.assembled
    letI := h.toGood.connected (base H)
    let B := extendBasis (base H) b
    ∃ d, ∃ F : Framed (E.p.pt _ Z) m.betti d,
      (∀ j, (single G.alg).fromN 1 (d j) = E.deRham (b.coord j)) ∧
      (∀ v, (F.P.P v).val = Matrix.fromBlocks 1
        (Matrix.of fun _ j => B.repr (L v) j) 0
        (Matrix.of fun i j => B.repr (E.liftQ (base H) (m.basisRat i)) j)) ∧
      (∀ v w x, x ∈ (F.P.fiber v).W w ↔
        (w < 0 → x (.inl ()) = 0) ∧ (w < 1 → ∀ j, x (.inr j) = 0)) ∧
      (∀ v p x, (F.P.P v).val *ᵥ x ∈ (F.P.fiber v).F p ↔
        (p = 1 → x (.inl ()) = 0 ∧ ∃ φ : Dual ℂ (G.Lie (base H)), ∀ j,
          x (.inr j) = φ (E.p.d (base H) (B j))) ∧
        (1 < p → x = 0)) ∧
      ∀ s t (e : H.loc s = H.loc t),
        let w : E.total.latticeQ (base H) :=
          ⟨L t - L s, lattice_le_latticeQ (sub_mem_lattice hL s t e)⟩
        (F.P.shift s t e).val = Matrix.fromBlocks 1
          (Matrix.of fun _ j => m.rat.symm (E.p.dQ (base H) w) j) 0 1 := by
  have := ExpTheory.assembled
  have := h.toGood.connected (base H)
  let B := extendBasis (base H) b
  let M := m.basisRat.map (E.liftQ (base H))
  obtain ⟨d, hd, hΩ⟩ := ha
  obtain ⟨F, Ω, ho, hp, hw, hf⟩ := calibrated_periods E Z h hu m.betti d b hd L hL
  have he : Ω.val = Matrix.of fun i j => B.repr (M i) j := by
    ext i j
    simpa only [B, M, Matrix.of_apply, Basis.map_apply, extend_coord, Basis.coord_apply]
      using hΩ Ω ho i j
  simp only [he] at hp
  refine ⟨d, F, hd, ?_, hw, hf, fun s t e => ?_⟩
  · simpa only [M, Basis.map_apply] using hp
  · simpa only [M, Basis.map_repr, LinearEquiv.trans_apply, Mark.basisRat_repr,
      VecExt.symm_liftQ] using betti_shift hL B M F.P hp s t e

end SectionConjecture.LogBound.AbelianPanel
