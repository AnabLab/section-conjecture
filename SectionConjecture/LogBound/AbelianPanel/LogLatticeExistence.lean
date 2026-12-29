import SectionConjecture.LogBound.AbelianPanel.IntegralCalibration

/-!
# Integral transport in the logarithmic frame

For #2720 and relativepaths 23–53. Starting with an integral cycle
basis, one and the same relative panel realizes the prescribed
logarithms and the integral arithmetic action at every mark.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodBounds MarkedSystems GeometricFamilies
open Cell AGp Module Matrix

namespace SectionConjecture.LogBound.AbelianPanel

variable {H : Hall} {G : AGp (Sp H.E)} {ι : Type} [Fintype ι] [DecidableEq ι]

set_option maxHeartbeats 400000 in
/-- Integral calibration and vanishing of all the lifted column readings
hold simultaneously for the very frame used in the period comparison. -/
theorem integral_logarithmic_frame (E : G.VecExt)
    (Z : E.total.pt (Sp.pt (algebraMap H.E H.A))) (h : G.AbVar) (hu : E.Universal)
    (m : G.Mark (base H) ι) (hm : m.Integral)
    (d : Basis ι H.E ((single G.alg).HN 1)) (ℓ : ι → Dual H.E E.total.ratLie)
    (hd : ∀ j, (single G.alg).fromN 1 (d j) = E.deRham (ℓ j))
    (L : C(H.Mark, E.total.Lie (base H)))
    (hL : ∀ v, E.total.exp (base H) (L v) = atMark E.total Z v) :
    letI := ExpTheory.assembled
    letI := h.toGood.connected (base H)
    ∃ F : Framed (E.p.pt _ Z) m.betti d,
      F.m.Lattice ∧ F.P.toArithmeticSystem.Integral ∧
      (∀ v j, logRead E Z v (L v) (hL v) ℚ (F.m.b v (.inr j)) = 0) ∧
      (∀ j, pullN 1 (extensionMap E Z) (F.c (.inr j)) = relativeInvariant (ℓ j) Z) ∧
      ∀ Ω : GL ι ℂ, FitsPeriod (base H) m.betti d Ω → ∀ v,
        (F.P.P v).val = Matrix.fromBlocks 1
          (Matrix.of fun _ j => extendDual (base H) (ℓ j) (L v)) 0 Ω.val := by
  have := UVETheory.assembled
  have := BettiMarkingLaws.holds
  letI := ExpTheory.assembled
  letI := h.toGood.connected (base H)
  obtain ⟨F, hc, hr⟩ := logarithmic_frame E Z h hu m.betti d ℓ hd L hL
  obtain ⟨Ω, ho⟩ := ground_period h m.betti d
  have read (v : H.Mark) : ∀ j,
      logRead E Z v (L v) (hL v) ℚ (F.m.b v (.inr j)) = 0 := by
    apply F.logRead_zero_of_row E Z v (L v) (hL v) h (hu.balanced h.semi _) ℓ hc
    intro j
    rw [hr Ω ho]
    rfl
  obtain ⟨b, hb⟩ := integral_absolute_basis m hm
  have hf := F.lattice_of_logRead E Z (L H.zero) (hL H.zero) h b hb (read H.zero)
  exact ⟨F, hf, (BettiMarkingLaws.integral F.frame.toDefinesArithmeticTransport hf).1,
    read, hc, hr⟩

end SectionConjecture.LogBound.AbelianPanel
