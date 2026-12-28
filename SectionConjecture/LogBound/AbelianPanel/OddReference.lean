import SectionConjecture.LogBound.AbelianPanel.RebasedStandard
import SectionConjecture.LogBound.AbelianPanel.OddDivisionComparison

/-!
# Integral division comparison for every reference on the chosen spread

The numerator of the rational Betti translation is the absolute integral
record of the given multiple of the logarithm. The pointwise division
labels and the arithmetic matrix therefore use the same translation.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems GeometricFamilies AGp Cell Module Matrix Geo

namespace SectionConjecture.LogBound.AbelianPanel

open PeriodFlags

variable {H : Hall} {G : AGp (Sp H.E)} {h n : ℕ}
    {E : G.VecExt} {Z : E.total.pt (Sp.pt (algebraMap H.E H.A))}
    {m : G.Mark (base H) (Fin h)} {L : C(H.Mark, E.total.Lie (base H))}
    [ExpTheory] [PreconnectedSpace (G.pt (base H))]

set_option maxHeartbeats 400000 in
/-- Keep the calibrated standard panel fixed as the origin varies.
For a centre with `primeTo : n.Coprime (2 * p)`, take
`hn := Nat.coprime_two_right.mp (primeTo.of_dvd_right (dvd_mul_right 2 p))`. -/
theorem Standard.odd_reference (B : Standard E Z m.betti L)
    (hg : G.AbVar) (hu : E.Universal) (hm : m.Integral)
    (hL : ∀ v, E.total.exp (base H) (L v) = atMark E.total Z v)
    (lat : B.F.m.Lattice) (hB : B.F.P.toArithmeticSystem.Integral)
    (hc : ∀ j, pullN 1 (extensionMap E Z) (B.F.c (.inr j)) = relativeInvariant (B.b.coord j) Z)
    (L₀ : E.total.Lie (base H)) (hn : Odd n)
    (torsion : n • E.total.exp (base H) L₀ = 0) :
    let h₀ := torsion_lattice E hn.pos torsion
    ∃ (A : Standard E Z m.betti (subtractOrigin E L L₀)) (u : A.F.P.Map B.F.P)
        (num : Fin h → ℤ) (hA : A.F.P.toArithmeticSystem.Integral),
      A.b = B.b ∧ A.d = B.d ∧ A.Ω = B.Ω ∧ A.support = B.support ∧
      A.F.c = B.F.c ∧ u.dR = 1 ∧ u.β = bettiTranslation (bettiOffset E hg m.betti L₀ h₀) ∧
      n • L₀ = (E.liftZ (base H) (m.int hm num)).val ∧
      (∀ i, (n : ℚ) * bettiOffset E hg m.betti L₀ h₀ i = (num i : ℚ)) ∧
      ShiftedDivisionComparison E Z hg m hm L hL num hn hA := by
  intro h₀
  let cycle : E.total.lattice (base H) :=
    ⟨n • L₀, AGp.mem_lattice.mpr (by rw [map_nsmul, torsion])⟩
  let num := divisionRecord E m hm cycle
  have lift : n • L₀ = (E.liftZ (base H) (m.int hm num)).val :=
    congrArg Subtype.val (liftZ_divisionRecord E m hm cycle).symm
  let c := bettiOffset E hg m.betti L₀ h₀
  have clear : ∀ i, (n : ℚ) * c i = (num i : ℚ) :=
    bettiOffset_nsmul E hg m hm L₀ h₀ n num lift
  obtain ⟨A, u, eb, ed, eΩ, support, ec, dr, bt⟩ := B.rebase hg hL L₀ h₀
  have hA := integral_of_odd_translation num hn c clear u bt hB
  refine ⟨A, u, num, hA, eb, ed, eΩ, support, ec, dr, bt, lift, clear, ?_⟩
  exact Standard.DivisionComparison.shifted E Z hg m hm L hL num hn hA B hB
    (B.division_comparison E Z hg hu m hm L hL hB lat hc) c clear u bt

end SectionConjecture.LogBound.AbelianPanel
