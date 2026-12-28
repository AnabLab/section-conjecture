import SectionConjecture.LogBound.AbelianPanel.StandardPathRead

/-!
# The two path markings from one integral Betti lattice

The integral marking already identifies real cycle coordinates with the
abelian Lie algebra. At a torsion origin, multiplication of its logarithm
by the order gives the integral numerator in precisely this lattice.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems GeometricFamilies AGp Cell Module Matrix

namespace SectionConjecture.LogBound.AbelianPanel

open JointPlan.Centres JointPlan.Centres.PeriodMarking TorusSamples.Reserved

variable {H : Hall} {G : AGp (Sp H.E)} {h : ℕ}

/-- Real periods in the holomorphic coordinates of the chosen Lie frame. -/
def realCycleBasis (m : G.Mark (base H) (Fin h))
    (π : G.Lie (base H) ≃ₗ[ℂ] (Fin (h / 2) → ℂ)) :
    (Fin h → ℝ) ≃ₗ[ℝ] (Fin (h / 2) → ℂ) :=
  m.real.trans (π.restrictScalars ℝ)

theorem realCycleBasis_single (m : G.Mark (base H) (Fin h)) (hm : m.Integral)
    (π : G.Lie (base H) ≃ₗ[ℂ] (Fin (h / 2) → ℂ)) (i : Fin h) :
    π (m.int hm (Pi.single i 1)).val = realCycleBasis m π (Pi.single i 1) := by
  change π (m.int hm (Pi.single i 1)).val = π (m.real (Pi.single i 1))
  rw [m.int_single, m.coe_basisInt, m.real_single]

/-- The main logarithm is at the selected mark. The torsion logarithm
is at the origin of the arc and need not be its value at the sample. -/
def integralPaths (m : G.Mark (base H) (Fin h)) (hm : m.Integral)
    (π : G.Lie (base H) ≃ₗ[ℂ] (Fin (h / 2) → ℂ)) (x y : G.Lie (base H))
    (lower : Bool → Fin h → ℂ) (n : ℕ) (hn : n ≠ 0)
    (torsion : n • G.exp (base H) y = 0) : Paths h := by
  let z : G.lattice (base H) := ⟨n • y, AGp.mem_lattice.mpr (by rw [map_nsmul, torsion])⟩
  let num := (m.int hm).symm z
  refine {
    basis := fun _ => realCycleBasis m π
    log := fun arc => if arc then π y else π x
    lower := lower
    multiple := n
    nonzero := hn
    numerator := num
    period := ?_ }
  have hz : m.real (fun j => (num j : ℝ)) = n • y := by
    rw [← m.int_apply hm]
    exact congrArg Subtype.val ((m.int hm).apply_symm_apply z)
  change π (m.real (fun j => (num j : ℝ))) = (n : ℝ) • π y
  rw [hz, map_nsmul, Nat.cast_smul_eq_nsmul ℝ]

variable {E : G.VecExt} {Z : E.total.pt (Sp.pt (algebraMap H.E H.A))}
    {L : C(H.Mark, E.total.Lie (base H))}
    [ExpTheory] [PreconnectedSpace (G.pt (base H))]
    {m : G.Mark (base H) (Fin h)}

open MvPolynomial

set_option maxHeartbeats 400000 in
/-- No independent comparison of cycles or choice of main branch is needed.
The same path pair works for all displaced samples with the given origin. -/
theorem Standard.integral_generators (A : Standard E Z m.betti L) (e : Even h)
    (π : G.Lie (base H) ≃ₗ[ℂ] (Fin (h / 2) → ℂ))
    (adapt : ∀ w j, (extendBasis (base H) A.b).repr w (holomorphic e j) =
      π (E.p.d (base H) w) j)
    (hg : G.AbVar) (hm : m.Integral) (v : H.Mark) (y : G.Lie (base H))
    (lower : Bool → Fin h → ℂ) (n : ℕ) (hn : n ≠ 0)
    (torsion : n • G.exp (base H) y = 0) :
    let p := integralPaths m hm π (E.p.d (base H) (L v)) y lower n hn torsion
    (∀ j : Fin h, j.val < h / 2 → (p.marking e false).coord (MvPolynomial.X j) =
      ShortTranslations.affine A.Ω.valᵀ (-((extendBasis (base H) A.b).equivFun (L v))) j) ∧
    ∀ (w : H.Mark) (M : Matrix (Fin h) (Fin h) ℂ), A.Ω.valᵀ * M = 1 →
      ∀ j : Fin h, j.val < h / 2 →
        let ℓ := (extendBasis (base H) A.b).equivFun (L w)
        aeval (fun i => MvPolynomial.X i - MvPolynomial.C ((M *ᵥ ℓ) i)) ((p.marking e true).coord (MvPolynomial.X j)) =
          ShortTranslations.affine A.Ω.valᵀ (-ℓ) j := by
  intro p
  have cycles (arc : Bool) (i : Fin h) :
      π (m.int hm (Pi.single i 1)).val = p.basis arc (Pi.single i 1) :=
    realCycleBasis_single m hm π i
  exact ⟨A.path_generator e π.toLinearMap adapt hg hm p false v (cycles false) (fun _ => rfl),
    fun w M inv =>
      A.sampled_arc_generator e π.toLinearMap adapt hg hm p w (cycles true) M inv⟩

end SectionConjecture.LogBound.AbelianPanel
