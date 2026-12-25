import SectionConjecture.LogBound.JointPlan.Centres.Hodge

/-!
# Scalar columns at the common and arc centres

The multiplier table of §17.2 gives the joint point and time jets after
eliminating the two coefficient systems and removing the common unit.
-/

namespace SectionConjecture.LogBound.JointPlan.Centres

open Equations.Jet MvPolynomial
open scoped BigOperators

noncomputable section

variable {h d R : ℕ} {S : MarkedWires.Shape} {H : Ranks.Hodge h d R}

/-- Read the relative polynomial in its request coordinates. -/
def polynomial (P : Request h d → ℂ) : MvPolynomial (Fin h) ℂ :=
  ∑ ν, monomial (Finsupp.equivFunOnFinite.symm ν.exp) (P ν)

/-- Evaluation at zero reads the coefficient of the degree-zero request. -/
theorem polynomial_constantCoeff (P : Request h d → ℂ) :
    MvPolynomial.constantCoeff (polynomial P) = constantCoefficient h d P := by
  classical
  have hz (ν : Request h d) : Finsupp.equivFunOnFinite.symm ν.exp = 0 ↔
      ν = DigitBlocks.origin h d := by
    constructor
    · intro he
      exact Request.ext fun j => congrArg (fun m : Fin h →₀ ℕ => m j) he
    · rintro rfl
      exact Finsupp.equivFunOnFinite_symm_coe (0 : Fin h →₀ ℕ)
  simp [polynomial, MvPolynomial.constantCoeff_monomial, hz, constantCoefficient]

/-- The constant line of the polynomial system uses the degree-zero request. -/
@[simp] theorem polynomial_origin (c : ℂ) :
    polynomial (Pi.single (DigitBlocks.origin h d) c) =
      (MvPolynomial.C c : MvPolynomial (Fin h) ℂ) := by
  classical
  unfold polynomial
  rw [Finset.sum_eq_single (DigitBlocks.origin h d)]
  · have hm : Finsupp.equivFunOnFinite.symm (DigitBlocks.origin h d).exp =
        (0 : Fin h →₀ ℕ) :=
      Finsupp.equivFunOnFinite_symm_coe (0 : Fin h →₀ ℕ)
    simp only [hm, Pi.single_eq_same, MvPolynomial.monomial_zero']
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

/-- Point and time centres and the horizontal relative logarithms at the
selected lift. On the arc the endpoint and Lie logarithms agree in the
torsion marking, as in `eq:graphlog`. -/
structure Location (a : HodgeData S H) (arc : Bool) where
  theta : ℂ
  theta_ne : theta ≠ 0
  arcPoint : a.jets.pointVariables.α → ℂ
  log : ∀ i : Fin R, Fin h → Ambient.Space ℂ (Fin h) (i.val + 1)
  inversePeriods : Matrix (Fin h) (Fin h) ℂ
  inputScale : S.inputs.α → ℂ
  inputScale_ne : ∀ j, inputScale j ≠ 0
  graphlog : arc = true → ∀ (i : Fin R) (j : Fin h),
    let L := RelativeLog.ofCoordinates a.jets.torusAndLie arcPoint (log i) inversePeriods
    (a.jets.arc i).project (L.endpoint (L.log j)) = (a.jets.arc i).project (L.lie j)

namespace Location

variable {a : HodgeData S H} {arc : Bool} (b : Location a arc)

/-- The common point coordinates use the embedding that reads the
ordinary minors. The arc uses the centre of its formal displacement. -/
def point : a.jets.pointVariables.α → ℂ :=
  if arc = true then b.arcPoint else a.jets.common

/-- The period expression in the same point coordinates as the scalar columns. -/
def relative (i : Fin R) : RelativeLog a.jets.pointVariables.α (Fin h) i.val h :=
  RelativeLog.ofCoordinates a.jets.torusAndLie b.point (b.log i) b.inversePeriods

/-- The equation column subtracts its value along the arc exactly there. -/
def equation (i : Fin R) (j : S.equations.α) : Ambient.Joint a.jets.pointVariables.α i.val :=
  let f := JetArc.polynomialColumn b.point (a.jets.equationColumn j)
  if arc = true then (a.jets.arc i).graphColumn f else f

/-- The X column is a scaled nonconstant point monomial or a scaled
time power on the original input label. -/
def input (i : Fin R) (j : S.inputs.α) : Ambient.Joint a.jets.pointVariables.α i.val :=
  b.inputScale j • match a.jets.inputColumns j with
  | .inl m => JetArc.polynomialColumn b.point (monomial m.val 1)
  | .inr q => JetArc.timePower a.jets.pointVariables.α i.val b.theta (q.val + 1)

/-- The N column is zero at the common centre and the restriction of
the corresponding X column along the arc at the arc centre. -/
def negative (i : Fin R) (j : S.inputs.α) : Ambient.Joint a.jets.pointVariables.α i.val :=
  if arc = true then (a.jets.arc i).timeCorrection (b.input i j) else 0

/-- The active contribution of P, I, C, X and N in the scalar equation
of §17.2. The output and common ramp are external to this formula. -/
def effect (i : Fin R) (P : Request h d → ℂ) (I : S.equations.α → ℂ) (C : ℂ)
    (X N : S.inputs.α → ℂ) : Ambient.Joint a.jets.pointVariables.α i.val :=
  JetArc.pointColumn (aeval (b.relative i).argument (polynomial P)) +
    (∑ j, I j • b.equation i j) + JetArc.constantColumn a.jets.pointVariables.α i.val C +
    ∑ j, (X j • b.input i j + N j • b.negative i j)

/-- The relative-period constant and the extra scalar constant have the same jet. -/
theorem constant_effect (i : Fin R) (c : ℂ) :
    b.effect i (Pi.single (DigitBlocks.origin h d) c) 0 0 0 0 = b.effect i 0 0 c 0 0 := by
  have hzero : polynomial (0 : Request h d → ℂ) = 0 := by simp [polynomial]
  simp [effect, hzero, JetArc.constantColumn, JetArc.pointColumn]

/-- Every equation or paired input on G becomes zero after arc
substitution. The polynomial contribution vanishes on P(0) = 0. -/
theorem graph_effect (b : Location a true) (i : Fin R) (P : Request h d → ℂ)
    (hP : constantCoefficient h d P = 0) (I : S.equations.α → ℂ) (X : S.inputs.α → ℂ) :
    (a.jets.arc i).timeCorrection (b.effect i P I 0 X (-X)) = 0 := by
  let jArc := a.jets.arc i
  have hlog (j : Fin h) :
      jArc.project ((b.relative i).endpoint ((b.relative i).log j)) =
        jArc.project ((b.relative i).lie j) := by
    simpa [relative, point, jArc] using b.graphlog rfl i j
  have hp := (b.relative i).period_vanish jArc hlog (polynomial P)
    ((polynomial_constantCoeff P).trans hP)
  have he (j : S.equations.α) : jArc.timeCorrection (b.equation i j) = 0 := by
    simpa [equation, point, jArc] using (jArc.graphColumn_vanish
      (JetArc.polynomialColumn b.arcPoint (a.jets.equationColumn j)))
  have hn (j : S.inputs.α) : jArc.timeCorrection (b.negative i j) =
      jArc.timeCorrection (b.input i j) := by
    change jArc.timeCorrection (jArc.timeCorrection (b.input i j)) = _
    exact congrArg Subtype.val (jArc.arc.fixed (jArc.arc.substitute (b.input i j)))
  have hc : JetArc.constantColumn a.jets.pointVariables.α i.val 0 = 0 := by
    simp only [JetArc.constantColumn, map_zero]
    rfl
  change jArc.timeCorrection (b.effect i P I 0 X (-X)) = 0
  simp [effect, hp, he, hn, hc]

end Location

end
end SectionConjecture.LogBound.JointPlan.Centres
