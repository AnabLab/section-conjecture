import SectionConjecture.LogBound.JointPlan.Centres.Effects
import SectionConjecture.LogBound.JointPlan.Centres.Source

/-!
# The flags on the matched coefficients and scalar extension

Lemma 14.3 and §17.2–3 (`eq:extension`). Work at an unperturbed
centre. In the active flag the equations on D hold before imposing
the scalar equation. In the dormant flag all the factors are split.
-/

namespace SectionConjecture.LogBound.JointPlan.Centres

noncomputable section

open Equations.Jet MvPolynomial
open OAI.NumberTheory.Transcendence PeriodBounds Groups

variable {S : MarkedWires.Shape} {h d R : ℕ} {H : Ranks.Hodge h d R}
  {a : HodgeData S H} {arc : Bool}

/-- The output uses all the point and time displacements, even on
the smaller list. Include the point jet in the output jet algebra. -/
def HodgeData.pointMap (a : HodgeData S H) (i : Fin R) :
    Ambient.Space ℂ a.jets.pointVariables.α (i.val + 1) →ₐ[ℂ]
      Ambient.Space ℂ a.outputVariables.α (i.val + 1) :=
  Ideal.Quotient.liftₐ _
    (aeval fun j => Ambient.delta ℂ a.outputVariables.α (i.val + 1)
      (a.outputCoordinates (.inl j)))
    (Equations.Jet.vanish _ (Ambient.nilpotent ℂ a.outputVariables.α (i.val + 1))
      fun j => Ambient.member ℂ a.outputVariables.α (i.val + 1) (a.outputCoordinates (.inl j)))

/-- The constant term belongs to the point part. Only the positive
time powers are added on the separate time slot. -/
def HodgeData.includeJet (a : HodgeData S H) (i : Fin R)
    (x : Ambient.Joint a.jets.pointVariables.α i.val) :
    Ambient.Space ℂ a.outputVariables.α (i.val + 1) :=
  a.pointMap i x.1 + ∑ j : Fin i.val,
    x.2 j • Ambient.delta ℂ a.outputVariables.α (i.val + 1)
      (a.outputCoordinates (.inr ())) ^ (j.val + 1)

/-- Centres in normalized logarithms, the invertible changes from
centred logarithmic jets to ordinary jets, and the ramp unit. -/
structure Extension (b : Location a arc) where
  endpoint : Fin h → ℂ
  output : a.outputVariables.α → ℂ
  same : ∀ j, endpoint j = output (a.outputCoordinates (.inl (a.jets.torusAndLie (.inl j))))
  inputChange : ∀ i : Fin R, Ambient.Space ℂ (Fin h) (i.val + 1) ≃ₐ[ℂ]
    Ambient.Space ℂ (Fin h) (i.val + 1)
  outputChange : ∀ i : Fin R, Ambient.Space ℂ a.outputVariables.α (i.val + 1) ≃ₐ[ℂ]
    Ambient.Space ℂ a.outputVariables.α (i.val + 1)
  ramp : ∀ i : Fin R, (Ambient.Space ℂ a.outputVariables.α (i.val + 1))ˣ

namespace Extension

variable {b : Location a arc} (e : Extension b)

/-- Recenter an ordinary polynomial in the indicated logarithms. -/
def shift {σ : Type} (z : σ → ℂ) : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial σ ℂ :=
  aeval fun j => X j + C (z j)

/-- The input polynomial for a single Lie monomial. -/
def row (D : Coeff h d R → ℂ) (μ : Request h d) : MvPolynomial (Fin h) ℂ :=
  polynomial (fun ν : Request h (R - 1) => D (μ, ν))

/-- The output contains precisely the monomials of degree below 2R−1. -/
def out (a : HodgeData S H) (O : S.output.α → ℂ) : MvPolynomial a.outputVariables.α ℂ :=
  ∑ j, monomial (a.outputColumns j).val (O j)

/-- Induced active equation on D, after D_M = D_S. -/
def matchesRows (i : Fin R) (P : Request h d → ℂ) (D : Coeff h d R → ℂ) : Prop :=
  ∀ μ : Request h d,
    e.inputChange i (Ambient.taylor (i.val + 1) e.endpoint (row D μ)) =
      ((b.relative i).rows (polynomial P)).coeff (Finsupp.equivFunOnFinite.symm μ.exp)

/-- The single scalar equation, including the output. All effects
use the same unit and the same change of logarithmic coordinates. -/
def scalar (i : Fin R) (P : Request h d → ℂ) (I : S.equations.α → ℂ)
    (c : ℂ) (x n : S.inputs.α → ℂ)
    (o : S.output.α → ℂ) : Prop :=
  e.outputChange i (Ambient.taylor (i.val + 1) e.output (out a o)) +
    (e.ramp i).val * a.includeJet i (b.effect i P I c x n) = 0

/-- Centred output degrees on either split factor. -/
def outputStep (r : ℤ) (o : S.output.α → ℂ) : Prop :=
  ∀ j, ((a.outputColumns j).val.degree : ℤ) < r →
    (shift e.output (out a o)).coeff (a.outputColumns j).val = 0

/-- Through step zero the active flag is full. At positive steps
through R both extensions are imposed. Above R only O remains. -/
def active (r : ℤ) (P : Request h d → ℂ) (D : Coeff h d R → ℂ)
    (I : S.equations.α → ℂ) (c : ℂ) (x n : S.inputs.α → ℂ)
    (o : S.output.α → ℂ) : Prop :=
  (∀ i : Fin R, r = (i.val : ℤ) + 1 → e.matchesRows i P D ∧ e.scalar i P I c x n o) ∧
  ((R : ℤ) < r → P = 0 ∧ D = 0 ∧ I = 0 ∧ c = 0 ∧ x = 0 ∧ n = 0 ∧ e.outputStep r o)

/-- The Hodge flag on P is twisted by R. Both D copies have the same
split centred flag on the dormant side. -/
def dormant (r : ℤ) (P : Request h d → ℂ) (D : Coeff h d R → ℂ)
    (I : S.equations.α → ℂ) (c : ℂ) (x n : S.inputs.α → ℂ)
    (o : S.output.α → ℂ) : Prop :=
  P ∈ (a.coefficient arc).F (r - R) ∧
  (∀ μ (ν : Request h (R - 1)), (R : ℤ) + ν.degree < r →
    (shift e.endpoint (row D μ)).coeff (Finsupp.equivFunOnFinite.symm ν.exp) = 0) ∧
  ((R : ℤ) < r → I = 0 ∧ c = 0 ∧ x = 0 ∧ n = 0) ∧ e.outputStep r o

/-- Marker cuts are on uncentred columns. The larger of the two
coefficient markers is used on the diagonal. -/
def markers (a : HodgeData S H) (energy r : ℝ)
    (P : Request h d → ℂ) (D : Coeff h d R → ℂ) (I : S.equations.α → ℂ)
    (c : ℂ) (x n : S.inputs.α → ℂ)
    (o : S.output.α → ℂ) : Prop :=
  let m := 200 * (R : ℝ) + energy
  (∀ μ, r < m + (μ.degree : ℝ) / 2 → P μ = 0) ∧
  (∀ μ (ν : Request h (R - 1)), r < m + 200 * ν.degree → D (μ, ν) = 0) ∧
  (r < m → I = 0 ∧ c = 0 ∧ x = 0 ∧ n = 0) ∧
  (∀ j, r < 200 * ((a.outputColumns j).val.degree : ℝ) → o j = 0)

end Extension

end
end SectionConjecture.LogBound.JointPlan.Centres
