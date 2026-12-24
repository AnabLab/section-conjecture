import SectionConjecture.LogBound.JointPlan.Centres.Jets
import SectionConjecture.LogBound.MarkedWires.Columns
import SectionConjecture.LogBound.RankProfiles.Rows
import OAI.NumberTheory.Transcendence.Groups.Hodge.Defs

/-!
# Hodge and ordinary jet data at the two centres

Lemma 14.3 (`lem:coefs`) and §17.1. Identify the prescribed Hodge
indices with the relative polynomial system and the smooth slices
with the point and time jets. The geometric inputs refer to the
column sets of the marked registers.
-/

namespace SectionConjecture.LogBound.JointPlan.Centres

open OAI.NumberTheory.Transcendence.Groups
open Equations.Jet
open Module
open scoped BigOperators

noncomputable section

variable {h d R : ℕ}

/-- The nonconstant monomials of degree below R in the point
coordinates, followed by the positive powers of the time parameter. -/
abbrev ScalarInputs (σ : Type) (R : ℕ) :=
  {m : σ →₀ ℕ // 0 < m.degree ∧ m.degree < R} ⊕ Fin (R - 1)

/-- The ordinary jet data of Lemmas 12.2 and 17.1, in displacement
coordinates. The equation columns are the full list of equation
multiples. The arc substitution is expressed in displacement
coordinates at its own centre. -/
structure JetData (S : MarkedWires.Shape) (H : Ranks.Hodge h d R) where
  field : Type
  [baseField : Field field]
  embedding : field →+* ℂ
  pointVariables : FI
  equationGenerators : FI
  torusAndLie : (Fin h ⊕ Fin h) ↪ pointVariables.α
  ordinary : pointVariables.α → field
  generators : equationGenerators.α → MvPolynomial pointVariables.α field
  vanish : ∀ j, MvPolynomial.aeval ordinary (generators j) = 0
  equationColumns : S.equations.α ≃ Labels pointVariables.α equationGenerators.α R
  inputColumns : S.inputs.α ≃ ScalarInputs pointVariables.α R
  displacement : pointVariables.α → PowerSeries ℂ
  displacement_zero : ∀ j, PowerSeries.constantCoeff (displacement j) = 0
  commonCoordinates : ∀ i : Fin R, (H.jets i).V ≃ₗ[ℂ] Ambient.Joint pointVariables.α i.val
  commonPoint : ∀ i, (H.jets i).point.map (commonCoordinates i).toLinearMap =
    Ambient.point pointVariables.α i.val
  commonTime : ∀ i, (H.jets i).time.map (commonCoordinates i).toLinearMap =
    Ambient.time pointVariables.α i.val
  equations : ∀ i, (H.jets i).eqs.map (commonCoordinates i).toLinearMap =
    (Ambient.span (i.val + 1) R (embedding ∘ ordinary)
      (MvPolynomial.map embedding ∘ generators)).prod ⊥
  arcCoordinates : ∀ i : Fin R, (H.jets i).V ≃ₗ[ℂ] Ambient.Joint pointVariables.α i.val
  arcPoint : ∀ i, (H.jets i).point.map (arcCoordinates i).toLinearMap =
    Ambient.point pointVariables.α i.val
  arcTime : ∀ i, (H.jets i).time.map (arcCoordinates i).toLinearMap =
    Ambient.time pointVariables.α i.val
  substitute : ∀ (i : Fin R) (x : (H.jets i).V),
    arcCoordinates i ((H.jets i).substitute x).val =
      ((JetArc.ofSeries i.val displacement displacement_zero).arc.substitute
        (arcCoordinates i x)).val

attribute [instance] JetData.baseField

namespace JetData

variable {S : MarkedWires.Shape} {H : Ranks.Hodge h d R}
variable (a : JetData S H)

/-- The common ordinary centre at the selected complex embedding. -/
def common : a.pointVariables.α → ℂ :=
  a.embedding ∘ a.ordinary

/-- The generators in the same complex realization. -/
def complexGenerators : a.equationGenerators.α → MvPolynomial a.pointVariables.α ℂ :=
  MvPolynomial.map a.embedding ∘ a.generators

/-- All orders use the same formal arc through the selected arc centre. -/
def arc (i : Fin R) : JetArc a.pointVariables.α i.val :=
  JetArc.ofSeries i.val a.displacement a.displacement_zero

/-- Substitution in the point jets gives the positive coefficients of
the original power series evaluated on the single arc. -/
theorem arc_taylor (i : Fin R) (p : MvPolynomial a.pointVariables.α ℂ) (j : Fin i.val) :
    (a.arc i).arc.positive (Ambient.proj ℂ a.pointVariables.α (i.val + 1) p) j =
      PowerSeries.coeff (j.val + 1) (MvPolynomial.aeval a.displacement p) :=
  JetArc.ofSeries_positive i.val a.displacement a.displacement_zero p j

/-- The actual equation on the indexed column of the marked register,
before passing to the selected complex embedding. -/
def ordinaryEquationColumn (j : S.equations.α) : MvPolynomial a.pointVariables.α a.field :=
  Equations.Jet.equations R a.generators (a.equationColumns j)

/-- All the equation multiples vanish at that same ordinary centre. -/
theorem ordinaryEquationColumn_vanish (j : S.equations.α) :
    MvPolynomial.aeval a.ordinary (a.ordinaryEquationColumn j) = 0 :=
  Equations.Jet.equations_vanish a.generators a.vanish (a.equationColumns j)

/-- The equation on that same column in the complex realization. -/
def equationColumn (j : S.equations.α) : MvPolynomial a.pointVariables.α ℂ :=
  Equations.Jet.equations R a.complexGenerators (a.equationColumns j)

/-- On each fixed equation column, embedding commutes with adjoining
its monomial factor. -/
theorem equationColumn_map (j : S.equations.α) :
    MvPolynomial.map a.embedding (a.ordinaryEquationColumn j) = a.equationColumn j := by
  simp [ordinaryEquationColumn, equationColumn, complexGenerators, Equations.Jet.equations]

/-- The charge for the common equation columns uses the span of their
Taylor images in the ordinary point coordinates. -/
theorem equation_rank (i : Fin R) :
    (H.costs.jets i).c =
      finrank ℂ (Submodule.span ℂ
        (Set.range (Ambient.taylor (i.val + 1) a.common ∘ a.equationColumn))) := by
  let := Ambient.finite a.pointVariables.α (i.val + 1)
  have he := (a.commonCoordinates i).finrank_map_eq (H.jets i).eqs
  rw [a.equations] at he
  have hr : Ambient.span (i.val + 1) R a.common a.complexGenerators =
      Submodule.span ℂ
        (Set.range (Ambient.taylor (i.val + 1) a.common ∘ a.equationColumn)) := by
    change Submodule.span ℂ (Set.range (Ambient.taylor (i.val + 1) a.common ∘
      Equations.Jet.equations R a.complexGenerators)) =
      Submodule.span ℂ (Set.range ((Ambient.taylor (i.val + 1) a.common ∘
        Equations.Jet.equations R a.complexGenerators) ∘ a.equationColumns))
    rw [a.equationColumns.surjective.range_comp]
  change finrank ℂ (H.jets i).eqs = _
  rw [← he, (Submodule.prodEquiv _ _).finrank_eq, finrank_prod, finrank_bot, add_zero, ← hr]
  rfl

/-- The point charge counts all Taylor monomials in the ordinary
point coordinates, including the constant. -/
theorem point_rank (i : Fin R) :
    (H.costs.jets i).x = finrank ℂ (Ambient.Space ℂ a.pointVariables.α (i.val + 1)) := by
  let := Ambient.finite a.pointVariables.α (i.val + 1)
  have he := (a.commonCoordinates i).finrank_map_eq (H.jets i).point
  rw [a.commonPoint] at he
  change finrank ℂ (H.jets i).point = _
  rw [← he]
  unfold Ambient.point
  rw [(Submodule.prodEquiv _ _).finrank_eq, finrank_prod, finrank_top, finrank_bot, add_zero]

end JetData

/-- On the weight graded of the relative polynomial system, the first
h/2 absolute generators have type (1,0) and the other h/2 have type (0,1).
The weight-zero boundary generator contributes neither index. -/
def symmetricBidegree (ν : Request h d) : ℕ × ℕ :=
  (∑ j : Fin h, if j.val < h / 2 then ν.exp j else 0,
    ∑ j : Fin h, if j.val < h / 2 then 0 else ν.exp j)

/-- Evaluation at zero in the arc marking, on the coefficient space of
the polynomial system. -/
def constantCoefficient (h d : ℕ) : (Request h d → ℂ) →ₗ[ℂ] ℂ :=
  LinearMap.proj (DigitBlocks.origin h d)

/-- Geometric provenance of the Hodge data in Lemma 14.3 (`lem:coefs`).
Each centre has its own untwisted filtration on the coefficient space. The
bidegree multiplicities compare with the symmetric power on the pure
graded pieces. The arc quotient has the filtration induced by
evaluation at zero in the torsion marking. -/
structure HodgeData (S : MarkedWires.Shape) (H : Ranks.Hodge h d R) where
  jets : JetData S H
  absolute_even : Even h
  order_pos : 0 < R
  coefficient : Bool → MHS (Request h d)
  weight : ∀ arc (w : ℤ), (coefficient arc).W w =
    Submodule.span ℂ {f | ∃ ν : Request h d,
      (ν.degree : ℤ) ≤ w ∧ f = Pi.single ν 1}
  types : ∀ arc (p q : ℤ), finrank ℂ ((coefficient arc).piece (p, q)) =
    Nat.card {ν : Request h d // (H.p ν : ℤ) = p ∧ (H.q ν : ℤ) = q}
  symmetricTypes : ∀ p q : ℕ, Nat.card {ν : Request h d // H.p ν = p ∧ H.q ν = q} =
    Nat.card {ν : Request h d // symmetricBidegree ν = (p, q)}
  constant_hodge : ∀ arc, Pi.single (DigitBlocks.origin h d) 1 ∈ (coefficient arc).F 0
  omitted_step : ((coefficient true).F (H.omitted : ℤ)).map (constantCoefficient h d) = ⊤
  omitted_next : ((coefficient true).F ((H.omitted : ℤ) + 1)).map (constantCoefficient h d) = ⊥
  outputVariables : FI
  outputCoordinates : (jets.pointVariables.α ⊕ Unit) ↪ outputVariables.α
  outputColumns : S.output.α ≃ {m : outputVariables.α →₀ ℕ // m.degree < 2 * R - 1}

namespace HodgeData

variable {S : MarkedWires.Shape} {H : Ranks.Hodge h d R}

/-- The quotient on the arc is already generated by the first
weight step. This is the weight-zero contribution in Lemma 14.3. -/
theorem omitted_weight_zero (a : HodgeData S H) :
    ((a.coefficient true).W 0).map (constantCoefficient h d) = ⊤ := by
  apply top_unique
  intro z _
  have hx : Pi.single (DigitBlocks.origin h d) (1 : ℂ) ∈ (a.coefficient true).W 0 := by
    rw [a.weight]
    apply Submodule.subset_span
    exact ⟨DigitBlocks.origin h d, by simp [DigitBlocks.origin, Request.degree], rfl⟩
  refine ⟨z • Pi.single (DigitBlocks.origin h d) 1, Submodule.smul_mem _ _ hx, ?_⟩
  simp [constantCoefficient]

/-- The dormant quotient remains one-dimensional exactly at the
steps through the index recorded by the supplied Hodge data. -/
theorem omitted_flag (a : HodgeData S H) (p : ℤ) :
    ((a.coefficient true).F p).map (constantCoefficient h d) =
      if p ≤ (H.omitted : ℤ) then ⊤ else ⊥ := by
  split_ifs with hp
  · apply top_unique
    rw [← a.omitted_step]
    exact Submodule.map_mono ((a.coefficient true).opposed.antiF hp)
  · apply bot_unique
    rw [← a.omitted_next]
    exact Submodule.map_mono ((a.coefficient true).opposed.antiF (by omega))

/-- The normalized length of an offset-R scalar input with both
indices R and the common dilation of §14.6. -/
def scalarLength (R : ℕ) (right energy : ℝ) : ℝ :=
  2 * (right - (200 * R + energy)) + 2 * R

/-- The diagonal coefficient kernel with marker m₀ + 200j, active
index j and dormant index R+j in degree j, as in Lemma 14.3. -/
def coefficientKernel (h d R : ℕ) (right energy η : ℝ) : ℝ :=
  ∑ _μ : Request h d, ∑ ν : Request h (R - 1),
    (2 * (right - (200 * R + energy + 200 * ν.degree)) +
      2 * ((ν.degree : ℝ) + (1 - η) * R))

/-- The split output has marker 200j and both indices j on degree j. -/
def outputLength (a : HodgeData S H) (right : ℝ) : ℝ :=
  ∑ j : S.output.α,
    (2 * (right - 200 * (a.outputColumns j).val.degree) +
      2 * (a.outputColumns j).val.degree)

/-- Uncharged lengths at an entry of either profile. Here `rawKernel`
is the length of the central presentation kernel before matching the
two coefficient spaces, and `right` is the right endpoint of the
actual band. Lemma 17.1 uses these lengths before applying any test. -/
structure Lengths (a : HodgeData S H) (right energy rawKernel : ℝ)
    (x : RankProfiles.Data) : Prop where
  scalar : x .scalar = scalarLength R right energy
  base : x .base = rawKernel + coefficientKernel h d R right energy (x .eta)
  equations : x .eqs = (Fintype.card S.equations.α : ℝ) * x .scalar
  inputs : x .inputs = (Fintype.card S.inputs.α : ℝ) * x .scalar
  output : x .output = a.outputLength right

end HodgeData

end
end SectionConjecture.LogBound.JointPlan.Centres
