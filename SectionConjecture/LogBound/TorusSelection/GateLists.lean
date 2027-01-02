import SectionConjecture.LogBound.TorusLevels.PhysicalPrograms
import SectionConjecture.LogBound.TorusSelection.GateChoices
import SectionConjecture.LogBound.TorusSelection.Inputs

/-!
# The joint construction on the shrinking opens

Prescribe the unsigned programmes and install the measured
comparisons on the schedules issued by those very programmes.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusSelection

noncomputable section

open SAV IntermediateField Filter Topology
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV Marking AffinePackets Fibres SmallDivision
open Counterexample.Coordinates.Prepared

attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Algebra.IsAlgebraic ℚ k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {l : o.Charts f.π.toProjector}

open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open Counterexample.Original.Charts
open AV.Local Vertical.Coefficients RowAssembly
open Counterexample Counterexample.Coordinates
open MarkedSelection TorusCharts MarkedTransfer Vertical Division

/-- **The marked gate blocks and their joint geometric realization.**
Sections 12–14, 17–23.8, trmark 193–220, 437–483, trchoice 348–405,
trmean 190–268, trperiod 1176–1183, trsync 100–164, addendum Statement 9
and Proposition 15 with errata A-1 and A-3 through A-6.

Fix the shape and width before time and accuracy. At the indicated
shrinking opens choose the full cap, clipping constants and the unsigned
programmes. Supply the estimates at the ordinary and arc depths, and
the two readings on every active H slice. Use the common open of the
conjugate charts for the trace, with one perturbation chart over the
base. Install the receiver matching on the whole marked fibres as a
function of the successful sample, before selection. Keep it fixed
across orders and strikes, repeated identically on copies.

After selection use the actual issued positions and centres. On one measured layer give the lifts,
displays, product caps and ray bounds, the two centre calculations and
the late native comparisons at those same distances.

The fixed-mode availability tests include zero and one. Only the
programmes from mode two are used on the late amplitude sequence.
The replica index in the native comparison is a separate parameter.
See Proof-PrescribedRows §§1–9, Proof-Selection §§4–7,
Proof-BranchPrograms §5 and Proof-GroundFields §4.
**Large, needs further decomposition.** -/
theorem gate_lists :
    ∃ e : Setup l, ∀ r : Stages f e.exponent, ∀ ha : r.Affine, ∀ d R₀ : ℕ, 0 < d → d < R₀ →
      ∃ (V : TorusCharts.Values l.T (Fin (2 * f.π.a))) (F : V.Presentation (fun a : e.Y => a.val))
        (shape : MarkedWires.Shape) (width : ℝ),
      ∀ t₀ : ℕ, 1 ≤ t₀ → ∀ δ : ℝ, ∀ hδ : 0 < δ, δ ≤ 1 →
      letI := e.g.number
      letI := e.g.arch
      ∃ (X : Finset l.T.R) (η : ℝ), 0 < η ∧
        ∀ B : Disk l.T ℂ_[p], X ⊆ B.s → B.r < η → ∀ hv : V.Fits B,
        ∀ W : Patch e.T (PadicAlgCl p), ∀ hw : Nested W B,
        ∀ᶠ J : Finset (PadicAlgCl p) in atTop, FiniteDimensional ℚ_[p] (field ℚ_[p] J) →
          ∃ N : ℕ, 0 < N ∧ ∃ H ∈ 𝓝 l.zero,
            ∀ s : l.Multiple, N ∣ s.M → s.tuple ∈ H →
            ∀ b₀ : LocalData W (fun z : e.Y => z.val) J s,
              (∀ n j, TorusCharts.input hv hw b₀ n j ∈ field ℚ_[p] J) →
            ∀ Xp : MarkedAgreement.Plan s c e.A,
              ∃ E₁ : IntermediateField f.π.F ℂ_[p], FiniteDimensional f.π.F E₁ ∧
              ∀ (D : s.Ring c) (E : IntermediateField f.π.F ℂ_[p]) (t : ℕ),
                FiniteDimensional f.π.F E → E₁ ≤ E → RowAssembly.Ready r E B t D →
                Xp.Included E →
              ∀ (Hl : D.ListOnOpen (fun z : e.Y => z.val) e.A.rate e.A.field e.A.exponent)
                (L : RationalRows.ListBound Hl (F.slots e.Y f.π.a)), Contains E L.ground.field →
              ∃ U₀ : ℕ → MarkedSelection.Opens D,
                let O := fun j => OrdinaryLevels.refineOpens Xp Hl (U₀ j)
                ∀ w : ∀ j, MarkedSelection.Working (O j),
                (∀ S ∈ 𝓝 (0 : (model f.π.A).pt (base f.π.F ℂ)), ∀ᶠ j in atTop, (w j).U ⊆ S) →
                TorusLevels.PhysicalPrograms ha E B t d e.g.place e.pair L hv le_rfl w
                  shape width R₀ t₀ hδ := by
  letI := OAI.AlgebraicGeometry.ZilberPink.Tangent.Edge.current
  obtain ⟨e⟩ := setup l
  exact Coverage.target_of_calibrated_rules e fun O integral a₀ one {ε} hε {a} {n} w original =>
    Coverage.calibrated_rules O integral a₀ one hε w original

end
end SectionConjecture.LogBound.TorusSelection
