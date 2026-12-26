import SectionConjecture.LogBound.TorusLevels.PriceSequence
import SectionConjecture.LogBound.TorusSelection.GateLists

/-!
# Physical programmes on the shrinking working opens

Sections 12–23.8, Proof-PrescribedRows §5 and Proof-Selection §§4–7.
The table entries belong to the very packets whose selected schedules
are realized. Both directions of every comparison use the original
marked data. The arithmetic accuracy and the cap precede selection.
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

/-- The joint geometric construction of the programmes and their
realizations, §§12–14 and 17–23.8, trrank 268–360, trsync 100–164,
Theorem 19.1 and addendum Statement 9 with errata A-1 and A-3 to A-6.

At each shrinking open prescribe the actual entries with their price
bounds and exhaustive alternatives. Install the matching of negative
H entries as a function of the successful sample. Use the geometric
correspondence at its receiver embedding, extended over windows and
copies, with one choice across strikes and both orders
(Proof-BranchPrograms §5, trchoice 406–421).

At a selected schedule keep a single marked layer. Give the
ordinary products, reference charts,
the geometric input for the two centres and the late native estimates
on the same marked data. The grid layer precedes the choice of
the active exponent. The V reference is per request at infinity.

See Proof-ProbeGrids §§5–6 and Proof-Schedule §4. The probe condition
in the geometric input is for the given products and reference charts.
The ten ranks, the measured profiles, the menu of exponent weights
on the schedule and the full-population error estimate are deduced
separately. **Large, needs further decomposition.** -/
theorem physical_lists :
    ∃ e : Setup l, ∀ r : Stages f e.exponent, ∀ ha : r.Affine, ∀ d R₀ : ℕ, 0 < d → d < R₀ →
      ∃ (V : TorusCharts.Values l.T (Fin (2 * f.π.a))) (F : V.Presentation (fun a : e.Y => a.val))
        (shape : MarkedWires.Shape) (width : ℝ),
      ∀ t₀ : ℕ, 1 ≤ t₀ → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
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
                ∃ (Bc : ℝ) (z : Construction.Regime)
                  (g : TorusLevels.PriceSequence r E B t d e.g.place e.pair L hv le_rfl w),
                  JointPlan.Frame.distanceCap shape width r.window.lambda₀ t₀ ≤ Bc ∧
                  z.ε ≤ ProductDisks.Book.accuracy
                    (PassiveWindows.allowance (δ / 100) Bc / 4 / 2)
                    (5 * Request.count (2 * f.π.a) d) ∧
                  ∀ q : TorusLevels.Selected g.data,
                  ∀ sel, (RowAssembly.Lists.design ha q.costs z).plan.Selected sel →
                  ∀ o₀ : ((RowAssembly.Lists.design ha q.costs z).plan.experiments sel).s.Schedule,
                    g.Realizes q o₀ shape width R₀ t₀ δ Bc := by
  obtain ⟨e, he⟩ := gate_lists (l := l)
  refine ⟨e, fun r ha d R₀ hd hR => ?_⟩
  obtain ⟨V, F, shape, width, h⟩ := he r ha d R₀ hd hR
  refine ⟨V, F, shape, width, fun t₀ ht δ hδ hδ₁ => ?_⟩
  let _ := e.g.number
  let _ := e.g.arch
  obtain ⟨X, η, hη, hX⟩ := h t₀ ht δ hδ hδ₁
  refine ⟨X, η, hη, fun B hXB hBr hv W hw => ?_⟩
  filter_upwards [hX B hXB hBr hv W hw] with J hJ hf
  obtain ⟨N, hN, H, hH, hs⟩ := hJ hf
  refine ⟨N, hN, H, hH, fun s hsN hsH b₀ hb₀ Xp => ?_⟩
  obtain ⟨E₁, hE₁, hE⟩ := hs s hsN hsH b₀ hb₀ Xp
  refine ⟨E₁, hE₁, fun D E t hEf hle hready hinc Hl L hL => ?_⟩
  obtain ⟨U₀, hU⟩ := hE D E t hEf hle hready hinc Hl L hL
  exact ⟨U₀, fun w hw => (hU w hw).lists Xp hinc hL fun _ _ hx => hx.1.2⟩

end
end SectionConjecture.LogBound.TorusSelection
