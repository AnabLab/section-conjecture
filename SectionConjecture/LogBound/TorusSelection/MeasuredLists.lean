import SectionConjecture.LogBound.TorusSelection.Inputs
import SectionConjecture.LogBound.TorusSelection.PhysicalLists
import SectionConjecture.LogBound.CatalogueLevels.MeasuredLeaf
import SectionConjecture.LogBound.CatalogueLevels.CentralFrame

/-!
# The lists with measured leaves: the reduction of `jointInputs`

Sections 12–23. `measured_lists` is a fixed-presentation variant of the prefix of
`TorusSelection.inputs`, ending in the field comparisons on the grid at measured leaves
(`CatalogueLevels.OnGridLeaf`). It gives the conclusion of `TorusSelection.inputs` through the
proved consumers `OnGridLeaf.onGrid`, `TorusSelection.requirements` and
`TorusSelection.use_requirements` (`inputs_of_measured`).
-/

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

/-- **The prescribed lists with their central frames and full displays.** §§12–14, 17–23,
Lemma 17.1 (`lem:table`), Theorem 19.1 (`thm:pair5`), trsync.tex 100–164, Appendix A
(`eq:realucal`), addendum Statement 9 and Proposition 15 with errata A-1, A-3 through A-6.

Choose the common shape and width before time and accuracy, then the marked programs
and regime before selection. On each actual schedule use one outer ultrafilter. The
samples of the central frame and the complex charts must read the same distances on
the retained lifts, up to the stated errors. The full readings on the other lifts need
only have bounded error. Require the late comparisons at the single tolerance δ/100.

The frame and chart choices must be made together. The hypotheses of `Frame.Samples`
alone impose no realization of the full operand lists. Conversely a book of arbitrary
good charts need not realize the product and reference distances of the marked layer.
See `Proof-Selection` §§4–7, `Proof-ProbeGrids` §§5–6 and `Proof-Schedule` §§1, 4–5.
**Large, needs further decomposition.** -/
theorem central_lists :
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
                ∃ P : ∀ j, TorusLevels.ListData r E B t d e.g.place e.pair L hv le_rfl (w j),
                ∃ z : Construction.Regime, ∀ q : TorusLevels.Selected P,
                  ∀ sel, (RowAssembly.Lists.design ha q.costs z).plan.Selected sel →
                  ∀ o₀ : ((RowAssembly.Lists.design ha q.costs z).plan.experiments sel).s.Schedule,
                  Nonempty (CatalogueLevels.CentralFrame o₀ shape width
                    r.window.lambda₀ R₀ t₀ δ) := by
  obtain ⟨e, he⟩ := physical_lists (l := l)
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
  refine ⟨U₀, fun w hw => ?_⟩
  obtain ⟨Bc, z, g, hB, hz, h⟩ := hU w hw
  exact ⟨g.data, z, fun q sel hsel u => (h q sel hsel u).central hδ hB hz⟩

/-- **The lists with measured leaves** (Sections 12–23: Proposition 12.1, Lemma 12.2, Lemma 17.1
(`lem:table`), Theorem 19.1 (`thm:pair5`), (21.1), (23.1)–(23.3), §23.8; addendum (W1),
Statement 9 (`st:191`); Propositions 15–16, Appendices A–C, errata A-1 and A-3).

This is a fixed-presentation variant of the prefix of `TorusSelection.inputs`, which quantifies
over every presentation. The setup `e`, the presentation `F` of the torus graph and the bands
are chosen once, before `t₀` and `δ`. Then come the local requirements of `Nearby` and
`OnExtensions`, and the lists `P` of §23.8 on marked points, as in `TorusLevels.ConstructionAt`.
For one regime and every selected list, schedule and thermal series, the statement ends in the
field comparisons on the grid with measured leaves (`CatalogueLevels.OnGridLeaf`) in place of
`OnGrid`.

Take the common and arc formats from the chosen shape. The same central frame supplies
the rank tests and the measured comparisons for every auxiliary grid on the schedule
(`CentralFrame.scheduleLeaf` and `ScheduleLeaf.onGridLeaf`). -/
theorem measured_lists :
    ∃ e : Setup l, ∀ r : Stages f e.exponent, ∀ ha : r.Affine, ∀ d R₀ : ℕ, 0 < d → d < R₀ →
      ∃ (V : TorusCharts.Values l.T (Fin (2 * f.π.a))) (F : V.Presentation (fun a : e.Y => a.val))
        (bands : Realization.Bands),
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
                ∃ P : ∀ j, TorusLevels.ListData r E B t d e.g.place e.pair L hv le_rfl (w j),
                ∃ z : Construction.Regime, ∀ q : TorusLevels.Selected P,
                  ∃ N l₀ : ℕ, 1 ≤ N ∧
                  ∀ sel, (RowAssembly.Lists.design ha q.costs z).plan.Selected sel →
                  ∀ o₀ : ((RowAssembly.Lists.design ha q.costs z).plan.experiments sel).s.Schedule,
                  ∀ Vs : ThermalSamples.Series o₀,
                    CatalogueLevels.OnGridLeaf o₀ bands r.window.lambda₀ R₀ t₀ N l₀ δ Vs := by
  obtain ⟨e, he⟩ := central_lists (l := l)
  refine ⟨e, fun r ha d R₀ hd hR => ?_⟩
  obtain ⟨V, F, shape, width, h⟩ := he r ha d R₀ hd hR
  refine ⟨V, F, ⟨shape.format width, shape.format width⟩, fun t₀ ht δ hδ hδ₁ => ?_⟩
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
  refine ⟨U₀, fun w hw => ?_⟩
  obtain ⟨P, z, hP⟩ := hU w hw
  refine ⟨P, z, fun q => ⟨1, 0, le_rfl, fun sel hsel o₀ Vs => ?_⟩⟩
  obtain ⟨a⟩ := hP q sel hsel o₀
  exact (a.scheduleLeaf r.window.positive).onGridLeaf Vs

/-- The conclusion of `TorusSelection.inputs` from `measured_lists`, through the proved consumers
`CatalogueLevels.OnGridLeaf.onGrid`, `requirements` and `use_requirements`. -/
theorem inputs_of_measured (hm : m ≤ f.π.a) :
    ∃ C₁ : ℕ, ∀ r : Stages f C₁, ∀ ha : r.Affine,
      ∀ d R₀ : ℕ, 0 < d → d < R₀ → ∃ (bands : Realization.Bands) (ε : ℝ),
        0 < ε ∧ ∀ t₀ : ℕ, 1 ≤ t₀ → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
          JointInputs.Inputs l ha bands ε d R₀ t₀ δ := by
  obtain ⟨e, hlists⟩ := measured_lists (l := l)
  refine ⟨e.exponent, fun r ha d R₀ hd hR => ?_⟩
  obtain ⟨V, F, bands, hV⟩ := hlists r ha d R₀ hd hR
  refine ⟨bands, r.window.lambda₀, r.window.positive, fun t₀ ht δ hδ hδ₁ => ?_⟩
  have hN : Nearby ha e.g e.pair bands r.window.lambda₀ d R₀ t₀ δ (A := e.A) le_rfl F := by
    let _ := e.g.number
    let _ := e.g.arch
    obtain ⟨X, η, hη, hX⟩ := hV t₀ ht δ hδ hδ₁
    refine ⟨X, η, hη, fun B hXB hBr hv W hw => ?_⟩
    filter_upwards [hX B hXB hBr hv W hw] with J hJ hf
    obtain ⟨N, hN, H, hH, hs⟩ := hJ hf
    refine ⟨N, hN, H, hH, fun s hsN hsH b₀ hb₀ Xp => ?_⟩
    obtain ⟨E₁, hE₁, hE⟩ := hs s hsN hsH b₀ hb₀ Xp
    refine ⟨E₁, hE₁, fun D E t hEf hle hready hinc Hl L hL => ?_⟩
    obtain ⟨U₀, hU⟩ := hE D E t hEf hle hready hinc Hl L hL
    refine ⟨U₀, fun w hw => ?_⟩
    obtain ⟨P, z, hP⟩ := hU w hw
    refine ⟨P, z, fun q => ?_⟩
    obtain ⟨N', l₀, hN', hq⟩ := hP q
    exact ⟨N', l₀, hN', fun sel hsel o₀ Vs => (hq sel hsel o₀ Vs).onGrid⟩
  exact use_requirements e.T ha e.g bands _ d R₀ t₀ δ hm
    (requirements ha e.g e.pair bands _ d R₀ t₀ δ (A := e.A) le_rfl F hN)

end

end SectionConjecture.LogBound.TorusSelection
