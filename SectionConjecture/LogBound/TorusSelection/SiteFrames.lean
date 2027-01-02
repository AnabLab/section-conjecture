import SectionConjecture.LogBound.TorusSelection.LocalSite
import SectionConjecture.LogBound.TraceCharts.SeedFrameEstimates

/-!
# The frame estimates of a seed site, at the order of the site

Trperiod 982–1013 and trchoice 34–60. `SeedLines.frame_estimates` gives the bounds of
`SeedLines.FrameEstimates` on the pair chart with a cutoff of its own for the exponent at `p`.
The ordered trace comparison (`MarkedCentres.ordered_seed_trace`) needs them with a cutoff
below the order of the interpolation, which at a seed site is `site.ord`.

Only one clause of `FrameEstimates` mentions the exponent: the slope at `p` of the ink at the
origin. The pair prices of the site (`SeedSite.prices`) have that clause at `site.ord`, with
the same ink as their route clause, so they give the half at the origin at every exponent from
`site.ord` on. The common half, on the compact, does not mention the exponent and comes from
`frame_estimates` at a larger one. The two inks may differ.

Part of #2920 (`HReading.trace_at_packet`).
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

namespace Coverage

open TorusLevels OAI.NumberTheory.Transcendence.Groups
open scoped Classical

variable {e : Setup l}

variable {a : StageAt e} {u : RegisterAt a}

open TorusExpansion TorusSamples
open OAI.NumberTheory.Transcendence.Arith
open Marking AGp.Mark JointPlan PeriodBoxes Sampling
open TraceCharts
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open Polynomial MarkedCentres
open TorusCharts MarkedCharts LevelTorsors LegendreBlock
open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily Transport
open LocalSplitting Receiver Receiver.Pullback
attribute [local instance] PairPatch.ring PairPatch.alg
variable {nᵣ Nᵣ : ℕ} {Vᵣ : Universal (Projection.Geometry.target f.π.toProjector) nᵣ}
  {Uᵣ : ScalarOpen Vᵣ.family}
  {Kᵣ Lᵣ : Type} [Field Kᵣ] [Field Lᵣ] [Algebra (MvPolynomial (Fin nᵣ) Uᵣ.C.R) Kᵣ]
  [Algebra Kᵣ Lᵣ] {Bᵣ : TorusCharts.Centre Uᵣ Nᵣ Kᵣ Lᵣ}
  {ϑ : Type} {Jᵣ Iᵣ Hᵣ : ϑ → Type} {Dᵣ : ∀ t, Bᵣ.Paths (Jᵣ t) (Iᵣ t) (Hᵣ t)}
  {σᵣ : k →+* ℂ} {sᵣ : Vᵣ.family.Normalized l.T} {ιᵣ : Type} {zᵣ : ιᵣ → l.T.R}

variable {Λ : Type}
open MarkedDraws AffinePackets.Graph.Extensions TorusExpansion.Interpolation
attribute [local instance] Packet.ground Packet.tower

variable {z : LocalAt u}
  {C : ArcChart l (fun g : e.Y => g.val)} {r : (Centre.Paths.jointPaths Dᵣ).OnCover sᵣ zᵣ σᵣ}
  {Ls : SeedLines r} {F : Ls.Frames Λ} {Menus : SeedMenus (e := e) r}

open MovingGates SeedEstimates VolumeComparison Puiseux

attribute [local instance] JointPlan.Centres.fibreFintype

variable {C₀ : ℕ} (s : SeedSite r C Ls F Menus C₀ z)

variable [Fintype ϑ] [∀ t, Fintype (Jᵣ t)] [∀ t, Nonempty (Jᵣ t)]

set_option maxHeartbeats 400000 in
/-- **The frame estimates at the order of the site** (trperiod 982–1013). On a compact `D₁`
of the pair chart of the site, the bounds of `FrameEstimates` at bottom level `1` and the prime
`p` hold with the cutoff `s.ord`: the half at the origin is `s.prices`, whose slope at `p` is at
`s.ord`, and the common half is `SeedLines.frame_estimates`. The constants are those of
`frame_estimates` plus the archimedean bounds `s.pD`, `s.pR` of all seeds. -/
theorem SeedSite.frame_estimates (hC₀ : 0 < C₀)
    {k₀ : Type} [Field k₀] [Algebra k₀ s.patch.A] {σ₀ : k₀ →+* ℂ}
    {D₁ : Set (Sol σ₀ s.patch.A)} (hD : IsCompact D₁)
    {Y₁ : Type} [Fintype Y₁] (η : s.S.b.J ⊕ s.S.b.J → Option Y₁) :
    ∃ D₀ K₀ : ℝ, 0 ≤ D₀ ∧ 0 ≤ K₀ ∧
      Ls.FrameEstimates F.frames s.patch.plus.toRingHom s.right.args s.right.etale
        s.patch.atOrigin (OverSpread.pair_zero (C := r) s.patch) η 1 D₁ ⟨p, Fact.out⟩
        D₀ K₀ s.ord C₀ := by
  have hp : p ≠ 2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr x.odd) even_two
  obtain ⟨D₀, K₀, c₀, hD₀, hK₀, est⟩ := Ls.frame_estimates F.frames s.patch.plus.toRingHom
    s.right.args s.right.etale s.patch.atOrigin (OverSpread.pair_zero (C := r) s.patch) η 1
    (p₁ := ⟨p, Fact.out⟩) hp hD C₀ hC₀
  have sumD : 0 ≤ ∑ t, s.pD t := Finset.sum_nonneg fun t _ => s.hpD t
  have sumR : 0 ≤ ∑ t, s.pR t := Finset.sum_nonneg fun t _ => s.hpR t
  refine ⟨D₀ + ∑ t, s.pD t, K₀ + ∑ t, s.pR t, add_nonneg hD₀ sumD, add_nonneg hK₀ sumR, ?_⟩
  intro i R F' X₀ W b h₀ hb c' hc e₀ he₀ hd₀ χ x q' va vb ha hb' τ hτ q M M'
  have common := est i h₀ hb (max c₀ c') (le_max_left _ _) e₀ he₀ hd₀ χ x q' va vb ha hb' τ hτ
  obtain ⟨w₁, w', -, lit', -, arch', -, lifts'⟩ := common
  have price := s.prices i χ ((F.frames i).level b) ((F.frames i).reduces h₀ hb) e₀ he₀ hd₀
  obtain ⟨w, -, every⟩ := price
  have here := every x
  obtain ⟨-, lit, arch, lifts⟩ := here
  have hM : M = (X₀.levelAt χ x R.cusp_mem (F'.level b) (F'.reduces h₀ hb)).withOrder e₀ he₀ :=
    (congrArg (fun z : r.P.Cover Bᵣ.ring →+* qbar =>
      R.seedMarked he₀ h₀ hb (z.comp R.coverBase)) ha).trans
      (R.seedMarked_atLift he₀ h₀ hb χ x)
  have one : s.pD i ≤ ∑ t, s.pD t :=
    Finset.single_le_sum (fun t _ => s.hpD t) (Finset.mem_univ i)
  have two : s.pR i ≤ ∑ t, s.pR t :=
    Finset.single_le_sum (fun t _ => s.hpR t) (Finset.mem_univ i)
  refine ⟨w x, w', ?_, lit', (arch τ).trans (le_add_of_nonneg_of_le hD₀ one),
    arch'.trans (le_add_of_nonneg_right sumD), fun f₀ => ⟨?_, fun o ho => ?_⟩,
    fun f₁ => (lifts' f₁).trans (le_add_of_nonneg_right sumR)⟩
  · rw [hM]
    exact lit
  · exact (lifts f₀ _).1.trans (le_add_of_nonneg_of_le hK₀ two)
  · exact ((lifts f₀ o).2 ho).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc)
      (Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)))

end Coverage
end
end SectionConjecture.LogBound.TorusSelection
