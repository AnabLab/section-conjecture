import SectionConjecture.LogBound.TorusSelection.ModelSite
import SectionConjecture.LogBound.TraceCharts.GrowthCover
import SectionConjecture.LogBound.TraceCharts.SeedGates

/-!
# One radius constant on the model of the seed site

The two ground cuts and the cover determine the constant before the choice of
a working box. All period coordinates are allowed in the common growth predicate.
The discs for a given depth are indexed by the base point of the raw ticket.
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
variable [Algebra f.π.F ℂ]

open TorusExpansion TorusSamples PeriodBoxes
open TraceCharts Projection.Geometry AlgebraicGeometry
open InverseChart LocalSplitting.Receiver Pullback Vertical.Family

attribute [local instance] PairPatch.ring PairPatch.alg Requirements.fin
variable {nᵣ Nᵣ : ℕ} {Vᵣ : Universal (Projection.Geometry.target f.π.toProjector) nᵣ}
  {Uᵣ : ScalarOpen Vᵣ.family}
  {Kᵣ Lᵣ : Type} [Field Kᵣ] [Field Lᵣ] [Algebra (MvPolynomial (Fin nᵣ) Uᵣ.C.R) Kᵣ]
  [Algebra Kᵣ Lᵣ] {Bᵣ : TorusCharts.Centre Uᵣ Nᵣ Kᵣ Lᵣ}
  {ϑ : Type} {Jᵣ Iᵣ Hᵣ : ϑ → Type} {Dᵣ : ∀ t, Bᵣ.Paths (Jᵣ t) (Iᵣ t) (Hᵣ t)}
  {σᵣ : k →+* ℂ} {sᵣ : Vᵣ.family.Normalized l.T} {ιᵣ : Type} {zᵣ : ιᵣ → l.T.R}
  {Λ : Type}
  {r : (Centre.Paths.jointPaths Dᵣ).OnCover sᵣ zᵣ σᵣ} {C : ArcChart l (fun g : e.Y => g.val)}
  {Ls : SeedLines r} {F : Ls.Frames Λ} {Menus : SeedMenus (e := e) r} {C₀ : ℕ}
  {z : LocalAt u}

namespace ModelCert

variable [Fintype ϑ] [∀ t, Finite (Jᵣ t)] {q : WorkingAt z}
    (h : ModelCert r C Ls F Menus C₀ q)

set_option maxHeartbeats 400000 in

/-- All frames of the installed model use the same initial radius on the
actual translated cover. The first cut of the model is its target cut. -/
theorem seed_discs :
    ∃ H₀ ≥ (1 : ℝ), ∃ P₀ : ∀ t, ℝ → ((Ls.line t).M.D.R →+* ℂ) → Prop,
      (∀ t, Growth (P₀ t)) ∧
      ∀ L₀ ≥ (0 : ℝ), ∃ disc : Ls.Discs,
        ∀ χ, overPeriod h.site.Dp.q
          ((h.site.requirements.prependCut h.U).prependCut h.V).cuts
          (x.positive.trans_le f.dimension)
          (periodProjection (targetCart f.π.toProjector) r) L₀ χ →
        ∀ t, (Ls.line t).seedDiscAt H₀ L₀ χ (disc t χ) ∧
          ∀ s : ℂ, ‖s‖ < Real.exp (-H₀ * (1 + L₀)) → P₀ t L₀ (disc t χ s) :=
  Ls.exists_discs F.frames
    (growth_periodProjection (targetCart f.π.toProjector) r h.site.Dp.q
      ((h.site.requirements.prependCut h.U).prependCut h.V).cuts
      (x.positive.trans_le f.dimension) none (incl_isIntegral f.π.toProjector) h.target)

end ModelCert
end Coverage
end
end SectionConjecture.LogBound.TorusSelection
