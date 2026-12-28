import SectionConjecture.LogBound.TorusSelection.LocalSite
import SectionConjecture.LogBound.TorusExpansion.SeedEvent
import SectionConjecture.LogBound.MarkedCharts.SeedOrders

/-!
# Simultaneous receiver events on each of the selected opens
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

variable [NumberField f.π.F] [Algebra f.π.F ℂ] {z : LocalAt u}
  {C : ArcChart l (fun g : e.Y => g.val)} {r : (Centre.Paths.jointPaths Dᵣ).OnCover sᵣ zᵣ σᵣ}
  {Ls : SeedLines r} {F : Ls.Frames Λ} {Menus : SeedMenus (e := e) r}
  [Fintype ϑ] [Nonempty ϑ] [∀ t, Fintype (Jᵣ t)] [∀ t, DecidableEq (Jᵣ t)]
  [Module.Finite (Localization.Away r.P.d) (r.P.Cover Bᵣ.ring)]
  [Module.Free (Localization.Away r.P.d) (r.P.Cover Bᵣ.ring)] [Nontrivial (r.P.Cover Bᵣ.ring)]

set_option linter.unusedSectionVars false in
/-- A single threshold on this open gives the conjugation and reference
points for a whole packet before the events and root orders are observed. -/
theorem SeedSite.receivers
    (s : SeedSite r C Ls F Menus (SeedFrames.bottomProduct F.frames 1).val z)
    (q : WorkingAt z) (hF : TorusCharts.Contains q.E s.Q.ground.F) (j : ℕ) :
    ∀ᶠ i in atTop,
      ∀ (P : Packet a.r q.E q.D z.B (OrdinaryLevels.refineOpens q.Xp q.Hl (q.U₀ j)).W
          q.t i (q.w j).w.q) (Ce : ∀ l : P.Label, MarkedCentres.Centre P l q.Hl),
      ∃ g : qbar ≃ₐ[ℚ] qbar, (∀ l x, g (s.Q.ground.φ x) = (Ce l).ext.toQ x.val) ∧
      (∀ l, ∃ hdv : IsUnit ((Ce l).g.q (a.r.level i) r.P.d),
        CommonPointsAt s.patch ((Ce l).g.q (a.r.level i))
          (g.symm.toRingEquiv.toRingHom.comp (Ce l).ext.toQ) hdv) ∧
      ∀ l (μ : Fin (2 * f.π.a) → ℤ) (w : qbar →+* ℂ_[p]),
        w.comp (subq P.point.C.sample.s.L) ∈ P.readings.event l μ →
        SeedEvent Ls s.patch s.right s.Y a.r P Ce g l μ w s.R₀' s.ε s.δ'
          F.frames (fun _ => 1) (fun _ => le_rfl) (SeedFrames.bottomProduct F.frames 1).val := by
  have hP := seed_inputs (E := q.E) (Dg := q.D)
    (W := (OrdinaryLevels.refineOpens q.Xp q.Hl (q.U₀ j)).W) (H := q.Hl) Ls s.patch s.Y a.r
    (R₀ := s.R₀') (ε := s.ε) (δ := s.δ')
    (η := min z.δ (s.S.b.uniform_eq e.gen ℂ_[p]).choose) s.hε s.hγ (a.hd.trans a.hR) s.mem
    (den_pos e.T) s.den s.tail q.Xp q.included (fun _ hx => hx.1.2) hF s.right s.centered
    e.gen s.sep (min_le_right _ _) F.frames (fun _ => 1) (fun _ => le_rfl)
    (SeedFrames.bottomProduct F.frames 1).pos
    (fun t => SeedFrames.dvd_bottomProduct F.frames 1 t)
    (fun t => ⟨s.d t, s.j t, s.pK t, s.pF t, s.pD t, s.pR t, s.R₀', s.ord, le_rfl, s.prices t⟩)
  filter_upwards [hP] with i hi
  intro P Ce
  exact hi P Ce

end Coverage
end
end SectionConjecture.LogBound.TorusSelection
