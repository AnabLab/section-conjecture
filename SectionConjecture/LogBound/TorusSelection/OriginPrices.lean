import SectionConjecture.LogBound.TorusSelection.ModelSite
import SectionConjecture.LogBound.MarkedCentres.ChangeConstants
import SectionConjecture.LogBound.TraceCharts.SeedRooms
import SectionConjecture.LogBound.TraceCharts.SeedRoute

/-!
# One origin price for all labels of a packet

Trchoice 94–101, 247–255. The model field fixes the central bases of
all seeds on every origin lift. Changing a label can permute individual
marked frames, but leaves the chart on which all markings are priced
unchanged at every level.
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
open AffinePackets.Graph.Extensions TorusExpansion.Interpolation

variable {z : LocalAt u}
  {C : ArcChart l (fun g : e.Y => g.val)} {r : (Centre.Paths.jointPaths Dᵣ).OnCover sᵣ zᵣ σᵣ}
  {Ls : SeedLines r} {F : Ls.Frames Λ} {Menus : SeedMenus (e := e) r}
  [Finite ϑ] [Algebra f.π.F ℂ] {q : WorkingAt z} {C₀ : ℕ}

open MarkedDraws
attribute [local instance] Packet.ground Packet.tower

namespace ModelCert

variable (M : ModelCert r C Ls F Menus C₀ q)
    {j i : ℕ}
    {P : Packet a.r q.E q.D z.B (OrdinaryLevels.refineOpens q.Xp q.Hl (q.U₀ j)).W
      q.t i (q.w j).w.q}
    (Ce : ∀ ℓ : P.Label, MarkedCentres.Centre P ℓ q.Hl)
    (g : qbar ≃ₐ[ℚ] qbar) (ℓ ℓ₀ : P.Label)
    (t : ϑ) (x₀ : Sol r.P.zeroPoint (r.P.Cover Bᵣ.ring))

local notation "X₀" => seedSpread Ls F t

private theorem fixed_centre {A : Type} [CommRing A] (π : A →+* k) {α β : k →+* qbar}
    (G : qbar →+* qbar) (E : IntermediateField ℚ k)
    (ch : ∃ h : k ≃+* k, (∀ x ∈ E, h x = x) ∧ β.comp h.toRingHom = α)
    (hf : ∀ h : k ≃+* k, (∀ x ∈ E, h x = x) → h.toRingHom.comp π = π) :
    (G.comp α).comp π = (G.comp β).comp π := by
  obtain ⟨h, hh, eq⟩ := ch
  rw [← eq]
  apply RingHom.ext
  intro i
  exact congrArg (G.comp β) (DFunLike.congr_fun (hf h hh) i)

set_option maxHeartbeats 550000 in
include M in
/-- The coefficient change between two labels fixes the central base of
the seed. The whole proof takes place at the given lift. -/
theorem origin_base :
    (X₀).atLift (g.symm.toRingEquiv.toRingHom.comp (Ce ℓ).ext.toQ) x₀ =
      (X₀).atLift (g.symm.toRingEquiv.toRingHom.comp (Ce ℓ₀).ext.toQ) x₀ := by
  let : FiniteDimensional ℚ M.site.Q.ground.F := M.site.Q.ground.finite
  have spec := (Ls.joint_field f.π.toProjector M.site.Q.ground.F).choose_spec.2.2
  have fixed := spec.choose_spec.2.choose_spec
  exact fixed_centre (x₀.toRingHom.comp (Ls.coverBase t)) g.symm.toRingEquiv.toRingHom _
    (MarkedCentres.change_constants Ce M.contains_seeds ℓ ℓ₀) fun h hh =>
      fixed.2.1 h (fun x hx => hh x (fixed.1 x hx)) t x₀

variable {n : ℕ} {e₀ : ℕ+} (hn : 1 ≤ n)
    (he : Nat.card (GL (F.frames t).I (ZMod (2 ^ n))) ∣ e₀.val)

include M in
/-- Both charts use the same level, reduction and product order. -/
theorem origin_chart :
    (((X₀).levelAt (g.symm.toRingEquiv.toRingHom.comp (Ce ℓ).ext.toQ) x₀
        (Ls.line t).cusp_mem ((F.frames t).level n) ((F.frames t).reduces le_rfl hn)).withOrder e₀ he) =
    (((X₀).levelAt (g.symm.toRingEquiv.toRingHom.comp (Ce ℓ₀).ext.toQ) x₀
        (Ls.line t).cusp_mem ((F.frames t).level n) ((F.frames t).reduces le_rfl hn)).withOrder e₀ he) :=
  congrArg ((Ls.line t).seedMarked (F := F.frames t) (e := e₀) he le_rfl hn)
    (M.origin_base Ce g ℓ ℓ₀ t x₀)

open MovingGates

include M in
/-- The ink chosen at one label works for every marking at any other
label. No identification of individual sheet numbers is required. -/
theorem origin_lit {w : Ink (SeedLine.seedCoords (Ls.line t) (F.frames t) 1).Var}
    {b : ℕ} {Y : Type} (js : Fin (b + 1) → Jᵣ t) (sh : Fin (b + 1) → Equiv.Perm Y)
    (lit : ∀ γ : ((X₀).route js sh).Markings
      (((X₀).levelAt (g.symm.toRingEquiv.toRingHom.comp (Ce ℓ₀).ext.toQ) x₀
        (Ls.line t).cusp_mem ((F.frames t).level n) ((F.frames t).reduces le_rfl hn)).withOrder e₀ he)
        (SeedLine.seedCoords (Ls.line t) (F.frames t) 1), Lit w ((X₀).route js sh) γ) :
    ∀ γ : ((X₀).route js sh).Markings
      (((X₀).levelAt (g.symm.toRingEquiv.toRingHom.comp (Ce ℓ).ext.toQ) x₀
        (Ls.line t).cusp_mem ((F.frames t).level n) ((F.frames t).reduces le_rfl hn)).withOrder e₀ he)
        (SeedLine.seedCoords (Ls.line t) (F.frames t) 1), Lit w ((X₀).route js sh) γ := by
  rw [M.origin_chart Ce g ℓ ℓ₀ t x₀ hn he]
  exact lit

end ModelCert
end Coverage
end
end SectionConjecture.LogBound.TorusSelection
