import SectionConjecture.LogBound.TraceCharts.SeedShotFamily
import SectionConjecture.LogBound.MovingGates.CommonChange
import SectionConjecture.LogBound.LocalSplitting.ReceiverPrice
import SectionConjecture.LogBound.TraceCharts.OrderedSheets

/-!
# The common shot at the priced point

Trchoice 34–60. Use the ink reserved for this lift on every translated
sheet over it. The bound for the change of variables uses the inverse
at the same lift. On the common list there is no truncation charge.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open Filter Topology Metric Polynomial InternalSheets MovingGates
open Real (exp)

open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors LegendreBlock
open SampleDisc VolumeComparison Puiseux
open scoped TensorProduct Classical

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} {σ : k →+* ℂ} {O : OriginChart G}
  {s : V.family.Normalized O} {ι : Type} {z : ι → O.R}

open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily Transport
open Arith LocalSplitting FullRows Specialize EndpointBase

namespace SeedLines

variable {S : Type} {J I H : S → Type} {D : ∀ t, B.Paths (J t) (I t) (H t)}
  {C : (Centre.Paths.jointPaths D).OnCover s z σ} (a : SeedLines C)
  (F : ∀ t, SeedFrames (a.line t).cage.W)
  [Fintype S] (levels : S → ℕ)
  (e₀ : ℕ+) (he₀ : ∀ i, Nat.card (GL (F i).I (ZMod (2 ^ levels i))) ∣ e₀.val)

variable [DecidableEq S] [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]

variable {b₀ : ℕ}
  (u : AtOrder.joint a F levels e₀ he₀ →+* qbar)
  (i : S) (h₀ : 1 ≤ b₀) (hi : b₀ ≤ levels i)

local notation "U₀" => SeedLine.seedCoords (a.line i) (F i) b₀
local notation "X₀" => SeedLine.spread (a.line i) (SeedFrames.level (F i) b₀)

open Receiver
open SeedEstimates.ArchSlice (Wire)
open HodgeBounds.FourierGates (PrescribedBranch)
open HodgeBounds.CompositeHeights (Airy)

variable {k₁ A₁ X₁ I₁ : Type} [Field k₁] [CommRing A₁] [Algebra (MvPolynomial X₁ k₁) A₁]
  [Algebra.Etale (MvPolynomial X₁ k₁) A₁] [Fintype I₁] {p₁ : A₁ →+* qbar}
  {η : X₁ → Option I₁} (L₁ : Receiver.Lift k₁ p₁ η) (π : C.P.Cover B.ring →+* A₁)
  {J₁ : Type} [Fintype J₁] {E₁ : IntermediateField ℚ qbar} {d₁ : Axes J₁}

section Reference

variable {A Γ : Type} [CommRing A] [Algebra A (C.P.Cover B.ring)] [Fintype Γ] [Nonempty Γ]
  (b : A →+* k) (χ : k →+* qbar) (g : qbar ≃ₐ[ℚ] qbar)
  (r : MarkingOrder Γ (fun y : Sol b (C.P.Cover B.ring) =>
    Sol y.toRingHom (AtOrder.joint a F levels e₀ he₀)))
  (pt : Sol b (C.P.Cover B.ring) → A₁ →+* qbar)

omit [Fintype S] [DecidableEq S] [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)] in
/-- All the marks above this lift use the centre chosen before the event
pairing. The reference comparison on the whole cover suffices. -/
theorem common_shot_base
    (href : ∀ o, (pt o).comp π =
      (g.symm.toRingEquiv.toRingHom.comp χ).comp o.toRingHom)
    (m : Fin r.marks) :
    (AtOrder.base a F levels e₀ he₀ (orderedSheet b χ r m)).comp (a.coverBase i) =
      (g.toRingEquiv.toRingHom.comp (pt (r.base (r.lift m)))).comp (π.comp (a.coverBase i)) := by
  have base : AtOrder.base a F levels e₀ he₀ (orderedSheet b χ r m) =
      χ.comp (r.base (r.lift m)).toRingHom := orderedSheet_cover b χ r m
  rw [base]
  refine RingHom.ext fun z => ?_
  have e := RingHom.congr_fun (href (r.base (r.lift m))) (a.coverBase i z)
  exact ((congrArg g e).trans (g.apply_symm_apply _)).symm

end Reference

variable (e₁ : J₁ → ℕ+) (ℓ : PrescribedBranch ℂ)
    (δ : I₁ → J₁) (hd : ∀ x, δ x ∈ d₁.free)

omit [Fintype S] [DecidableEq S] [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)] in
/-- The base identification is only used to read the diagram in the
priced ink. The actual shot retains the original joint ticket. -/
theorem common_shot (hc : (e₁ d₁.cusp).val = e₀.val) (hs : e₁ d₁.sigma = 1)
    (hr : e₁ d₁.cusp = ℓ.d)
    (base : (AtOrder.base a F levels e₀ he₀ u).comp (a.coverBase i) =
      p₁.comp (π.comp (a.coverBase i)))
    (w : Ink (U₀).Var)
    (lit : ∀ {l : ℕ} {Y : Type} (j : Fin (l + 1) → J i)
      (sh : Fin (l + 1) → Equiv.Perm Y)
      (γ : ((X₀).route j sh).Markings
        ((a.line i).seedMarked (he₀ i) h₀ hi (p₁.comp (π.comp (a.coverBase i)))) U₀),
      Lit w ((X₀).route j sh) γ) :
    ∃ p : a.ShotPrice F levels e₀ he₀ u i h₀ hi L₁ π
      (Axes.common E₁ e₁ δ hd) e₁ ℓ,
      p.ink = w ∧ p.change = (L₁.feasible U₀ (π.comp (a.coverBase i))).lowest ∧
      p.lifts = Airy.arch 0 le_rfl ∧ p.degree = 0 ∧ p.slots = fun _ => ∅ := by
  let M := a.sampledWireChart F levels e₀ he₀ u i h₀ hi
  let D := L₁.feasible U₀ (π.comp (a.coverBase i))
  have order : e₁ d₁.cusp = M.e := Subtype.ext hc
  have fit := Axes.common_fits E₁ e₁ δ hd (L₁.increments U₀ (π.comp (a.coverBase i)))
    M w order hs D.lowest (Airy.arch 0 le_rfl) 0 (fun _ => ∅) (by simp) D.bound
  refine ⟨⟨w, ?_, D.lowest, Airy.arch 0 le_rfl, 0, fun _ => ∅, fit, order.symm.trans hr⟩,
    rfl, rfl, rfl, rfl, rfl⟩
  unfold sampledWireChart
  rw [base]
  exact lit

end SeedLines
end SectionConjecture.LogBound.TraceCharts
end
