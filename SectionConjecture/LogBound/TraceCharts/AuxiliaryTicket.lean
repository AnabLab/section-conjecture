import SectionConjecture.LogBound.TraceCharts.SeedShotFamily
import SectionConjecture.LogBound.SeedEstimates.TablePoint

/-!
# Reading the original auxiliary sheet

Take the constant term at the flat vertex before changing the ledger
coordinates. Both deck factors act at the original level. Reduction to the
precision of the occupied bin comes after this comparison.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.MarkedCharts

open AlgebraicGeometry Matrix OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds

variable {A : Type} [CommRing A] {I : Type} [Fintype I] [DecidableEq I]
    {D : PuncturedLineData A} {S : Bottom} {n : ℕ}
    {M : MarkedChart S} {F : Torsor D.B (GL I (ZMod (2 ^ n)))}

/-- Transport the deck action to the coordinates of the finite level,
using the embedding on the given algebraic sheet. -/
theorem TableLevel.push_sheet (a : TableLevel M D F) (σ : qbar →+* ℂ)
    (g : M.G) (x : M.F.A →+* qbar) :
    (M.F.push g x).comp a.read.symm.toRingHom =
      F.push (a.deck.symm g) (x.comp a.read.symm.toRingHom) := by
  let y := x.comp a.read.symm.toRingHom
  have e : (σ.comp y).comp a.read.toRingHom = σ.comp x := by
    ext z
    exact congrArg (fun t => σ (x t)) (a.read.symm_apply_apply z)
  have p := a.push (a.deck.symm g) (σ.comp y)
  rw [a.deck.apply_symm_apply, e] at p
  refine RingHom.ext fun z => σ.injective ?_
  have h := RingHom.congr_fun p (a.read.symm z)
  change σ (x _) = F.push (a.deck.symm g) (σ.comp y) (a.read (a.read.symm z)) at h
  rw [a.read.apply_symm_apply] at h
  exact h

/-- Two successive changes keep their original order in the table. -/
theorem TableLevel.push_sheet_mul (a : TableLevel M D F) (σ : qbar →+* ℂ)
    (g h : M.G) (x : M.F.A →+* qbar) :
    (M.F.push (g * h) x).comp a.read.symm.toRingHom =
      F.push (a.deck.symm g) (F.push (a.deck.symm h) (x.comp a.read.symm.toRingHom)) := by
  rw [a.push_sheet σ, map_mul, F.push_mul]

/-- When the changes do not commute, some table coordinate has nonzero
difference between the two orders. This holds on every algebraic sheet. -/
theorem TableLevel.detect_order (a : TableLevel M D F) (σ : qbar →+* ℂ)
    (g h : M.G) (hne : g * h ≠ h * g) (x : M.F.A →+* qbar) :
    let y := x.comp a.read.symm.toRingHom
    ∃ z : F.A, F.push (a.deck.symm g) (F.push (a.deck.symm h) y) z -
      F.push (a.deck.symm h) (F.push (a.deck.symm g) y) z ≠ 0 := by
  let y := x.comp a.read.symm.toRingHom
  let t := σ.comp y
  let u : Sol (t.comp (algebraMap D.B F.A)) F := ⟨t, fun _ => rfl⟩
  by_contra zero
  apply hne
  apply a.deck.symm.injective
  apply (F.bijective_pushSol u).injective
  change F.pushSol (a.deck.symm (g * h)) u = F.pushSol (a.deck.symm (h * g)) u
  rw [map_mul, map_mul, F.pushSol_mul, F.pushSol_mul]
  ext z
  apply congrArg σ
  by_contra ne
  exact zero ⟨z, sub_ne_zero.mpr ne⟩

end SectionConjecture.LogBound.MarkedCharts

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

local notation "Towers" => AtOrder.joint a F levels e₀ he₀
local notation "N₁" => C.P.Cover B.ring

local notation "xb" => AtOrder.base a F levels e₀ he₀
variable {Λ : Type} [Fintype Λ] {e : Λ → ℕ+} {W : Λ → ℝ}
  {iσ iκ : Λ} {H₀ L₀ ρ : ℝ} {b₀ : ℕ}
  (u : AtOrder.joint a F levels e₀ he₀ →+* qbar)
  (i : S) (h₀ : 1 ≤ b₀) (hi : b₀ ≤ levels i)

local notation "U₀" => SeedLine.seedCoords (a.line i) (F i) b₀
local notation "X₀" => SeedLine.spread (a.line i) (SeedFrames.level (F i) b₀)

open Receiver
open SeedEstimates.ArchSlice (Wire)
open HodgeBounds.FourierGates (PrescribedBranch)
open HodgeBounds.CompositeHeights (Airy)

variable {k₁ A₁ X₁ I₁ : Type} [CommRing k₁] [CommRing A₁] [Algebra (MvPolynomial X₁ k₁) A₁]
  [Fintype I₁] {p₁ : A₁ →+* qbar}
  {η : X₁ → Option I₁} (L₁ : Receiver.Lift k₁ p₁ η) (π : C.P.Cover B.ring →+* A₁)
  {J₁ : Type} [Fintype J₁] [DecidableEq J₁] {E₁ : IntermediateField ℚ qbar} {d₁ : Axes J₁}
  (u₁ : Axes.Inputs d₁ E₁ I₁)

open SeedEstimates.ArchSlice (HRead Moving issuedWire_onAxes)
open Schanuel Presentation Circuit HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Construction BoundaryCosts Schanuel.ThermalPrice LeafGates
open scoped Grid Alphabet

variable {a F levels e₀ he₀ u h₀ L₁ π u₁}
    {ℓ : PrescribedBranch ℂ} {e₁ : J₁ → ℕ+}

namespace BeltSource

variable {D₀ : TensorBand} (x : a.BeltSource F levels b₀ D₀)
    (a₁ : a.ShotPrice F levels e₀ he₀ u x.i h₀ x.hi L₁ π u₁ e₁ ℓ)
    (σ₁ : qbar →+* ℂ)
    (depth : J₁ → ℝ) (hs₁ : depth d₁.sigma = ℓ.S true) (hc₁ : depth d₁.cusp = ℓ.S false)
    (phase : J₁ → Circle)

/-- Same shot before the normalization and the deck change of the plan. -/
def unshifted : a.BeltSource F levels b₀ D₀ := { x with g := fun _ => 1 }

variable (δ : a.TicketShift F levels e₀ he₀)

local notation "before₁" =>
  BeltSource.wire (unshifted x) a₁ σ₁ depth hs₁ hc₁ phase
local notation "wire₀" =>
  BeltSource.wire (BeltSource.translate x (δ.raw u)) a₁ σ₁ depth hs₁ hc₁ phase
local notation "frame₀" => SeedLine.seedLevel (a.line x.i) (F x.i) (levels x.i)

set_option maxHeartbeats 400000 in
/-- At every named vertex, the issued marking is the prescribed translate
of the one on the original joint sheet. -/
theorem at_vertex (j : Fin (x.l + 1)) :
    ((wire₀).γ j).1 = (frame₀).push (x.g (x.pr j) * δ.raw u x.i (x.pr j))
      ((before₁).γ j).1 := by
  have same : a.SameReadings F levels e₀ he₀ u u :=
    ⟨fun _ => rfl, fun _ _ => rfl⟩
  have mark (g : J x.i → GL (F x.i).I (ZMod (2 ^ levels x.i))) :=
    (a.sampledWire_values F levels e₀ he₀ u x.i h₀ x.hi x.pr g
      L₁ π u₁ a₁.ink a₁.lit e₁ a₁.change a₁.lifts a₁.degree a₁.slots a₁.fits σ₁ a₁.ramification
      depth hs₁ hc₁ phase x.jets x.act x.sh u same π rfl (fun _ => 0) 0).2 j
  refine (mark (x.translate (δ.raw u)).g).trans ?_
  refine Eq.trans ?_ (congrArg ((frame₀).push _) (mark (fun _ => 1)).symm)
  exact congrArg ((frame₀).push (x.g (x.pr j) * δ.raw u x.i (x.pr j)))
    ((frame₀).push_one ((a.line x.i).seedSampledVertex (he₀ x.i) (x.pr j) h₀ x.hi
      (AtOrder.base a F levels e₀ he₀ u)
      (AtOrder.point a F levels e₀ he₀ u ⟨x.i, x.pr j⟩)).1).symm

open SeedEstimates.ArchSlice

set_option maxHeartbeats 400000 in
/-- The two comparisons of the auxiliary column use the same original
sheet, in the actual coordinates of the ticket. This does not identify
columns at different tickets. -/
theorem auxiliary_on_ticket
    {A : Type} [CommRing A] {I : Type} [Fintype I] [DecidableEq I]
    {D : PuncturedLineData A} {n : ℕ}
    {T : Torsor D.B (GL I (ZMod (2 ^ n)))}
    (table : TableLevel (wire₀).M D T) (j : Fin (x.l + 1))
    (flat : (wire₀).r.arc j = 0) :
    (Wire.auxiliarySheet (w := wire₀) flat).comp table.read.symm.toRingHom =
      T.push (table.deck.symm (x.g (x.pr j) * δ.raw u x.i (x.pr j)))
        ((Wire.auxiliarySheet (w := before₁) flat).comp table.read.symm.toRingHom) := by
  refine Eq.trans ?_ (table.push_sheet σ₁ _
    (Wire.auxiliarySheet (w := before₁) flat))
  refine congrArg (fun y => RingHom.comp y table.read.symm.toRingHom) ?_
  refine RingHom.ext fun z => ?_
  change (((wire₀).γ j).1 z).coeff 0 = _
  rw [x.at_vertex a₁ σ₁ depth hs₁ hc₁ phase δ j]
  rfl

end BeltSource
end SeedLines
end SectionConjecture.LogBound.TraceCharts
end
