import SectionConjecture.LogBound.TraceCharts.TicketAxis
import SectionConjecture.LogBound.CostedLists.WireTariff

/-!
# The common row with ink at the moved point

Trchoice 34–107, trmark 397–425. The original pool need only
supply one reference wire. At the common point charge the change and
the ink together at the index of that lift under the original pairing.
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

variable {Λ : Type} [Fintype Λ] {b₀ : ℕ}
  (u : AtOrder.joint a F levels e₀ he₀ →+* qbar)
  (h₀ : 1 ≤ b₀)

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

variable {B₀ : Type} [Fintype B₀] {ι₀ : B₀ → Type} [∀ j, Finite (ι₀ j)]
    {κ J₀ ε : ℝ} (v : Moving ι₀ κ J₀ ε)
    (f : ∀ j, a.BeltSource F levels b₀ (SeedEstimates.band ι₀ v.p j))
    (σ₁ : qbar →+* ℂ) [DecidableEq Λ]
variable (e : Λ → ℕ+) (W : Λ → ℝ) (θ : Λ → Circle)
    (ψ : J₁ ↪ Λ) (ax : Bool ↪ Λ)
    (hψ : ∀ b : Bool, ψ (cond b d₁.sigma d₁.cusp) = ax b)
    (paid : ∀ j, a.ShotPrice F levels e₀ he₀ u (f j).i h₀ (f j).hi L₁ π u₁ (e ∘ ψ) ℓ)
    (hs : W (ψ d₁.sigma) = ℓ.S true) (hc : W (ψ d₁.cusp) = ℓ.S false)

variable (δ : a.TicketShift F levels e₀ he₀)

open SeedEstimates

/-- Add the two estimates supplied by `SeedSite.common_pair` on the
original lift index. The last equation reads the resulting majorant
back at the common point, without any permutation of the seed. -/
theorem moved_table {S₀ Z Ω : Type} {X : S₀ → Type}
    (pair : Z ≃ Ω) (inv : S₀ × Z → Airy qbar) (ink : ∀ t, Ω → Ink (X t))
    {U V : S₀ → ℝ} {factor height : ℝ}
    (hi : ∀ x, Emb.Budget (inv x).val (U x.1 * factor * height))
    (hw : ∀ x : S₀ × Z, Emb.Budget (ink x.1 (pair x.2)).s.val (V x.1 * factor * height)) :
    ∃ moved : S₀ × Z → Airy qbar,
      (∀ x, Emb.Budget (moved x).val ((U x.1 + V x.1) * factor * height)) ∧
      ∀ t o ξ, moved (t, pair.symm o) ξ = inv (t, pair.symm o) ξ + (ink t o).s ξ := by
  refine ⟨fun x => inv x + (ink x.1 (pair x.2)).s, ?_, ?_⟩
  · intro x
    rw [add_mul, add_mul]
    exact (hi x).add (hw x)
  · intro t o ξ
    change inv (t, pair.symm o) ξ + (ink t (pair (pair.symm o))).s ξ = _
    rw [pair.apply_symm_apply]

variable (row : Σ t : HRead v, t.moving.Chart Λ)
    (issued : row = ⟨beltRead v (fun j => BeltSource.translate (f j) (δ.raw u))
      paid σ₁ (W ∘ ψ) hs hc (θ ∘ ψ),
      beltChart v (fun j => BeltSource.translate (f j) (δ.raw u)) σ₁ e W θ ψ ax hψ paid hs hc⟩)
    (free : ∀ j q, (paid j).slots q ⊆ d₁.free)

include issued free in
omit [Fintype Λ] [DecidableEq Λ] in
set_option maxHeartbeats 400000 in
/-- Test the actual common reading against its own moved allowance.
An arbitrary original wire in the pool suffices as the anchor in
`WireTariff.InsideBound.combined`. The zero slots are those of the
translated issued row. -/
theorem moved_axes {t : CostedLists.WireTariff} {k₀ : ℕ} {pool : Pool}
    {X₀ : Type} (anchor : Ink X₀) (ha : ∀ ξ, anchor.s ξ ≤ pool.w.z ξ)
    (scale : geo (fun _ : I₁ => 1) (fun _ => 1) ≤ t.geom)
    (degree : ∀ j, ((paid j).degree : ℝ) ≤ (k₀ : ℝ) ^ 2)
    (radial : ∀ j ξ, (paid j).lifts ξ ≤ Radial.slope t.prime t.coeff t.hL (k₀ ^ 2) ξ)
    (moved : t.lifts → Airy qbar)
    (lift : ∀ j, ∃ x, ∀ ξ, (paid j).change ξ + (paid j).ink.s ξ ≤ moved x ξ)
    {A : Airy qbar} (bound : t.InsideBound k₀ pool moved A) :
    ∀ z, AxisBound v z A row := by
  subst row
  intro z
  apply ticket_axis v f σ₁ e W θ ψ ax hψ paid hs hc δ z A free
  intro j q _ ξ _
  obtain ⟨x, hx⟩ := lift j
  exact bound.combined anchor ha (paid j).ink (paid j).change (paid j).lifts
    (paid j).degree x scale (degree j) hx (radial j) ξ

end SeedLines
end SectionConjecture.LogBound.TraceCharts
end
