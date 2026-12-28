import SectionConjecture.LogBound.TraceCharts.SeedRate
import SectionConjecture.LogBound.TraceCharts.SeedBelt
import SectionConjecture.LogBound.TraceCharts.ShotBounds

/-!
# Uniform operator bounds for the ordered seed tags

Trmark 465–483 and trmean 217–250. Use one bound before the day and replica
by taking a finite intersection over seeds and walk lengths. The height
hypothesis and the base point on each line refer to that seed's own ring.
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

namespace SeedLines

variable {S : Type} {J I H : S → Type} {D : ∀ t, B.Paths (J t) (I t) (H t)}
  {C : (Centre.Paths.jointPaths D).OnCover s z σ} (a : SeedLines C)
  (F : ∀ t, SeedFrames (a.line t).cage.W)
  [Fintype S] (levels : S → ℕ)
  (e₀ : ℕ+) (he₀ : ∀ i, Nat.card (GL (F i).I (ZMod (2 ^ levels i))) ∣ e₀.val)

variable [DecidableEq S] [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]

local notation "Towers" => AtOrder.joint a F levels e₀ he₀
local notation "N₁" => C.P.Cover B.ring

variable {H₀ L₀ : ℝ} {b₀ : ℕ}

open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily Transport
open Schanuel Presentation Circuit HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Construction BoundaryCosts Schanuel.ThermalPrice LeafGates
open SeedEstimates.ArchSlice (Moving)
open scoped Grid Alphabet

open PriceRows Groups Arith

local instance seedBoundsSky : InterpolationSystem := recovery.sky

variable (h₀ : 1 ≤ b₀) (hi : ∀ i, b₀ ≤ levels i)
  (base : ∀ i, (a.line i).M.D.R →+* qbar)

include hi base in
set_option maxHeartbeats 400000 in
/-- The charged order of the cusp is shared across the factors. The
representation, the shear sequence and all graph lifts can vary. -/
theorem beltTags_bounds {P₀ : ∀ i, ℝ → ((a.line i).M.D.R →+* ℂ) → Prop}
    (hP : ∀ i, Growth (P₀ i))
    (hH : 1 ≤ H₀) (hL : 0 ≤ L₀) {K₀ : ℝ} (hK : H₀ * (1 + L₀) < K₀)
    {κ : ℕ} {C₀ : ℝ} (hk : 2 ≤ (κ : ℝ)) (hl : L₀ ≤ κ) (hC : 0 ≤ C₀)
    (hk' : K₀ ≤ C₀ * κ) (C₁ L₁ : ℕ) :
    ∀ᶠ r in atTop,
    ∀ {params : RowLaws.Parameters} {band : Scales.Band} {m : ℕ}
      (plan : ProgramModes params band m κ) (y : band.ProgramMode m)
      (_hy : plan.orders.start ≤ r) (j : ℕ) {η : ℝ}, η ≤ Flags.Amplitude.dyadic y.val.val.2.2 →
    ∀ {B₀ : Type} [Fintype B₀] {ι₀ : B₀ → Type} [∀ t, Finite (ι₀ t)]
      {J₀ ε : ℝ} (v : Moving ι₀ κ J₀ ε)
      (f : ∀ t, a.BeltSource F levels b₀ (SeedEstimates.band ι₀ v.p t)),
      (∀ t, (f t).l ≤ L₁ ∧ (f t).jets ≤ C₁) →
    ∀ {Λ : Type} [Fintype Λ] [DecidableEq Λ] (e : Λ → ℕ+) (W : Λ → ℝ) (iσ iκ : Λ) (ρ : ℝ),
      1 < ρ →
      (∀ z ∈ ball (0 : Λ → ℂ) ρ, ∀ t, H₀ * (1 + L₀) < W t →
        ‖scale e W t z‖ ^ (e t).val < exp (-H₀ * (1 + L₀))) →
      e iσ = 1 → H₀ * (1 + L₀) < W iσ → W iκ = K₀ →
      (e iκ).val = e₀.val →
    ∀ (u : Towers →+* ℂ) (disc : a.Discs),
      a.onDiscs F levels e₀ he₀ disc H₀ L₀ u →
      (∀ i s, ‖s‖ < exp (-H₀ * (1 + L₀)) →
        P₀ i L₀ (disc i (AtOrder.base a F levels e₀ he₀ u) s)) →
    ∀ (τ : qbar →+* ℂ) (θ : Λ → Circle) {N₀ : ℕ} (p : Fin N₀) (t : B₀ × Fin v.N),
      let Z := beltTags (he₀ := he₀) v η (j + 3) r f h₀ disc τ e W iσ iκ ρ θ u p t
      let A := exp (movingRate H₀ C₀ (C₁ + 1) L₁ * (units hk r j).R / (units hk r j).lam)
      Op Z.val A ∧ Op Z⁻¹.val A := by
  have h := fun i (l : Fin (L₁ + 1)) =>
    (a.line i).sample_cloud (he₀ i) h₀ (hi i) (base i) (hP i) hH hL hK hk hl hC hk'
      (show 0 ≤ (C₁ : ℝ) + 1 by positivity) l.val
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (h i)] with r hday
  intro params band m plan y hy j η hη B₀ _ ι₀ _ J₀ ε v f size Λ _ _ e W iσ iκ ρ hρ hr
    hσ hs he hκ u disc hb hp τ θ N₀ p t
  obtain ⟨ho, hG, hjet⟩ := mode_orders plan y hy j C₁ L₁ 0
  have ht := tone_le_cutoff (plan.cutoffs y hy j) hη
  let x := f t
  let tone := TensorBand.tone κ η (j + 3) r
  have hm := (add_le_add (Nat.cast_le.mpr ht)
    (Nat.cast_le.mpr (Nat.mul_le_mul_left x.jets ht))).trans (hjet x.jets (size t).2).1
  obtain ⟨h₁, h₂⟩ := hday x.i ⟨x.l, Nat.lt_succ_of_le (size t).1⟩ j ho hG
    e W iσ iκ ρ hρ hr hσ hs he hκ (AtOrder.base a F levels e₀ he₀ u)
    (fun j => AtOrder.point a F levels e₀ he₀ u ⟨x.i, j⟩) _ (hb x.i) (hp x.i)
    x.v x.pr x.g x.q τ (x.act (TensorBand.span (j + 3)) r) tone (x.jets * tone)
    (x.sh (TensorBand.span (j + 3)) r) 1 θ p (0 : Fin 1) hm
  have hle : movingRate H₀ C₀ (C₁ + 1) x.l ≤ movingRate H₀ C₀ (C₁ + 1) L₁ := by
    have hx : x.l ≤ L₁ := (size t).1
    unfold movingRate
    gcongr
  have hle' := Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hle (units hk r j).R_pos.le) (units hk r j).lam_pos.le)
  exact ⟨h₁.mono hle', h₂.mono hle'⟩

end SeedLines
end SectionConjecture.LogBound.TraceCharts
