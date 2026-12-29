import SectionConjecture.LogBound.TraceCharts.VertexPath
import SectionConjecture.LogBound.TraceCharts.RouteSample
import SectionConjecture.LogBound.TraceCharts.SeedMark

/-!
# Sampled graph readings under a displacement

Trmean 243–250. At fixed sigma and cusp samples the continued
marking over a graph point reads the corresponding point of the
punctured line. Keep these samples fixed along a connected set
and propagate the initial identification with the formal sheet.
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

variable {k : Type} [Field k] [CharZero k] {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} {J I H : Type} {D : B.Paths J I H}
  {σ : k →+* ℂ} {O : OriginChart G} {s : V.family.Normalized O}
  {ι : Type} {z : ι → O.R} {C : D.OnCover s z σ}
  {T : Type} [CommRing T] {p : B.ring[X] →+* T} {q : T →+* B.ring}
  {P : PuncturedLineData B.ring} {Q : PuncturedLineData T}

open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily Transport

namespace SeedLine

variable [IsAlgClosed k] [IsDomain T] {c₀ : T} (R : SeedLine C p q P Q c₀)
    {F : SeedFrames R.cage.W} {b₁ : ℕ} {e₀ : ℕ+}
    (he : Nat.card (GL F.I (ZMod (2 ^ b₁))) ∣ e₀.val) (vtx : J)

variable {Λ : Type} [Fintype Λ] {e : Λ → ℕ+} {W : Λ → ℝ}
  {iσ iκ : Λ} {H₀ L₀ ρ : ℝ}

open Arith

local notation "lev" => R.seedLevel F b₁
local notation "room₁" => R.seedRoom he vtx

/-- Base and line coordinates at an angular sample of one marked vertex. -/
theorem seedSample_base_line {χ : C.P.Cover B.ring →+* ℂ}
    (δ : Sol χ (R.seedSheet he vtx)) (b : ℂ → R.M.D.R →+* ℂ)
    (hb : R.seedDiscAt H₀ L₀ χ b)
    (hρ : 1 < ρ)
    (hr : ∀ z ∈ ball (0 : Λ → ℂ) ρ, ∀ l, H₀ * (1 + L₀) < W l →
      ‖scale e W l z‖ ^ (e l).val < exp (-H₀ * (1 + L₀)))
    (hσ : e iσ = 1) (hs : H₀ * (1 + L₀) < W iσ) (hk : H₀ * (1 + L₀) < W iκ)
    (hκ : (e iκ).val = e₀.val)
    (ζ : Circle) (θ : Λ → Circle) (q₀ : (lev).A →+* ℂ) :
    let v := R.seedSample he vtx δ b e W iσ iκ ρ ζ θ q₀
    let a := b (tint e W θ iσ)
    (∀ x, v (Jet.origin R.M.line (lev) x) = a x) ∧
      v (Jet.coord R.M.line (lev)) = a (R.M.centre vtx) +
        if R.M.centre vtx ∈ R.M.line.holes then
          ((ζ : ℂ) * tint e W θ iκ) ^ (e iκ).val else 0 := by
  intro v a
  let rot : ℂ := if R.M.centre vtx ∈ R.M.line.holes then ζ else 0
  let t := fun z => rot * scale e W iκ z
  let α := b ∘ scale e W iσ
  let p₀ := χ.comp (R.seedCentreMap he vtx)
  obtain ⟨hshade, -, -, ⟨Sh⟩, hbase, hp⟩ :=
    R.seedSampled_room he vtx δ hb.1 (fun s h => (hb.2 s h).2)
      hρ hr hσ hκ hs hk ζ
  have hw := maps_ray θ hρ (show (1 : ℂ) ∈ closedBall 0 1 by simp)
  have hρ' := zero_lt_one.trans hρ
  let j := Sh.through hρ' (δ.toRingHom.comp (R.seedRes he vtx)) hbase
  let pt := Sh.b j (ray θ 1)
  have hpt : ∀ x, pt (algebraMap (room₁).D (room₁).E x) =
      RoomMarks.basePoint (room₁) (α (ray θ 1)) (t (ray θ 1)) (hshade _ hw) x := by
    intro x
    exact (Sh.above j hw x).trans
      (RingHom.congr_fun (RoomMarks.baseFamily_of_ne (room₁) α t p₀ (hshade _ hw)) x)
  have hn := hp θ pt (Sh.above j hw)
  have hv : v = RoomMarks.mark (room₁) pt hn :=
    (RoomMarks.continued_eq_sheetMarks (room₁) Sh hρ'
      (δ.toRingHom.comp (R.seedRes he vtx)) hbase q₀ hw).trans
      (RoomMarks.sheetMarks_of_ne (room₁) Sh hρ' (δ.toRingHom.comp (R.seedRes he vtx)) hbase q₀ hn)
  have ha : α (ray θ 1) = a := by simp [α, a, scale_ray]
  rw [hv, ← ha]
  refine ⟨RoomMarks.mark_base_of_above (room₁) hpt hn, ?_⟩
  change RoomMarks.mark (room₁) pt hn (algebraMap R.M.line.B (lev) R.M.line.w) = _
  rw [RoomMarks.mark_line_of_above (room₁) hpt hn]
  by_cases h : R.M.centre vtx ∈ R.M.line.holes
  · have ho : (R.seedOrder e₀ vtx).val = (e iκ).val := by
      have hc : R.M.centre vtx = R.M.cusp :=
        (R.spread (F.level b₁)).centre_eq_cusp _ h
      simp only [seedOrder, hc]
      exact hκ.symm
    simp [t, rot, h, scale_ray, ho]
  simp [t, rot, h, zero_pow (R.seedOrder e₀ vtx).pos.ne']

variable {b₀ : ℕ} (h₀ : 1 ≤ b₀) (hi : b₀ ≤ b₁)
  (q₀ : R.M.D.R →+* qbar)
  {Z : Type} [TopologicalSpace Z] {D₀ : Set Z}

local notation "U₀" => R.M.D.coords R.M.line R.M.cusp (F.level b₀)
local notation "M₀" => R.seedMarked he h₀ hi q₀

/-- Continue the comparison with the formal vertex on a connected set.
Only the selected frame factor enters the action. -/
theorem seedSample_along (hD : IsPreconnected D₀) (χ : Z → C.P.Cover B.ring →+* ℂ)
    (δ : ∀ y, Sol (χ y) (R.seedSheet he vtx))
    (b : Z → ℂ → R.M.D.R →+* ℂ)
    (hb : ∀ y ∈ D₀, R.seedDiscAt H₀ L₀ (χ y) (b y))
    (hρ : 1 < ρ)
    (hr : ∀ z ∈ ball (0 : Λ → ℂ) ρ, ∀ l, H₀ * (1 + L₀) < W l →
      ‖scale e W l z‖ ^ (e l).val < exp (-H₀ * (1 + L₀)))
    (hσ : e iσ = 1) (hs : H₀ * (1 + L₀) < W iσ) (hk : H₀ * (1 + L₀) < W iκ)
    (hκ : (e iκ).val = e₀.val)
    (ζ : Circle) (θ : Λ → Circle) (p₀ : (lev).A →+* ℂ)
    (g : GL F.I (ZMod (2 ^ b₁)))
    (hcont : ∀ f, ContinuousOn (fun y => R.seedSample he vtx (δ y) (b y) e W iσ iκ ρ ζ θ p₀ f) D₀)
    (τ : qbar →+* ℂ) (γ : (M₀).F.A →+* Puiseux (U₀).Var qbar)
    (hγ : IsVertex M₀ U₀ (R.M.centre vtx)
      (if R.M.centre vtx ∈ R.M.line.holes then X else 0) γ)
    {ink : Ink (U₀).Var} (hp : Runs ink (rootOrders M₀ U₀) none γ)
    (w : Z → (U₀).Var → ℂ) (hw : ContinuousOn w D₀)
    (hlt : ∀ y ∈ D₀, ∀ j, ‖w y j‖ < rad (rootOrders M₀ U₀) (ink.h (Emb.ofCompleted none τ)) j)
    (hroot : ∀ y ∈ D₀, w y none = (ζ : ℂ) * tint e W θ iκ)
    (hcoords : ∀ y ∈ D₀, ∀ j, b y (tint e W θ iσ) ((U₀).u j) =
      τ (q₀ ((U₀).u j)) + w y (some j))
    {y₀ : Z} (hy₀ : y₀ ∈ D₀)
    (hstart : ∀ f, (lev).push g (R.seedSample he vtx (δ y₀) (b y₀) e W iσ iκ ρ ζ θ p₀) f =
      eval τ (w y₀) (γ f)) :
    ∀ y ∈ D₀, ∀ f, (lev).push g (R.seedSample he vtx (δ y) (b y) e W iσ iκ ρ ζ θ p₀) f =
      eval τ (w y) (γ f) := by
  let v := fun y => (lev).push g (R.seedSample he vtx (δ y) (b y) e W iσ iκ ρ ζ θ p₀)
  have hbase (y) (hy : y ∈ D₀) := R.seedSample_base_line he vtx
    (δ y) (b y) (hb y hy) hρ hr hσ hs hk hκ ζ θ p₀
  have ha (y) (hy : y ∈ D₀) (x) :
      v y (Jet.origin R.M.line (lev) x) = b y (tint e W θ iσ) x := by
    unfold v
    rw [Torsor.push_apply, Jet.origin, RingHom.comp_apply, ((lev).act g⁻¹).commutes]
    exact (hbase y hy).1 x
  refine eval_along_vertex τ hD hγ hp hw hlt ?_ (v := v)
    (fun f => hcont ((lev).act g⁻¹ f))
    (fun y hy j => (ha y hy _).trans (hcoords y hy j)) ?_ hy₀ hstart
  · intro y hy
    rw [hroot y hy]
    exact mul_ne_zero (by simp) (norm_pos_iff.mp
      ((rad_pos e W iκ).trans_eq (norm_tint e W θ iκ).symm))
  · intro y hy
    change v y (Jet.coord R.M.line (lev)) =
      v y (Jet.origin R.M.line (lev) (R.M.centre vtx)) +
      if R.M.centre vtx ∈ R.M.line.holes then w y none ^ (M₀).e.val else 0
    rw [ha y hy, hroot y hy, show (M₀).e.val = (e iκ).val from hκ.symm]
    unfold v
    rw [Torsor.push_apply, Jet.coord, ((lev).act g⁻¹).commutes]
    exact (hbase y hy).2

end SeedLine

namespace BlockModel

variable [IsAlgClosed k] [IsDomain T]
  {A : Type} {Y : A → T} (R : BlockModel C p q P Q Y)
  {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {c : E} {a : LegendreBlock.Pair c}

variable {Λ₀ : Type} [DecidableEq Λ₀]
  (paths : Λ₀ → Pass R.cage.W (chart c).U)
  (frames : ∀ i, BlockFrames R.cage a (paths i))
  (levels : Λ₀ → ℕ) (vertices : Λ₀ → J)

local notation "N₁" => C.P.Cover B.ring
local notation "sheetAt" i => R.sheet (frames i) (levels i) (vertices i)
local notation "Joint" => (⨂[N₁] i, sheetAt i)

local notation "xb" => R.coverReading paths frames levels vertices
local notation "Γ" b => GL (Ix × Ix) (ZMod (2 ^ b))

local notation "levelAt" i => R.lineLevel (frames i) (levels i)

variable {Λ : Type} [Fintype Λ] {e : Λ → ℕ+} {W : Λ → ℝ}
  {iσ iκ : Λ} {H₀ L₀ ρ : ℝ}

open Arith

local notation "sm" => R.sampleMark paths frames levels vertices

/-- The base and line values of a graph marking at the angular sample. -/
theorem sampleMark_base_line (u : Joint →+* ℂ)
    (b : (Joint →+* ℂ) → ℂ → R.M.D.R →+* ℂ)
    (hb : R.discAt paths frames levels vertices H₀ L₀ b u)
    (hρ : 1 < ρ)
    (hr : ∀ z ∈ ball (0 : Λ → ℂ) ρ, ∀ l, H₀ * (1 + L₀) < W l →
      ‖scale e W l z‖ ^ (e l).val < exp (-H₀ * (1 + L₀)))
    (hσ : e iσ = 1) (hs : H₀ * (1 + L₀) < W iσ) (hk : H₀ * (1 + L₀) < W iκ)
    (i : Λ₀) (hκ : (e iκ).val = Nat.card (Γ (levels i)))
    (ζ : Circle) (θ : Λ → Circle) (q₀ : (levelAt i).A →+* ℂ) :
    let v := sm b e W iσ iκ ρ i ζ θ q₀ u
    let a := b u (tint e W θ iσ)
    (∀ x, v (Jet.origin R.M.line (levelAt i) x) = a x) ∧
      v (Jet.coord R.M.line (levelAt i)) = a (R.M.centre (vertices i)) +
        if R.M.centre (vertices i) ∈ R.M.line.holes then
          ((ζ : ℂ) * tint e W θ iκ) ^ (e iκ).val else 0 := by
  exact R.toSeedLine.seedSample_base_line (F := (frames i).toSeedFrames) (b₁ := levels i)
    (e₀ := (frames i).toSeedFrames.order (levels i)) (e := e) (W := W)
    (iσ := iσ) (iκ := iκ) (H₀ := H₀) (L₀ := L₀) (ρ := ρ) dvd_rfl (vertices i)
    (R.sheetReading paths frames levels vertices i u) (b u) hb hρ hr hσ hs hk hκ ζ θ q₀

variable (i : Λ₀) {b₀ : ℕ} (h₀ : 1 ≤ b₀) (hi : b₀ ≤ levels i)
  (q₀ : R.M.D.R →+* qbar)
  {Z : Type} [TopologicalSpace Z] {D₀ : Set Z}

local notation "U₀" => R.M.D.coords R.M.line R.M.cusp (BlockFrames.level (frames i) b₀)
local notation "M₀" => R.marked (frames i) h₀ hi q₀

/-- Along a connected path with the prescribed chart coordinates,
the sampled reading of the chosen frame stays on the same sheet. -/
theorem sampleMark_along (hD : IsPreconnected D₀) (graph : Z → Joint →+* ℂ)
    (b : (Joint →+* ℂ) → ℂ → R.M.D.R →+* ℂ)
    (hb : ∀ y ∈ D₀, R.discAt paths frames levels vertices H₀ L₀ b (graph y))
    (hρ : 1 < ρ)
    (hr : ∀ z ∈ ball (0 : Λ → ℂ) ρ, ∀ l, H₀ * (1 + L₀) < W l →
      ‖scale e W l z‖ ^ (e l).val < exp (-H₀ * (1 + L₀)))
    (hσ : e iσ = 1) (hs : H₀ * (1 + L₀) < W iσ) (hk : H₀ * (1 + L₀) < W iκ)
    (hκ : (e iκ).val = Nat.card (Γ (levels i)))
    (ζ : Circle) (θ : Λ → Circle) (p₀ : (levelAt i).A →+* ℂ)
    (g : Γ (levels i))
    (hcont : ∀ f, ContinuousOn (fun y => sm b e W iσ iκ ρ i ζ θ p₀ (graph y) f) D₀)
    (τ : qbar →+* ℂ) (γ : (M₀).F.A →+* Puiseux (U₀).Var qbar)
    (hγ : IsVertex M₀ U₀ (R.M.centre (vertices i))
      (if R.M.centre (vertices i) ∈ R.M.line.holes then X else 0) γ)
    {ink : Ink (U₀).Var} (hp : Runs ink (rootOrders M₀ U₀) none γ)
    (w : Z → (U₀).Var → ℂ) (hw : ContinuousOn w D₀)
    (hlt : ∀ y ∈ D₀, ∀ j, ‖w y j‖ < rad (rootOrders M₀ U₀) (ink.h (Emb.ofCompleted none τ)) j)
    (hroot : ∀ y ∈ D₀, w y none = (ζ : ℂ) * tint e W θ iκ)
    (hcoords : ∀ y ∈ D₀, ∀ j, b (graph y) (tint e W θ iσ) ((U₀).u j) =
      τ (q₀ ((U₀).u j)) + w y (some j))
    {y₀ : Z} (hy₀ : y₀ ∈ D₀)
    (hstart : ∀ f, (levelAt i).push g (sm b e W iσ iκ ρ i ζ θ p₀ (graph y₀)) f =
      eval τ (w y₀) (γ f)) :
    ∀ y ∈ D₀, ∀ f, (levelAt i).push g (sm b e W iσ iκ ρ i ζ θ p₀ (graph y)) f =
      eval τ (w y) (γ f) := by
  exact R.toSeedLine.seedSample_along (F := (frames i).toSeedFrames) (b₁ := levels i)
    (e₀ := (frames i).toSeedFrames.order (levels i)) (e := e) (W := W)
    (iσ := iσ) (iκ := iκ) (H₀ := H₀) (L₀ := L₀) (ρ := ρ) dvd_rfl (vertices i)
    h₀ hi q₀ hD (fun y => xb (graph y))
    (fun y => R.sheetReading paths frames levels vertices i (graph y))
    (fun y => b (graph y)) hb hρ hr hσ hs hk hκ ζ θ p₀ g hcont τ γ hγ hp
    w hw hlt hroot hcoords hy₀ hstart

end BlockModel
end SectionConjecture.LogBound.TraceCharts
