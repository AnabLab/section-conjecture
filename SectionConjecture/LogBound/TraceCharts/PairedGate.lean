import SectionConjecture.LogBound.TraceCharts.DisplacedGate
import SectionConjecture.LogBound.TraceCharts.DisplacedCoordinates
import SectionConjecture.LogBound.TraceCharts.RetainedDepth

/-!
# The paired gate near an actual Fourier sample

Trmean 243–250. Start the lifted graph at the joint algebraic point.
Follow the ordinary chart in the paired coordinates and keep the two
sample phases fixed. The same neighbourhood works for both directions
of the moving gate.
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
    (hdiv : Nat.card (GL F.I (ZMod (2 ^ b₁))) ∣ e₀.val)
    {A : Type} [CommRing A] [Algebra (C.P.Cover B.ring) A]
    (inc : ∀ j, R.seedSheet hdiv j →ₐ[C.P.Cover B.ring] A)

local notation "N₁" => C.P.Cover B.ring
local notation "lev" => R.seedLevel F b₁
local notation "xb" v => RingHom.comp v (algebraMap N₁ A)

open Arith LocalSplitting FullRows Specialize EndpointBase

variable {Λ : Type} [Fintype Λ] {e : Λ → ℕ+} {W : Λ → ℝ}
  {iσ iκ : Λ} {H₀ L₀ ρ : ℝ}
  {Y₀ : Type} {l b₀ : ℕ}
  (u : A →+* qbar) (h₀ : 1 ≤ b₀) (hi : b₀ ≤ b₁)
  (pr : Fin (l + 1) → J) (g : J → GL F.I (ZMod (2 ^ b₁)))

local notation "U₀" => R.M.D.coords R.M.line R.M.cusp (F.level b₀)
local notation "M₀" => R.seedMarked hdiv h₀ hi (RingHom.comp (xb u) R.coverBase)
local notation "X₀" => R.spread (F.level b₀)
local notation "sheet" j => R.onSheet hdiv inc u j
local notation "lift" j => R.seedRoomLift hdiv j h₀ hi (xb u) (sheet j)

local notation "routeAt" sh => R.onRoute hdiv inc u h₀ hi pr g sh

variable [Fintype Y₀] [DecidableEq Y₀]

open Receiver

variable {k₁ A₁ X₁ I₁ : Type} [CommRing k₁] [CommRing A₁] [Algebra (MvPolynomial X₁ k₁) A₁]
  [Algebra.Etale (MvPolynomial X₁ k₁) A₁] [Fintype I₁] {p₁ : A₁ →+* qbar}
  {η : X₁ → Option I₁} (L₁ : Receiver.Lift k₁ p₁ η) (π : C.P.Cover B.ring →+* A₁)
  {J₁ : Type} [Fintype J₁] {E₁ : IntermediateField ℚ qbar} {d₁ : Axes J₁}
  (u₁ : Axes.Inputs d₁ E₁ I₁)

local notation "s₁" => u₁.plug (L₁.increments U₀ (π.comp R.coverBase))

set_option maxHeartbeats 400000 in
/-- The paired Taylor lift and the continued graph give the same
gate near the sample. The free coordinates can start at zero. -/
theorem pairedGate_near {P₀ : Type} [TopologicalSpace P₀] [LocallyConnectedSpace P₀]
    {D₀ : Set P₀} {y₀ : P₀} (τ : qbar →+* ℂ) (hD : D₀ ∈ 𝓝 y₀)
    (graph : P₀ → A →+* ℂ) (hstart : graph y₀ = τ.comp u)
    (hgraph : ∀ x, ContinuousOn (fun y => graph y x) D₀)
    (b : (A →+* ℂ) → ℂ → R.M.D.R →+* ℂ)
    (hb : ∀ y ∈ D₀, R.seedDiscAt H₀ L₀ (xb (graph y)) (b (graph y)))
    (hρ : 1 < ρ) (hr : ∀ z ∈ ball (0 : Λ → ℂ) ρ, ∀ l, H₀ * (1 + L₀) < W l →
      ‖scale e W l z‖ ^ (e l).val < exp (-H₀ * (1 + L₀)))
    (hσ : e iσ = 1) (hs : H₀ * (1 + L₀) < W iσ) (hk : H₀ * (1 + L₀) < W iκ)
    (hκ : (e iκ).val = e₀.val)
    {ink : Ink (U₀).Var}
    (hlit : ∀ {l : ℕ} {Z : Type} (j : Fin (l + 1) → J) (shear : Fin (l + 1) → Equiv.Perm Z)
      (γ : ((X₀).route j shear).Markings M₀ U₀), Lit ink ((X₀).route j shear) γ)
    (hsmall : ∀ j, ∃ d > 0, ∀ z : (U₀).Var → ℂ, (∀ t, ‖z t‖ < d) →
      (∀ x, Absolute τ z (RoomEndpoint.series (lift j) x)) ∧
      (z none ≠ 0 → ∀ f, Absolute τ z ((lift j).marking f)))
    (ζ : Circle) (θ : Λ → Circle) (q₀ : (lev).A →+* ℂ)
    (act : (GL F.I (ZMod (2 ^ b₁))) → Equiv.Perm Y₀) (d m : ℕ)
    (shear : Fin (l + 1) → Equiv.Perm Y₀)
    (hs' : ink.h (Emb.ofCompleted none τ) (some 0) < W iσ)
    (hk' : ink.h (Emb.ofCompleted none τ) none < W iκ)
    (z : P₀ → J₁ → ℂ) (hz : ContinuousOn z D₀) (hz₀ : ∀ j ∈ d₁.free, z y₀ j = 0)
    (hzσ : ∀ y ∈ D₀, z y d₁.sigma = tint e W θ iσ)
    (hzκ : ∀ y ∈ D₀, z y d₁.cusp = (ζ : ℂ) * tint e W θ iκ)
    (hf : ∀ j, (u₁.val j).support.Finite)
    (χ : P₀ → A₁ →+* ℂ) (hχ : ∀ x, ContinuousOn (fun y => χ y x) D₀)
    (hg : ∀ y ∈ D₀, ∀ a, χ y (algebraMap (MvPolynomial X₁ k₁) A₁ (MvPolynomial.C a)) =
      τ (ground X₁ p₁ a))
    (hu : ∀ y ∈ D₀, ∀ j, χ y (coord k₁ A₁ j) =
      τ (p₁ (coord k₁ A₁ j)) + (η j).elim 0 (fun t => eval τ (z y) (u₁.val t)))
    (hχ₀ : χ y₀ = τ.comp p₁)
    (hp : p₁.comp π = xb u) (hπ : ∀ y ∈ D₀, (χ y).comp π = xb (graph y)) :
    let γ := routeAt shear
    let hkeep : none ∉ (s₁).moved := fun h => ((Axes.mem_moved U₀ _).mp h).1 rfl
    let hγ := fun j f => (hlit pr shear γ j).2.rooted s₁ hkeep f
    let G := gate (M := M₀) HahnSeries.C act d m shear fun j =>
      substMarking s₁ (γ j).1 (hγ j)
    ∀ᶠ y in 𝓝 y₀, ∃ hg : AbsoluteGate τ (z y) G,
      (gate (M := M₀) τ act d m shear fun j =>
        (lev).push (g (pr j)) (R.seedSample hdiv (pr j) (R.onSheet hdiv inc (graph y) (pr j))
          (b (graph y)) e W iσ iκ ρ ζ θ q₀)) =
      evalUnit τ (z y) G hg := by
  intro γ hkeep hγ G
  have hns : ‖tint e W θ iσ‖ = exp (-W iσ) := by simp [norm_tint, rad, hσ]
  have hnk : ‖(ζ : ℂ) * tint e W θ iκ‖ = exp (-(W iκ / ((M₀).e.val : ℝ))) := by
    rw [norm_mul, Circle.norm_coe, one_mul, norm_tint, rad, hκ]
    rfl
  obtain ⟨V, hV, ho, hv, hc, hw, he⟩ :=
    exists_mark_neighbourhood L₁ (π.comp R.coverBase) τ hD z hz hz₀ hf χ hχ hg hu hχ₀
      hs' hk' hns hnk hzσ hzκ (hlit pr shear γ)
  filter_upwards [ho.mem_nhds hv] with y hy
  refine R.displacedGate_eval hdiv inc u h₀ hi pr g τ hc.isPreconnected
    graph hv hstart (fun x => (hgraph x).mono hV) b (fun t h => hb t (hV h)) hρ hr hσ hs hk hκ
    hlit hsmall ζ θ q₀ act d m shear s₁ z hkeep hw (fun t h => (he t h).2.2.1)
    (fun t h => (he t h).2.1) ?_ y hy (he y hy).2.2.2
  intro t ht j
  have hts := hzσ t (hV ht)
  have hr' : ‖z t d₁.sigma‖ < exp (-H₀ * (1 + L₀)) := by
    rw [hts, hns, Real.exp_lt_exp, neg_mul]
    exact neg_lt_neg hs
  have hj := R.discAt_plug F b₀ L₁ u₁ τ π
    (xb (graph t)) (b (graph t)) (hb t (hV ht)) (z t) hr' (fun x => ((he t ht).1 (π x)).1)
    (fun x => (((he t ht).1 (π x)).2).trans (RingHom.congr_fun (hπ t (hV ht)) x)) j
  rw [hts] at hj
  exact hj.trans (congrArg (fun a => τ a + subPt s₁ τ (z t) (some j))
    (RingHom.congr_fun hp (R.coverBase ((U₀).u j))))

end SeedLine

namespace BlockModel

variable [IsAlgClosed k] [IsDomain T]
  {A : Type} {Y : A → T} (R : BlockModel C p q P Q Y)
  {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {c : E} {a : LegendreBlock.Pair c}

variable {Λ₀ : Type} [DecidableEq Λ₀]
  (paths : Λ₀ → Pass R.cage.W (chart c).U)
  (frames : ∀ i, BlockFrames R.cage a (paths i))
  (levels : Λ₀ → ℕ)

local notation "N₁" => C.P.Cover B.ring
local notation "Γ" b => GL (Ix × Ix) (ZMod (2 ^ b))
local notation "levelAt" i => R.lineLevel (frames i) (levels i)
variable {Λ : Type} [Fintype Λ] {e : Λ → ℕ+} {W : Λ → ℝ}
  {iσ iκ : Λ} {H₀ L₀ ρ : ℝ}

variable [DecidableEq J] {Y₀ : Type} [Fintype Y₀] [DecidableEq Y₀]
  {l b₀ : ℕ}

local notation "allPaths" => (fun t : Λ₀ × J => paths (Prod.fst t))
local notation "allFrames" => (fun t : Λ₀ × J => frames (Prod.fst t))
local notation "allLevels" => (fun t : Λ₀ × J => levels (Prod.fst t))
local notation "Towers" =>
  (⨂[N₁] t : Λ₀ × J, R.sheet (frames (Prod.fst t)) (levels (Prod.fst t)) (Prod.snd t))
local notation "sample" => R.sampleMark allPaths allFrames allLevels Prod.snd

open Arith LocalSplitting FullRows Specialize EndpointBase

local notation "xb" => R.coverReading allPaths allFrames allLevels Prod.snd

variable (u : (⨂[C.P.Cover B.ring] t : Λ₀ × J,
    R.sheet (frames t.1) (levels t.1) t.2) →+* qbar)
  (i : Λ₀) (h₀ : 1 ≤ b₀) (hi : b₀ ≤ levels i)
  (pr : Fin (l + 1) → J) (g : J → GL (Ix × Ix) (ZMod (2 ^ levels i)))

local notation "U₀" => R.M.D.coords R.M.line R.M.cusp (BlockFrames.level (frames i) b₀)
local notation "M₀" => R.marked (frames i) h₀ hi (RingHom.comp (xb u) R.coverBase)
local notation "X₀" => R.spread (BlockFrames.level (frames i) b₀)
local notation "sheet" j => R.sampledSheet paths frames levels u i j
local notation "lift" j => R.roomLift (frames i) (levels i) j h₀ hi (xb u) (sheet j)

local notation "routeAt" sh => R.sampledRoute paths frames levels u i h₀ hi pr g sh

open Receiver

variable {k₁ A₁ X₁ I₁ : Type} [CommRing k₁] [CommRing A₁] [Algebra (MvPolynomial X₁ k₁) A₁]
  [Algebra.Etale (MvPolynomial X₁ k₁) A₁] [Fintype I₁] {p₁ : A₁ →+* qbar}
  {η : X₁ → Option I₁} (L₁ : Receiver.Lift k₁ p₁ η) (π : C.P.Cover B.ring →+* A₁)
  {J₁ : Type} [Fintype J₁] {E₁ : IntermediateField ℚ qbar} {d₁ : Axes J₁}
  (u₁ : Axes.Inputs d₁ E₁ I₁)

local notation "s₁" => u₁.plug (L₁.increments U₀ (π.comp R.coverBase))

set_option maxHeartbeats 400000 in
/-- The paired Taylor lift and the continued graph give the same
gate near the sample. The free coordinates can start at zero. -/
theorem pairedGate_near {P₀ : Type} [TopologicalSpace P₀] [LocallyConnectedSpace P₀]
    {D₀ : Set P₀} {y₀ : P₀} (τ : qbar →+* ℂ) (hD : D₀ ∈ 𝓝 y₀)
    (graph : P₀ → Towers →+* ℂ) (hstart : graph y₀ = τ.comp u)
    (hgraph : ∀ x, ContinuousOn (fun y => graph y x) D₀)
    (b : (Towers →+* ℂ) → ℂ → R.M.D.R →+* ℂ)
    (hb : ∀ y ∈ D₀, R.discAt allPaths allFrames allLevels Prod.snd H₀ L₀ b (graph y))
    (hρ : 1 < ρ) (hr : ∀ z ∈ ball (0 : Λ → ℂ) ρ, ∀ l, H₀ * (1 + L₀) < W l →
      ‖scale e W l z‖ ^ (e l).val < exp (-H₀ * (1 + L₀)))
    (hσ : e iσ = 1) (hs : H₀ * (1 + L₀) < W iσ) (hk : H₀ * (1 + L₀) < W iκ)
    (hκ : (e iκ).val = Nat.card (Γ (levels i)))
    {ink : Ink (U₀).Var}
    (hlit : ∀ {l : ℕ} {Z : Type} (j : Fin (l + 1) → J) (shear : Fin (l + 1) → Equiv.Perm Z)
      (γ : ((X₀).route j shear).Markings M₀ U₀), Lit ink ((X₀).route j shear) γ)
    (hsmall : ∀ j, ∃ d > 0, ∀ z : (U₀).Var → ℂ, (∀ t, ‖z t‖ < d) →
      (∀ x, Absolute τ z (RoomEndpoint.series (lift j) x)) ∧
      (z none ≠ 0 → ∀ f, Absolute τ z ((lift j).marking f)))
    (ζ : Circle) (θ : Λ → Circle) (q₀ : (levelAt i).A →+* ℂ)
    (act : (Γ (levels i)) → Equiv.Perm Y₀) (d m : ℕ)
    (shear : Fin (l + 1) → Equiv.Perm Y₀)
    (hs' : ink.h (Emb.ofCompleted none τ) (some 0) < W iσ)
    (hk' : ink.h (Emb.ofCompleted none τ) none < W iκ)
    (z : P₀ → J₁ → ℂ) (hz : ContinuousOn z D₀) (hz₀ : ∀ j ∈ d₁.free, z y₀ j = 0)
    (hzσ : ∀ y ∈ D₀, z y d₁.sigma = tint e W θ iσ)
    (hzκ : ∀ y ∈ D₀, z y d₁.cusp = (ζ : ℂ) * tint e W θ iκ)
    (hf : ∀ j, (u₁.val j).support.Finite)
    (χ : P₀ → A₁ →+* ℂ) (hχ : ∀ x, ContinuousOn (fun y => χ y x) D₀)
    (hg : ∀ y ∈ D₀, ∀ a, χ y (algebraMap (MvPolynomial X₁ k₁) A₁ (MvPolynomial.C a)) =
      τ (ground X₁ p₁ a))
    (hu : ∀ y ∈ D₀, ∀ j, χ y (coord k₁ A₁ j) =
      τ (p₁ (coord k₁ A₁ j)) + (η j).elim 0 (fun t => eval τ (z y) (u₁.val t)))
    (hχ₀ : χ y₀ = τ.comp p₁)
    (hp : p₁.comp π = xb u) (hπ : ∀ y ∈ D₀, (χ y).comp π = xb (graph y)) :
    let γ := routeAt shear
    let hkeep : none ∉ (s₁).moved := fun h => ((Axes.mem_moved U₀ _).mp h).1 rfl
    let hγ := fun j f => (hlit pr shear γ j).2.rooted s₁ hkeep f
    let G := gate (M := M₀) HahnSeries.C act d m shear fun j =>
      substMarking s₁ (γ j).1 (hγ j)
    ∀ᶠ y in 𝓝 y₀, ∃ hg : AbsoluteGate τ (z y) G,
      (gate (M := M₀) τ act d m shear fun j =>
        (levelAt i).push (g (pr j)) (sample b e W iσ iκ ρ (i, pr j) ζ θ q₀ (graph y))) =
      evalUnit τ (z y) G hg := by
  let inc (j : J) : R.sheet (frames i) (levels i) j →ₐ[N₁] Towers :=
    PiTensorProduct.singleAlgHom (R := N₁)
      (A := fun t : Λ₀ × J => R.sheet (frames t.1) (levels t.1) t.2) (i, j)
  have fromLine := R.toSeedLine.pairedGate_near (A := Towers)
    (F := (frames i).toSeedFrames) (b₁ := levels i)
    (e₀ := (frames i).toSeedFrames.order (levels i)) (e := e) (W := W)
    (iσ := iσ) (iκ := iκ) (H₀ := H₀) (L₀ := L₀) (ρ := ρ) (ink := ink)
    (P₀ := P₀) (y₀ := y₀)
    (l := l) (b₀ := b₀) (Y₀ := Y₀) (D₀ := D₀)
    (k₁ := k₁) (A₁ := A₁) (X₁ := X₁) (I₁ := I₁) (p₁ := p₁) (η := η)
    (J₁ := J₁) (d₁ := d₁) (E₁ := E₁)
    dvd_rfl
  exact fromLine inc u h₀ hi pr g L₁ π u₁ τ hD graph hstart hgraph b hb hρ hr hσ hs hk hκ
    hlit hsmall ζ θ q₀ act d m shear hs' hk' z hz hz₀ hzσ hzκ hf χ hχ hg hu hχ₀ hp hπ

end BlockModel
end SectionConjecture.LogBound.TraceCharts
