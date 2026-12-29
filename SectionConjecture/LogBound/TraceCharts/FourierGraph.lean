import SectionConjecture.LogBound.TraceCharts.GraphGate

/-!
# A simultaneous Fourier reading of the moving gate

Trmean 243–250. On a single neighbourhood in the ordinary roots,
read every Fourier entry of the gate from the same sheet. The
special coordinates have prescribed values, while the ordinary
arguments of the input palette vary on that neighbourhood.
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

section Slots

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux
open MovingGates SampleDisc Schanuel.Window

variable {J Λ : Type} [Fintype J] (d : Axes J) (ψ : J ↪ Λ) {js jc : Λ}
  (hs : ψ d.sigma = js) (hc : ψ d.cusp = jc)
  (e : Λ → ℕ+) (W : Λ → ℝ) (θ : Λ → Circle) (w : Λ → ℂ)
  (hwσ : w js = tint e W θ js) (hwκ : w jc = tint e W θ jc)
  {y : J → ℂ} (hw : ∀ j ∈ d.free, y j = w (ψ j))

include hs hc hwσ hwκ hw

/-- Recover the initial point on the chosen leaf. -/
theorem holdSample_tint :
    holdSample d (tint e W θ js) (tint e W θ jc) y = w ∘ ψ := by
  funext j
  by_cases hj : j = d.cusp
  · simp [holdSample, hj, hc, hwκ]
  by_cases hj' : j = d.sigma
  · simp [holdSample, hj', Ne.symm d.ne, hs, hwσ]
  have h := (d.mem_free j).mpr ⟨hj, hj'⟩
  exact (holdSample_free d _ _ y j h).trans (hw j h)

/-- Recover the phased point on the same leaf, leaving the ordinary
arguments unchanged for all samples and branches. -/
theorem holdSample_read [DecidableEq Λ] {n m : ℕ} (ω : Circle) (a : Fin n) (r : Fin m) :
    holdSample d (tint e W (angles js a θ) js)
      (((ω ^ r.val : Circle) : ℂ) * tint e W (angles js a θ) jc) y =
      FourierPump.read js jc ω w a r ∘ ψ := by
  funext j
  by_cases hj : j = d.cusp
  · have h : jc ≠ js := fun h => d.ne (ψ.injective (hc.trans (h.trans hs.symm)))
    simp [holdSample, hj, hc, h, hwκ, angles, Puiseux.tint, FourierPump.read, mul_comm]
  by_cases hj' : j = d.sigma
  · simp [holdSample, hj', Ne.symm d.ne, hs, hwσ, angles, Puiseux.tint,
      FourierPump.read, mul_assoc]
  have h := (d.mem_free j).mpr ⟨hj, hj'⟩
  have h₁ : ψ j ≠ jc := fun he => hj (ψ.injective (he.trans hc.symm))
  have h₂ : ψ j ≠ js := fun he => hj' (ψ.injective (he.trans hs.symm))
  simp [holdSample_free d _ _ y j h, hw j h, FourierPump.read, h₁, h₂]

end Slots

section Combine

/-- Intersect the finitely many neighbourhoods before fixing the
ordinary coordinates of the palette. -/
private theorem simultaneous_samples {J Λ : Type} [Fintype J] [DecidableEq Λ]
    (d : Axes J) (ψ : J ↪ Λ) {js jc : Λ} (hs : ψ d.sigma = js) (hc : ψ d.cusp = jc)
    (e : Λ → ℕ+) (W : Λ → ℝ) (θ : Λ → Circle) (ω : Circle) (n m : ℕ)
    (A : (J → ℂ) → Prop) (P : (J → ℂ) → Circle → (Λ → Circle) → (J → ℂ) → Prop)
    (hp : ∀ y ξ φ v, P y ξ φ v → A v)
    (h : ∀ ξ φ, ∀ᶠ y in 𝓝 0,
      P y ξ φ (holdSample d (tint e W φ js) ((ξ : ℂ) * tint e W φ jc) y)) :
    ∀ᶠ y in 𝓝 0, ∀ w : Λ → ℂ, w js = tint e W θ js → w jc = tint e W θ jc →
      (∀ j ∈ d.free, y j = w (ψ j)) → A (w ∘ ψ) ∧ ∀ a : Fin n, ∀ r : Fin m,
        P y (ω ^ r.val) (angles js a θ) (FourierPump.read js jc ω w a r ∘ ψ) := by
  have H := eventually_all.mpr fun a : Fin n =>
    eventually_all.mpr fun r : Fin m => h (ω ^ r.val) (angles js a θ)
  filter_upwards [h 1 θ, H] with y h₁ hy w hwσ hwκ hw
  constructor
  · have ha := hp _ _ _ _ h₁
    rwa [Circle.coe_one, one_mul, holdSample_tint d ψ hs hc e W θ w hwσ hwκ hw] at ha
  intro a r
  rw [← holdSample_read d ψ hs hc e W θ w hwσ hwκ hw ω a r]
  exact hy a r

end Combine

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
/-- The unphased gate is absolutely convergent, and all Fourier
samples give the indicated joint marking in both gate directions. -/
theorem graphGate_read [DecidableEq Λ] {N₀ d₀ : ℕ} (τ : qbar →+* ℂ)
    (graph : (J₁ → ℂ) → A →+* ℂ) (hstart : graph 0 = τ.comp u)
    {D₀ : Set (J₁ → ℂ)} (hD : D₀ ∈ 𝓝 0)
    (hgraph : ∀ x, ContinuousOn (fun y => graph y x) D₀)
    (hp : p₁.comp π = xb u)
    (hπ : ∀ y ∈ D₀, (readPoint L₁ u₁ τ y).comp π = xb (graph y))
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
    (ω : Circle) (θ : Λ → Circle) (q₀ : (lev).A →+* ℂ)
    (act : (GL F.I (ZMod (2 ^ b₁))) → Equiv.Perm Y₀) (d m : ℕ)
    (shear : Fin (l + 1) → Equiv.Perm Y₀)
    (hs' : ink.h (Emb.ofCompleted none τ) (some 0) < W iσ)
    (hk' : ink.h (Emb.ofCompleted none τ) none < W iκ)
    (hf : ∀ j, (u₁.val j).support.Finite)
    (ψ : J₁ ↪ Λ) (hψ : ψ d₁.sigma = iσ) (hψ' : ψ d₁.cusp = iκ) :
    let γ := routeAt shear
    let hkeep : none ∉ (s₁).moved := fun h => ((Axes.mem_moved U₀ _).mp h).1 rfl
    let hγ := fun j f => (hlit pr shear γ j).2.rooted s₁ hkeep f
    let G := gate (M := M₀) HahnSeries.C act d m shear fun j =>
      substMarking s₁ (γ j).1 (hγ j)
    ∀ᶠ y in 𝓝 0, ∀ w : Λ → ℂ, w iσ = tint e W θ iσ → w iκ = tint e W θ iκ →
      (∀ j ∈ d₁.free, y j = w (ψ j)) →
      AbsoluteGate τ (w ∘ ψ) G ∧ ∀ a : Fin N₀, ∀ r : Fin d₀,
      let v := FourierPump.read iσ iκ ω w a r ∘ ψ
      ∃ hg : AbsoluteGate τ v G,
        (gate (M := M₀) τ act d m shear fun j =>
          (lev).push (g (pr j)) (R.seedSample hdiv (pr j) (R.onSheet hdiv inc (graph y) (pr j))
            (b (graph y)) e W iσ iκ ρ (ω ^ r.val) (angles iσ a θ) q₀)) =
        evalUnit τ v G hg := by
  intro γ hkeep hγ G
  let P (y : J₁ → ℂ) (ζ : Circle) (φ : Λ → Circle) (v : J₁ → ℂ) :=
    ∃ hg : AbsoluteGate τ v G,
      (gate (M := M₀) τ act d m shear fun j =>
        (lev).push (g (pr j)) (R.seedSample hdiv (pr j) (R.onSheet hdiv inc (graph y) (pr j))
            (b (graph y)) e W iσ iκ ρ ζ φ q₀)) =
      evalUnit τ v G hg
  refine simultaneous_samples d₁ ψ hψ hψ' e W θ ω N₀ d₀ (fun v => AbsoluteGate τ v G) P
    (fun _ _ _ _ h => h.choose) ?_
  intro ζ φ
  exact R.graphGate_near hdiv inc u h₀ hi pr g L₁ π u₁ τ graph hstart hD hgraph hp hπ
    b hb hρ hr hσ hs hk hκ hlit hsmall ζ φ q₀ act d m shear hs' hk' hf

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
/-- The unphased gate is absolutely convergent, and all Fourier
samples give the indicated joint marking in both gate directions. -/
theorem graphGate_read [DecidableEq Λ] {N₀ d₀ : ℕ} (τ : qbar →+* ℂ)
    (graph : (J₁ → ℂ) → Towers →+* ℂ) (hstart : graph 0 = τ.comp u)
    {D₀ : Set (J₁ → ℂ)} (hD : D₀ ∈ 𝓝 0)
    (hgraph : ∀ x, ContinuousOn (fun y => graph y x) D₀)
    (hp : p₁.comp π = xb u)
    (hπ : ∀ y ∈ D₀, (readPoint L₁ u₁ τ y).comp π = xb (graph y))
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
    (ω : Circle) (θ : Λ → Circle) (q₀ : (levelAt i).A →+* ℂ)
    (act : (Γ (levels i)) → Equiv.Perm Y₀) (d m : ℕ)
    (shear : Fin (l + 1) → Equiv.Perm Y₀)
    (hs' : ink.h (Emb.ofCompleted none τ) (some 0) < W iσ)
    (hk' : ink.h (Emb.ofCompleted none τ) none < W iκ)
    (hf : ∀ j, (u₁.val j).support.Finite)
    (ψ : J₁ ↪ Λ) (hψ : ψ d₁.sigma = iσ) (hψ' : ψ d₁.cusp = iκ) :
    let γ := routeAt shear
    let hkeep : none ∉ (s₁).moved := fun h => ((Axes.mem_moved U₀ _).mp h).1 rfl
    let hγ := fun j f => (hlit pr shear γ j).2.rooted s₁ hkeep f
    let G := gate (M := M₀) HahnSeries.C act d m shear fun j =>
      substMarking s₁ (γ j).1 (hγ j)
    ∀ᶠ y in 𝓝 0, ∀ w : Λ → ℂ, w iσ = tint e W θ iσ → w iκ = tint e W θ iκ →
      (∀ j ∈ d₁.free, y j = w (ψ j)) →
      AbsoluteGate τ (w ∘ ψ) G ∧ ∀ a : Fin N₀, ∀ r : Fin d₀,
      let v := FourierPump.read iσ iκ ω w a r ∘ ψ
      ∃ hg : AbsoluteGate τ v G,
        (gate (M := M₀) τ act d m shear fun j =>
          (levelAt i).push (g (pr j)) (sample b e W iσ iκ ρ (i, pr j)
            (ω ^ r.val) (angles iσ a θ) q₀ (graph y))) = evalUnit τ v G hg := by
  let inc (j : J) : R.sheet (frames i) (levels i) j →ₐ[N₁] Towers :=
    PiTensorProduct.singleAlgHom (R := N₁)
      (A := fun t : Λ₀ × J => R.sheet (frames t.1) (levels t.1) t.2) (i, j)
  have fromLine := R.toSeedLine.graphGate_read (N₀ := N₀) (d₀ := d₀)
    (A := Towers)
    (F := (frames i).toSeedFrames) (b₁ := levels i)
    (e₀ := (frames i).toSeedFrames.order (levels i)) (e := e) (W := W)
    (iσ := iσ) (iκ := iκ) (H₀ := H₀) (L₀ := L₀) (ρ := ρ) (ink := ink)
    (l := l) (b₀ := b₀) (Y₀ := Y₀) (D₀ := D₀)
    (k₁ := k₁) (A₁ := A₁) (X₁ := X₁) (I₁ := I₁) (p₁ := p₁) (η := η)
    (J₁ := J₁) (d₁ := d₁) (E₁ := E₁)
    dvd_rfl
  exact fromLine inc u h₀ hi pr g L₁ π u₁ τ graph hstart hD hgraph hp hπ b hb hρ hr hσ hs hk hκ
    hlit hsmall ω θ q₀ act d m shear hs' hk' hf ψ hψ hψ'

end BlockModel
end SectionConjecture.LogBound.TraceCharts
