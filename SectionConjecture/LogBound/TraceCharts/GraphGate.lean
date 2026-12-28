import SectionConjecture.LogBound.TraceCharts.PairedGate
import SectionConjecture.LogBound.TraceCharts.ReadPoint

/-!
# Keeping a single graph lift for all the samples

Trmean 243–250. The graph point is chosen in the ordinary parameters
with both special coordinates set to zero. Replacing those coordinates
by the sigma and cusp samples leaves the point unchanged. Thus the
sheet can be fixed before the phases and the route are chosen.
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

/-- Keep the two sample coordinates fixed and use the given tuple
at every other coordinate. -/
def holdSample {J : Type} (d : Axes J) (s t : ℂ) (y : J → ℂ) (j : J) : ℂ :=
  if j = d.cusp then t else if j = d.sigma then s else y j

theorem continuous_holdSample {J : Type} (d : Axes J) (s t : ℂ) :
    Continuous (holdSample d s t) := by
  refine continuous_pi fun j => ?_
  by_cases hc : j = d.cusp
  · simp [holdSample, hc, continuous_const]
  by_cases hs : j = d.sigma <;> simp [holdSample, hc, hs, continuous_const, continuous_apply]

theorem holdSample_free {J : Type} [Fintype J] (d : Axes J) (s t : ℂ)
    (y : J → ℂ) (j : J) (hj : j ∈ d.free) : holdSample d s t y j = y j := by
  obtain ⟨hc, hs⟩ := (d.mem_free j).mp hj
  simp [holdSample, hc, hs]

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

/-- A single graph in the ordinary roots works at every pair of
sample phases. The graph and the formal marking share only the
restriction to the translated cover. -/
theorem graphGate_near (τ : qbar →+* ℂ)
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
    (ζ : Circle) (θ : Λ → Circle) (q₀ : (lev).A →+* ℂ)
    (act : (GL F.I (ZMod (2 ^ b₁))) → Equiv.Perm Y₀) (d m : ℕ)
    (shear : Fin (l + 1) → Equiv.Perm Y₀)
    (hs' : ink.h (Emb.ofCompleted none τ) (some 0) < W iσ)
    (hk' : ink.h (Emb.ofCompleted none τ) none < W iκ)
    (hf : ∀ j, (u₁.val j).support.Finite) :
    let γ := routeAt shear
    let hkeep : none ∉ (s₁).moved := fun h => ((Axes.mem_moved U₀ _).mp h).1 rfl
    let hγ := fun j f => (hlit pr shear γ j).2.rooted s₁ hkeep f
    let G := gate (M := M₀) HahnSeries.C act d m shear fun j =>
      substMarking s₁ (γ j).1 (hγ j)
    let z := holdSample d₁ (tint e W θ iσ) ((ζ : ℂ) * tint e W θ iκ)
    ∀ᶠ y in 𝓝 0, ∃ hg : AbsoluteGate τ (z y) G,
      (gate (M := M₀) τ act d m shear fun j =>
        (lev).push (g (pr j)) (R.seedSample hdiv (pr j) (R.onSheet hdiv inc (graph y) (pr j))
          (b (graph y)) e W iσ iκ ρ ζ θ q₀)) =
      evalUnit τ (z y) G hg := by
  intro γ hkeep hγ G z
  have hz : Continuous z := continuous_holdSample _ _ _
  have h0 : ∀ j ∈ d₁.free, z 0 j = 0 := holdSample_free _ _ _ 0
  obtain ⟨U, hu, hu₀, hc, ha⟩ :=
    readPoint_near L₁ u₁ τ hf (z₀ := 0) (fun j _ => rfl)
  obtain ⟨V, hv, hv₀, -, ha'⟩ := readPoint_near L₁ u₁ τ hf h0
  have hd : D₀ ∩ (U ∩ z ⁻¹' V) ∈ 𝓝 0 :=
    inter_mem hD (inter_mem (hu.mem_nhds hu₀) (hz.continuousAt (hv.mem_nhds hv₀)))
  have he (y) (hy : y ∈ D₀ ∩ (U ∩ z ⁻¹' V)) : readPoint L₁ u₁ τ y = readPoint L₁ u₁ τ (z y) := by
    refine RingHom.ext fun x => ?_
    rw [readPoint_apply L₁ u₁ τ (ha y hy.2.1), readPoint_apply L₁ u₁ τ (ha' _ hy.2.2)]
    exact (eval_read_congr L₁ u₁ τ (holdSample_free _ _ _ y) x).symm
  refine R.pairedGate_near hdiv inc u h₀ hi pr g L₁ π u₁ τ hd graph hstart
    (fun x => (hgraph x).mono Set.inter_subset_left) b (fun y hy => hb y hy.1)
    hρ hr hσ hs hk hκ hlit hsmall ζ θ q₀ act d m shear hs' hk' z hz.continuousOn h0
    (fun y _ => ?_) (fun y _ => ?_) hf (readPoint L₁ u₁ τ)
    (fun x => (hc x).continuousOn.mono (fun y h => h.2.1)) (fun y _ => readPoint_ground _ _ _ y)
    (fun y hy j => ?_) (readPoint_zero _ _ _ (fun j _ => rfl)) hp (fun y h => hπ y h.1)
  · simp [z, holdSample, Ne.symm d₁.ne]
  · simp [z, holdSample]
  · rw [he y hy]
    exact readPoint_coord L₁ u₁ τ (ha' _ hy.2.2) j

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
/-- A single graph in the ordinary roots works at every pair of
sample phases. The graph and the formal marking share only the
restriction to the translated cover. -/
theorem graphGate_near (τ : qbar →+* ℂ)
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
    (ζ : Circle) (θ : Λ → Circle) (q₀ : (levelAt i).A →+* ℂ)
    (act : (Γ (levels i)) → Equiv.Perm Y₀) (d m : ℕ)
    (shear : Fin (l + 1) → Equiv.Perm Y₀)
    (hs' : ink.h (Emb.ofCompleted none τ) (some 0) < W iσ)
    (hk' : ink.h (Emb.ofCompleted none τ) none < W iκ)
    (hf : ∀ j, (u₁.val j).support.Finite) :
    let γ := routeAt shear
    let hkeep : none ∉ (s₁).moved := fun h => ((Axes.mem_moved U₀ _).mp h).1 rfl
    let hγ := fun j f => (hlit pr shear γ j).2.rooted s₁ hkeep f
    let G := gate (M := M₀) HahnSeries.C act d m shear fun j =>
      substMarking s₁ (γ j).1 (hγ j)
    let z := holdSample d₁ (tint e W θ iσ) ((ζ : ℂ) * tint e W θ iκ)
    ∀ᶠ y in 𝓝 0, ∃ hg : AbsoluteGate τ (z y) G,
      (gate (M := M₀) τ act d m shear fun j =>
        (levelAt i).push (g (pr j)) (sample b e W iσ iκ ρ (i, pr j) ζ θ q₀ (graph y))) =
      evalUnit τ (z y) G hg := by
  let inc (j : J) : R.sheet (frames i) (levels i) j →ₐ[N₁] Towers :=
    PiTensorProduct.singleAlgHom (R := N₁)
      (A := fun t : Λ₀ × J => R.sheet (frames t.1) (levels t.1) t.2) (i, j)
  have fromLine := R.toSeedLine.graphGate_near (A := Towers)
    (F := (frames i).toSeedFrames) (b₁ := levels i)
    (e₀ := (frames i).toSeedFrames.order (levels i)) (e := e) (W := W)
    (iσ := iσ) (iκ := iκ) (H₀ := H₀) (L₀ := L₀) (ρ := ρ) (ink := ink)
    (l := l) (b₀ := b₀) (Y₀ := Y₀) (D₀ := D₀)
    (k₁ := k₁) (A₁ := A₁) (X₁ := X₁) (I₁ := I₁) (p₁ := p₁) (η := η)
    (J₁ := J₁) (d₁ := d₁) (E₁ := E₁)
    dvd_rfl
  exact fromLine inc u h₀ hi pr g L₁ π u₁ τ graph hstart hD hgraph hp hπ b hb hρ hr hσ hs hk hκ
    hlit hsmall ζ θ q₀ act d m shear hs' hk' hf

end BlockModel
end SectionConjecture.LogBound.TraceCharts
