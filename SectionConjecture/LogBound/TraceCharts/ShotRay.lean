import SectionConjecture.LogBound.TraceCharts.ShotWire
import SectionConjecture.LogBound.MarkedCharts.RoomPolydisk

/-!
# Reading the physical gate on the lifted ray

Trmark 190–218 and trmean 217–250. Keep the reference wire on its
original sheet, using the reindexed joint sheet for analytic continuation.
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

variable [DecidableEq J] {l b₀ : ℕ}

local notation "allPaths" => (fun t : Λ₀ × J => paths (Prod.fst t))
local notation "allFrames" => (fun t : Λ₀ × J => frames (Prod.fst t))
local notation "allLevels" => (fun t : Λ₀ × J => levels (Prod.fst t))
local notation "Towers" =>
  (⨂[N₁] t : Λ₀ × J, R.sheet (frames (Prod.fst t)) (levels (Prod.fst t)) (Prod.snd t))

open Arith LocalSplitting FullRows Specialize EndpointBase

local notation "xb" => R.coverReading allPaths allFrames allLevels Prod.snd

variable (i : Λ₀) (h₀ : 1 ≤ b₀) (hi : b₀ ≤ levels i)
  (pr : Fin (l + 1) → J) (g : J → GL (Ix × Ix) (ZMod (2 ^ levels i)))

local notation "U₀" => R.M.D.coords R.M.line R.M.cusp (BlockFrames.level (frames i) b₀)
local notation "X₀" => R.spread (BlockFrames.level (frames i) b₀)

open Receiver

variable {k₁ A₁ X₁ I₁ : Type} [CommRing k₁] [CommRing A₁] [Algebra (MvPolynomial X₁ k₁) A₁]
  [Fintype I₁] {p₁ : A₁ →+* qbar}
  {η : X₁ → Option I₁} (L₁ : Receiver.Lift k₁ p₁ η)
  {J₁ : Type} [Fintype J₁] {E₁ : IntermediateField ℚ qbar} {d₁ : Axes J₁}
  (u₁ : Axes.Inputs d₁ E₁ I₁)

variable (ink : Ink (R.M.D.coords R.M.line R.M.cusp (BlockFrames.level (frames i) b₀)).Var)

variable (v : (⨂[C.P.Cover B.ring] t : Λ₀ × J,
    R.sheet (frames t.1) (levels t.1) t.2) →+* qbar)
    (π' : C.P.Cover B.ring →+* A₁)

local notation "M₁" => R.marked (frames i) h₀ hi (RingHom.comp (xb v) R.coverBase)
local notation "new₁" => u₁.plug (L₁.increments U₀ (π'.comp R.coverBase))
local notation "visit₁" sh' => R.sampledRoute paths frames levels v i h₀ hi pr g sh'

variable (v₀ : R.M.D.R →+* qbar) (q₀ : (R.lineLevel (frames i) (levels i)).A →+* ℂ)

local notation "lift₁" j => R.roomLift (frames i) (levels i) j h₀ hi (xb v)
  (R.sampledSheet paths frames levels v i j)

variable [Algebra.Etale (MvPolynomial X₁ k₁) A₁]

private theorem smallRoom {S : Bottom} {M : MarkedChart S} {U : Coords S}
    (L : M.RoomLift U) (τ : qbar →+* ℂ) :
    ∃ d > 0, ∀ z : U.Var → ℂ, (∀ t, ‖z t‖ < d) →
      (∀ x, Absolute τ z (RoomEndpoint.series L x)) ∧
      (z none ≠ 0 → ∀ f, Absolute τ z (L.marking f)) := by
  obtain ⟨d, hd, hr⟩ := MarkedCharts.Convergence.room_polydisk L τ
  exact ⟨d, hd, fun z hz => (hr z hz).2⟩

set_option maxHeartbeats 400000 in
private theorem shot_read [DecidableEq Λ] {Z₀ : Type} [Fintype Z₀] [DecidableEq Z₀] {N₀ : ℕ} (τ : qbar →+* ℂ)
    (graph : (J₁ → ℂ) → Towers →+* ℂ) (hstart : graph 0 = τ.comp v)
    {D₀ : Set (J₁ → ℂ)} (hD : D₀ ∈ 𝓝 0)
    (hgraph : ∀ x, ContinuousOn (fun y => graph y x) D₀)
    (hp : p₁.comp π' = xb v)
    (hh : ∀ y ∈ D₀, (readPoint L₁ u₁ τ y).comp π' = xb (graph y))
    (b : (Towers →+* ℂ) → ℂ → R.M.D.R →+* ℂ)
    (hb : ∀ y ∈ D₀, R.discAt allPaths allFrames allLevels Prod.snd H₀ L₀ b (graph y))
    (hρ : 1 < ρ) (hr : ∀ z ∈ ball (0 : Λ → ℂ) ρ, ∀ l, H₀ * (1 + L₀) < W l →
      ‖scale e W l z‖ ^ (e l).val < exp (-H₀ * (1 + L₀)))
    (hs : H₀ * (1 + L₀) < W iσ) (hk : H₀ * (1 + L₀) < W iκ)
    (hs' : ink.h (Emb.ofCompleted none τ) (some 0) < W iσ)
    (hk' : ink.h (Emb.ofCompleted none τ) none < W iκ)
    (hf : ∀ j, (u₁.val j).support.Finite)
    (ψ : J₁ ↪ Λ) (hψ : ψ d₁.sigma = iσ) (hψ' : ψ d₁.cusp = iκ)
    (hσ : e iσ = 1) (hκ : (e iκ).val = Nat.card (Γ (levels i)))
    (hlit' : ∀ {l : ℕ} {Z : Type} (j : Fin (l + 1) → J) (shear : Fin (l + 1) → Equiv.Perm Z)
      (γ : ((X₀).route j shear).Markings M₁ U₀), Lit ink ((X₀).route j shear) γ)
    (act₀ : (Γ (levels i)) → Equiv.Perm Z₀) (D m : ℕ)
    (sh₀ : Fin (l + 1) → Equiv.Perm Z₀)
    (ω : Circle) (θ : Λ → Circle) (x : J₁ → ℂ) (hx : ∀ j ∈ d₁.free, x j = tint e W θ (ψ j)) :
    let γ := visit₁ sh₀
    let hkeep : none ∉ (new₁).moved := fun h => ((Axes.mem_moved U₀ _).mp h).1 rfl
    let hγ := fun j f => (hlit' pr sh₀ γ j).2.rooted new₁ hkeep f
    let G₀ := gate (M := M₁) HahnSeries.C act₀ D m sh₀ fun j =>
      substMarking new₁ (γ j).1 (hγ j)
    ∀ᶠ t : ℂ in 𝓝 0, ∀ a₀ : Fin N₀, ∀ k₀ : Fin 1,
      let y := ordinaryRay d₁ (FourierPump.read iσ iκ ω (tint e W θ) a₀ k₀ ∘ ψ) t
      ∃ h : AbsoluteGate τ y G₀,
        (gate (M := M₁) τ act₀ D m sh₀ fun j =>
          (levelAt i).push (g (pr j))
            (R.sampleMark allPaths allFrames allLevels Prod.snd b e W iσ iκ ρ (i, pr j)
            (ω ^ k₀.val) (angles iσ a₀ θ) q₀ (graph (t • x)))) =
          evalUnit τ y G₀ h :=
  R.graphGate_read_ray (N₀ := N₀) (d₀ := 1) paths frames levels v i h₀ hi pr g
    L₁ π' u₁ τ graph hstart hD hgraph hp hh b hb hρ hr hσ hs hk hκ hlit'
    (fun j => smallRoom (lift₁ j) τ) ω θ q₀ act₀ D m sh₀ hs' hk' hf ψ hψ hψ' x hx

set_option maxHeartbeats 400000 in
/-- Evaluate one physical belt on an analytic lift. The formal gate may be
built on another lift as long as it reads the same substituted walk. -/
theorem beltAtom_ray [DecidableEq Λ] {Z₀ : Type} [Fintype Z₀] [DecidableEq Z₀] {N₀ : ℕ} (τ : qbar →+* ℂ)
    (graph : (J₁ → ℂ) → Towers →+* ℂ) (hstart : graph 0 = τ.comp v)
    {D₀ : Set (J₁ → ℂ)} (hD : D₀ ∈ 𝓝 0)
    (hgraph : ∀ x, ContinuousOn (fun y => graph y x) D₀)
    (hp : p₁.comp π' = xb v)
    (hh : ∀ y ∈ D₀, (readPoint L₁ u₁ τ y).comp π' = xb (graph y))
    (b : (Towers →+* ℂ) → ℂ → R.M.D.R →+* ℂ)
    (hb : ∀ y ∈ D₀, R.discAt allPaths allFrames allLevels Prod.snd H₀ L₀ b (graph y))
    (hρ : 1 < ρ) (hr : ∀ z ∈ ball (0 : Λ → ℂ) ρ, ∀ l, H₀ * (1 + L₀) < W l →
      ‖scale e W l z‖ ^ (e l).val < exp (-H₀ * (1 + L₀)))
    (hs : H₀ * (1 + L₀) < W iσ) (hk : H₀ * (1 + L₀) < W iκ)
    (hs' : ink.h (Emb.ofCompleted none τ) (some 0) < W iσ)
    (hk' : ink.h (Emb.ofCompleted none τ) none < W iκ)
    (hf : ∀ j, (u₁.val j).support.Finite)
    (ψ : J₁ ↪ Λ) (hψ : ψ d₁.sigma = iσ) (hψ' : ψ d₁.cusp = iκ)
    (hσ : e iσ = 1) (hκ : (e iκ).val = Nat.card (Γ (levels i)))
    (hlit' : ∀ {l : ℕ} {Z : Type} (j : Fin (l + 1) → J) (shear : Fin (l + 1) → Equiv.Perm Z)
      (γ : ((X₀).route j shear).Markings M₁ U₀), Lit ink ((X₀).route j shear) γ)
    (act₀ : (Γ (levels i)) → Equiv.Perm Z₀) (D m : ℕ)
    (sh₀ : Fin (l + 1) → Equiv.Perm Z₀)
    (G₀ : Air J₁ qbar (Z₀ × Bool × Fin D))
    (hG : ∀ γ : Fin (l + 1) → (levelAt i).A →+* Puiseux J₁ qbar,
      (∀ j f, γ j f = (new₁).run (((visit₁ sh₀) j).1 f)) →
      G₀ = gate (R := Puiseux J₁ qbar) (M := M₁) HahnSeries.C act₀ D
        m sh₀ γ)
    (θ : Λ → Circle) (x : J₁ → ℂ) (hx : ∀ j ∈ d₁.free, x j = tint e W θ (ψ j)) :
    ∀ᶠ t : ℂ in 𝓝 0, ∀ a₀ : Fin N₀, ∀ k₀ : Fin 1,
      let y := ordinaryRay d₁ (FourierPump.read iσ iκ 1 (tint e W θ) a₀ k₀ ∘ ψ) t
      ∃ h : AbsoluteGate τ y G₀,
        R.movingSample paths frames levels b i h₀ hi v₀ pr g q₀ τ act₀ D m sh₀ 1
          e W iσ iκ ρ θ (graph (t • x)) a₀ k₀ =
          evalUnit τ y G₀ h := by
  let γ := visit₁ sh₀
  have hkeep : none ∉ (new₁).moved := fun h => ((Axes.mem_moved U₀ _).mp h).1 rfl
  let δ := fun j => substMarking new₁ (γ j).1
    (fun f => (hlit' pr sh₀ γ j).2.rooted new₁ hkeep f)
  have eq := hG δ (fun _ _ => rfl)
  refine Eq.mpr (congrArg (fun G₁ : Air J₁ qbar (Z₀ × Bool × Fin D) =>
    ∀ᶠ t : ℂ in 𝓝 0, ∀ a₀ : Fin N₀, ∀ k₀ : Fin 1,
      let y := ordinaryRay d₁ (FourierPump.read iσ iκ 1 (tint e W θ) a₀ k₀ ∘ ψ) t
      ∃ h : AbsoluteGate τ y G₁,
        R.movingSample paths frames levels b i h₀ hi v₀ pr g q₀ τ act₀ D m sh₀ 1
          e W iσ iκ ρ θ (graph (t • x)) a₀ k₀ = evalUnit τ y G₁ h) eq) ?_
  exact R.shot_read (N₀ := N₀) paths frames levels i h₀ hi pr g L₁ u₁ ink
    v π' q₀ τ graph hstart hD hgraph hp hh b hb hρ hr hs hk
    hs' hk' hf ψ hψ hψ' hσ hκ hlit' act₀ D m sh₀ 1 θ x hx

end BlockModel
end SectionConjecture.LogBound.TraceCharts
