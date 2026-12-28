import SectionConjecture.LogBound.TraceCharts.SeedWire
import SectionConjecture.LogBound.TraceCharts.SeedGates
import SectionConjecture.LogBound.TraceCharts.GraphRay
import SectionConjecture.LogBound.MarkedCharts.RoomPolydisk

/-!
# The moving gate on a joint lift of all seed lines

Trmean 217–250. Restrict the graph to the rooms indexed by a single
seed, with the same base and the prescribed order of the common root.
The wire and its analytic continuation may use different lifts.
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

local notation "Towers" => AtOrder.joint a F levels e₀ he₀
local notation "N₁" => C.P.Cover B.ring

local notation "xb" => AtOrder.base a F levels e₀ he₀
local notation "levelAt" i => SeedLine.seedLevel (a.line i) (F i) (levels i)

variable {Λ : Type} [Fintype Λ] {e : Λ → ℕ+} {W : Λ → ℝ}
  {iσ iκ : Λ} {H₀ L₀ ρ : ℝ} {l b₀ : ℕ}
  (i : S) (h₀ : 1 ≤ b₀) (hi : b₀ ≤ levels i)
  (pr : Fin (l + 1) → J i) (g : J i → GL (F i).I (ZMod (2 ^ levels i)))

/-- Include all the vertex factors of one seed in the full frame product. -/
abbrev sheetInclusion (j : J i) :=
  PiTensorProduct.singleAlgHom (R := N₁) (A := AtOrder.sheet a F levels e₀ he₀) ⟨i, j⟩

/-- Restriction on the analytic graph selects the issued vertex itself. -/
theorem onSheet_eq_point {Ω : Type} [CommRing Ω] (u : Towers →+* Ω) (j : J i) :
    letI : Algebra ((C.atSeed i).P.Cover B.ring) Towers := inferInstanceAs (Algebra N₁ Towers)
    let proj := (a.line i).onSheet (A := Towers) (F := F i) (b₁ := levels i)
      (e₀ := e₀) (Ω := Ω) (he₀ i)
    proj (a.sheetInclusion F levels e₀ he₀ i) u j =
      AtOrder.point a F levels e₀ he₀ u ⟨i, j⟩ := rfl

set_option maxHeartbeats 400000 in
/-- The walk on the graph uses the same translated markings as the issued wire,
including at repeated vertices. -/
theorem onRoute_eq_sampledRoute {Y : Type} (u : Towers →+* qbar)
    (shear : Fin (l + 1) → Equiv.Perm Y) :
    letI : Algebra ((C.atSeed i).P.Cover B.ring) Towers := inferInstanceAs (Algebra N₁ Towers)
    let proj := (a.line i).onRoute (A := Towers) (F := F i) (b₁ := levels i)
      (e₀ := e₀) (Y₀ := Y) (l := l) (b₀ := b₀) (he₀ i)
    proj (a.sheetInclusion F levels e₀ he₀ i)
      u h₀ hi pr g shear = a.sampledRoute F levels e₀ he₀ u i h₀ hi pr g shear := rfl

local notation "U₀" => SeedLine.seedCoords (a.line i) (F i) b₀
local notation "X₀" => SeedLine.spread (a.line i) (SeedFrames.level (F i) b₀)

open Receiver

variable {k₁ A₁ X₁ I₁ : Type} [CommRing k₁] [CommRing A₁] [Algebra (MvPolynomial X₁ k₁) A₁]
  [Fintype I₁] {p₁ : A₁ →+* qbar}
  {η : X₁ → Option I₁} (L₁ : Receiver.Lift k₁ p₁ η)
  {J₁ : Type} [Fintype J₁] {E₁ : IntermediateField ℚ qbar} {d₁ : Axes J₁}
  (u₁ : Axes.Inputs d₁ E₁ I₁)

variable (ink : Ink ((a.line i).M.D.coords (a.line i).M.line
    (a.line i).M.cusp ((F i).level b₀)).Var)
  (v : AtOrder.joint a F levels e₀ he₀ →+* qbar)
  (π' : C.P.Cover B.ring →+* A₁)

local notation "M₁" => SeedLine.seedMarked (a.line i) (he₀ i) h₀ hi
  (RingHom.comp (xb v) (a.coverBase i))
local notation "new₁" => u₁.plug (L₁.increments U₀ (π'.comp (a.coverBase i)))
local notation "visit₁" sh' => a.sampledRoute F levels e₀ he₀ v i h₀ hi pr g sh'

variable (v₀ : (a.line i).M.D.R →+* qbar) (q₀ : ((a.line i).seedLevel (F i) (levels i)).A →+* ℂ)
  [Algebra.Etale (MvPolynomial X₁ k₁) A₁]

private theorem smallRoom {S : Bottom} {M : MarkedChart S} {U : Coords S}
    (L : M.RoomLift U) (τ : qbar →+* ℂ) :
    ∃ d > 0, ∀ z : U.Var → ℂ, (∀ t, ‖z t‖ < d) →
      (∀ x, Absolute τ z (RoomEndpoint.series L x)) ∧
      (z none ≠ 0 → ∀ f, Absolute τ z (L.marking f)) := by
  obtain ⟨d, hd, hr⟩ := MarkedCharts.Convergence.room_polydisk L τ
  exact ⟨d, hd, fun z hz => (hr z hz).2⟩

set_option maxHeartbeats 400000 in
private theorem shot_read [DecidableEq Λ] {Z₀ : Type} [Fintype Z₀] [DecidableEq Z₀]
    {N₀ : ℕ} (τ : qbar →+* ℂ)
    (graph : (J₁ → ℂ) → Towers →+* ℂ) (hstart : graph 0 = τ.comp v)
    {D₀ : Set (J₁ → ℂ)} (hD : D₀ ∈ 𝓝 0)
    (hgraph : ∀ x, ContinuousOn (fun y => graph y x) D₀)
    (hp : p₁.comp π' = xb v)
    (hh : ∀ y ∈ D₀, (readPoint L₁ u₁ τ y).comp π' = xb (graph y))
    (b : a.Discs)
    (hb : ∀ y ∈ D₀, a.onDiscs F levels e₀ he₀ b H₀ L₀ (graph y))
    (hρ : 1 < ρ) (hr : ∀ z ∈ ball (0 : Λ → ℂ) ρ, ∀ l, H₀ * (1 + L₀) < W l →
      ‖scale e W l z‖ ^ (e l).val < exp (-H₀ * (1 + L₀)))
    (hs : H₀ * (1 + L₀) < W iσ) (hk : H₀ * (1 + L₀) < W iκ)
    (hs' : ink.h (Emb.ofCompleted none τ) (some 0) < W iσ)
    (hk' : ink.h (Emb.ofCompleted none τ) none < W iκ)
    (hf : ∀ j, (u₁.val j).support.Finite)
    (ψ : J₁ ↪ Λ) (hψ : ψ d₁.sigma = iσ) (hψ' : ψ d₁.cusp = iκ)
    (hσ : e iσ = 1) (hκ : (e iκ).val = e₀.val)
    (hlit' : ∀ {l : ℕ} {Z : Type} (j : Fin (l + 1) → J i) (shear : Fin (l + 1) → Equiv.Perm Z)
      (γ : ((X₀).route j shear).Markings M₁ U₀), Lit ink ((X₀).route j shear) γ)
    (act₀ : GL (F i).I (ZMod (2 ^ levels i)) → Equiv.Perm Z₀) (D m : ℕ)
    (sh₀ : Fin (l + 1) → Equiv.Perm Z₀)
    (θ : Λ → Circle) (x : J₁ → ℂ) (hx : ∀ j ∈ d₁.free, x j = tint e W θ (ψ j)) :
    let γ := visit₁ sh₀
    let hkeep : none ∉ (new₁).moved := fun h => ((Axes.mem_moved U₀ _).mp h).1 rfl
    let hγ := fun j f => (hlit' pr sh₀ γ j).2.rooted new₁ hkeep f
    let G₀ := gate (M := M₁) HahnSeries.C act₀ D m sh₀ fun j =>
      substMarking new₁ (γ j).1 (hγ j)
    ∀ᶠ t : ℂ in 𝓝 0, ∀ a₀ : Fin N₀, ∀ k₀ : Fin 1,
      let y := ordinaryRay d₁ (FourierPump.read iσ iκ 1 (tint e W θ) a₀ k₀ ∘ ψ) t
      ∃ h : AbsoluteGate τ y G₀,
        (gate (M := M₁) τ act₀ D m sh₀ fun j =>
          (levelAt i).push (g (pr j))
            (a.readAt F levels e₀ he₀ b i (pr j) e W iσ iκ ρ ((1 : Circle) ^ k₀.val)
              (angles iσ a₀ θ) q₀ (graph (t • x)))) = evalUnit τ y G₀ h := by
  let : Algebra ((C.atSeed i).P.Cover B.ring) Towers := inferInstanceAs (Algebra N₁ Towers)
  let inc (j : J i) :=
    PiTensorProduct.singleAlgHom (R := N₁) (A := AtOrder.sheet a F levels e₀ he₀) ⟨i, j⟩
  have fromLine := (a.line i).graphGate_read_ray (N₀ := N₀) (d₀ := 1)
    (A := Towers) (F := F i) (b₁ := levels i) (e₀ := e₀) (e := e) (W := W)
    (iσ := iσ) (iκ := iκ) (H₀ := H₀) (L₀ := L₀) (ρ := ρ) (ink := ink)
    (l := l) (b₀ := b₀) (Y₀ := Z₀) (D₀ := D₀)
    (k₁ := k₁) (A₁ := A₁) (X₁ := X₁) (I₁ := I₁) (p₁ := p₁) (η := η)
    (J₁ := J₁) (d₁ := d₁) (E₁ := E₁) (he₀ i)
  exact fromLine inc v h₀ hi pr g L₁ π' u₁ τ graph hstart hD hgraph hp hh
    (fun w => b i (xb w)) (fun y hy => hb y hy i) hρ hr hσ hs hk hκ hlit'
    (fun j => smallRoom ((a.line i).seedRoomLift (he₀ i) j h₀ hi (xb v)
      (AtOrder.point a F levels e₀ he₀ v ⟨i,j⟩)) τ)
    1 θ q₀ act₀ D m sh₀ hs' hk' hf ψ hψ hψ' x hx

set_option maxHeartbeats 400000 in
/-- Evaluate one physical belt on an analytic lift. The formal gate may be
built on another lift as long as it reads the same substituted walk. -/
theorem beltAtom_ray [DecidableEq Λ] {Z₀ : Type} [Fintype Z₀] [DecidableEq Z₀]
    {N₀ : ℕ} (τ : qbar →+* ℂ)
    (graph : (J₁ → ℂ) → Towers →+* ℂ) (hstart : graph 0 = τ.comp v)
    {D₀ : Set (J₁ → ℂ)} (hD : D₀ ∈ 𝓝 0)
    (hgraph : ∀ x, ContinuousOn (fun y => graph y x) D₀)
    (hp : p₁.comp π' = xb v)
    (hh : ∀ y ∈ D₀, (readPoint L₁ u₁ τ y).comp π' = xb (graph y))
    (b : a.Discs)
    (hb : ∀ y ∈ D₀, a.onDiscs F levels e₀ he₀ b H₀ L₀ (graph y))
    (hρ : 1 < ρ) (hr : ∀ z ∈ ball (0 : Λ → ℂ) ρ, ∀ l, H₀ * (1 + L₀) < W l →
      ‖scale e W l z‖ ^ (e l).val < exp (-H₀ * (1 + L₀)))
    (hs : H₀ * (1 + L₀) < W iσ) (hk : H₀ * (1 + L₀) < W iκ)
    (hs' : ink.h (Emb.ofCompleted none τ) (some 0) < W iσ)
    (hk' : ink.h (Emb.ofCompleted none τ) none < W iκ)
    (hf : ∀ j, (u₁.val j).support.Finite)
    (ψ : J₁ ↪ Λ) (hψ : ψ d₁.sigma = iσ) (hψ' : ψ d₁.cusp = iκ)
    (hσ : e iσ = 1) (hκ : (e iκ).val = e₀.val)
    (hlit' : ∀ {l : ℕ} {Z : Type} (j : Fin (l + 1) → J i) (shear : Fin (l + 1) → Equiv.Perm Z)
      (γ : ((X₀).route j shear).Markings M₁ U₀), Lit ink ((X₀).route j shear) γ)
    (act₀ : GL (F i).I (ZMod (2 ^ levels i)) → Equiv.Perm Z₀) (D m : ℕ)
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
        a.movingSample F levels e₀ he₀ b i h₀ hi v₀ pr g q₀ τ act₀ D m sh₀ 1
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
        a.movingSample F levels e₀ he₀ b i h₀ hi v₀ pr g q₀ τ act₀ D m sh₀ 1
          e W iσ iκ ρ θ (graph (t • x)) a₀ k₀ = evalUnit τ y G₁ h) eq) ?_
  exact a.shot_read (N₀ := N₀) F levels e₀ he₀ i h₀ hi pr g L₁ u₁ ink
    v π' q₀ τ graph hstart hD hgraph hp hh b hb hρ hr hs hk
    hs' hk' hf ψ hψ hψ' hσ hκ hlit' act₀ D m sh₀ θ x hx

end SeedLines
end SectionConjecture.LogBound.TraceCharts
