import SectionConjecture.LogBound.TraceCharts.SeedShotRay

/-!
# A wire issued on one seed and read on the whole joint graph

Trmean 217–250. Compare the registered full gate with the continuation
along the ray, using the common order for every cusp.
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

variable {l b₀ : ℕ} (u : AtOrder.joint a F levels e₀ he₀ →+* qbar)
    (i : S) (h₀ : 1 ≤ b₀) (hi : b₀ ≤ levels i)
    (pr : Fin (l + 1) → J i) (g : J i → GL (F i).I (ZMod (2 ^ levels i)))

local notation "U₀" => SeedLine.seedCoords (a.line i) (F i) b₀
local notation "M₀" =>
  SeedLine.seedMarked (a.line i) (he₀ i) h₀ hi (RingHom.comp (xb u) (a.coverBase i))
local notation "X₀" => SeedLine.spread (a.line i) (SeedFrames.level (F i) b₀)
local notation "sheet" j => AtOrder.point a F levels e₀ he₀ u (Sigma.mk i j)

open Receiver
open SeedEstimates.ArchSlice (Wire issuedWire roomOrder issuedLaws)
open HodgeBounds.FourierGates (PrescribedBranch)
open HodgeBounds.CompositeHeights (Airy)

variable {k₁ A₁ X₁ I₁ : Type} [CommRing k₁] [CommRing A₁] [Algebra (MvPolynomial X₁ k₁) A₁]
  [Fintype I₁] {p₁ : A₁ →+* qbar}
  {η : X₁ → Option I₁} (L₁ : Receiver.Lift k₁ p₁ η) (π : C.P.Cover B.ring →+* A₁)
  {J₁ : Type} [Fintype J₁] [dec : DecidableEq J₁] {E₁ : IntermediateField ℚ qbar} {d₁ : Axes J₁}
  (u₁ : Axes.Inputs d₁ E₁ I₁)

variable {Λ : Type} [Fintype Λ] {e : Λ → ℕ+} {W : Λ → ℝ}
  {iσ iκ : Λ} {H₀ L₀ ρ : ℝ}

variable (ink : Ink
    ((a.line i).M.D.coords (a.line i).M.line (a.line i).M.cusp ((F i).level b₀)).Var)
    (hlit :
      let X' := (a.line i).spread ((F i).level b₀)
      let M' := a.sampledWireChart F levels e₀ he₀ u i h₀ hi
      let U' := (a.line i).M.D.coords (a.line i).M.line (a.line i).M.cusp ((F i).level b₀)
      ∀ {l : ℕ} {Z : Type} (j : Fin (l + 1) → J i) (shear : Fin (l + 1) → Equiv.Perm Z)
        (γ : (X'.route j shear).Markings M' U'), Lit ink (X'.route j shear) γ)
    (e₁ : J₁ → ℕ+) (C₁ B₁ : Airy qbar) (n₁ : ℕ) (T₁ : Option Nat.Primes → Finset J₁)
    (hsub :
      let M' := a.sampledWireChart F levels e₀ he₀ u i h₀ hi
      let U' := (a.line i).M.D.coords (a.line i).M.line (a.line i).M.cusp ((F i).level b₀)
      let s' := u₁.plug (L₁.increments U' (π.comp (a.coverBase i)))
      s'.Fits (rootOrders M' U') e₁ none ink (s'.after I₁ ink C₁ B₁ n₁ T₁))
    {ℓ : PrescribedBranch ℂ} (σ₁ : qbar →+* ℂ)
    (hd : (a.sampledWireChart F levels e₀ he₀ u i h₀ hi).e = ℓ.d)
    (depth : J₁ → ℝ) (hs₁ : depth d₁.sigma = ℓ.S true) (hc₁ : depth d₁.cusp = ℓ.S false)
    (phase : J₁ → Circle) (jets : ℕ) {band : TensorBand}
    (act : ∀ a j, GL (F i).I (ZMod (2 ^ levels i)) →* Equiv.Perm (band.area a j))
    (sh : ∀ a j, Fin (l + 1) → Equiv.Perm (band.area a j))

local notation "shot₀" => a.sampledWire F levels e₀ he₀ u i h₀ hi pr g L₁ π u₁
  ink hlit e₁ C₁ B₁ n₁ T₁ hsub σ₁ hd depth hs₁ hc₁ phase jets act sh

variable (v : AtOrder.joint a F levels e₀ he₀ →+* qbar)
    (hv : a.SameReadings F levels e₀ he₀ u v)
    (π' : C.P.Cover B.ring →+* A₁) (hπ : π.comp (a.coverBase i) = π'.comp (a.coverBase i))

local notation "M₁" =>
  SeedLine.seedMarked (a.line i) (he₀ i) h₀ hi (RingHom.comp (xb v) (a.coverBase i))
local notation "new₁" => u₁.plug (L₁.increments U₀ (π'.comp (a.coverBase i)))
local notation "visit₁" sh' => a.sampledRoute F levels e₀ he₀ v i h₀ hi pr g sh'

variable (page₀ : ℕ → ℕ) (r tone₀ : ℕ)
  (v₀ : (a.line i).M.D.R →+* qbar) (q₀ : ((a.line i).seedLevel (F i) (levels i)).A →+* ℂ)
  [Algebra.Etale (MvPolynomial X₁ k₁) A₁]

include hv hπ in
set_option maxHeartbeats 400000 in
/-- The premise of `Moving.chartTags_ray` at one shot of the issued family.
The belt uses the chosen degree on the actual page and one branch.
The cusp root order is shared with every other shot. -/
theorem sampledWire_ray [DecidableEq Λ] {N₀ : ℕ} (τ : qbar →+* ℂ)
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
    (hσ : e iσ = 1) (hκ : (e iκ).val = e₀.val)
    (ψ : J₁ ↪ Λ)
    (hψ : ψ d₁.sigma = iσ) (hψ' : ψ d₁.cusp = iκ)
    (θ : Λ → Circle) (x : J₁ → ℂ) (hx : ∀ j ∈ d₁.free, x j = tint e W θ (ψ j)) :
    let g₀ : Air J₁ qbar (band.box page₀ r tone₀) := (shot₀).full page₀ r tone₀
    ∀ᶠ t : ℂ in 𝓝 0, ∀ a₀ : Fin N₀, ∀ k₀ : Fin 1,
      let y := ordinaryRay d₁ (FourierPump.read iσ iκ 1 (tint e W θ) a₀ k₀ ∘ ψ) t
      ∃ h : AbsoluteGate τ y g₀,
        a.movingSample F levels e₀ he₀ b i h₀ hi v₀ pr g q₀ τ (act page₀ r)
          tone₀ (jets * tone₀) (sh page₀ r) 1 e W iσ iκ ρ θ (graph (t • x)) a₀ k₀ =
          evalUnit τ y g₀ h := by
  have hlit' : ∀ {l : ℕ} {Z : Type} (j : Fin (l + 1) → J i) (shear : Fin (l + 1) → Equiv.Perm Z)
      (γ : ((X₀).route j shear).Markings M₁ U₀), Lit ink ((X₀).route j shear) γ := by
    rw [← hv.1 i]
    exact hlit
  have read := a.beltAtom_ray (N₀ := N₀) F levels e₀ he₀ i h₀ hi pr g L₁ u₁ ink
    v π' v₀ q₀ τ graph hstart hD hgraph hp hh b hb hρ hr hs hk
    hs' hk' hf ψ hψ hψ' hσ hκ hlit' (act page₀ r) tone₀ (jets * tone₀)
    (sh page₀ r)
  have eq := a.sampledWire_full F levels e₀ he₀ u i h₀ hi pr g L₁ π u₁
    ink hlit e₁ C₁ B₁ n₁ T₁ hsub σ₁ hd depth hs₁ hc₁ phase jets act sh v hv π' hπ
    page₀ r tone₀
  refine read ((shot₀).full page₀ r tone₀) (fun γ h => eq γ ?_) θ x hx
  intro j f
  -- Align the decidable equality of the issued wire with the graph's classical one.
  refine (h j f).trans ?_
  exact congrArg (fun d => @Subst.run _ J₁ qbar _ (new₁) _ _ d _
    (((visit₁ (sh page₀ r)) j).1 f)) (Subsingleton.elim _ dec)

end SeedLines
end SectionConjecture.LogBound.TraceCharts
