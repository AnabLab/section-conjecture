import SectionConjecture.LogBound.TraceCharts.ShotRay

/-!
# The series of an issued wire on the lifted ray

Trmark 190–218 and trmean 217–250. Compare the prescribed wire
with the moving sample at another point with the same readings.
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

variable (u : (⨂[C.P.Cover B.ring] t : Λ₀ × J,
    R.sheet (frames t.1) (levels t.1) t.2) →+* qbar)
  (i : Λ₀) (h₀ : 1 ≤ b₀) (hi : b₀ ≤ levels i)
  (pr : Fin (l + 1) → J) (g : J → GL (Ix × Ix) (ZMod (2 ^ levels i)))

local notation "U₀" => R.M.D.coords R.M.line R.M.cusp (BlockFrames.level (frames i) b₀)
local notation "X₀" => R.spread (BlockFrames.level (frames i) b₀)

open Receiver
open SeedEstimates.ArchSlice (Wire issuedWire roomOrder issuedLaws)
open HodgeBounds.FourierGates (PrescribedBranch)
open HodgeBounds.CompositeHeights (Airy)

variable {k₁ A₁ X₁ I₁ : Type} [CommRing k₁] [CommRing A₁] [Algebra (MvPolynomial X₁ k₁) A₁]
  [Fintype I₁] {p₁ : A₁ →+* qbar}
  {η : X₁ → Option I₁} (L₁ : Receiver.Lift k₁ p₁ η) (π : C.P.Cover B.ring →+* A₁)
  {J₁ : Type} [Fintype J₁] {E₁ : IntermediateField ℚ qbar} {d₁ : Axes J₁}
  (u₁ : Axes.Inputs d₁ E₁ I₁)

variable (ink : Ink (R.M.D.coords R.M.line R.M.cusp (BlockFrames.level (frames i) b₀)).Var)
    (hlit :
      let X' := R.spread (BlockFrames.level (frames i) b₀)
      let M' := R.sampledWireChart paths frames levels u i h₀ hi
      let U' := R.M.D.coords R.M.line R.M.cusp (BlockFrames.level (frames i) b₀)
      ∀ {l : ℕ} {Z : Type} (j : Fin (l + 1) → J) (shear : Fin (l + 1) → Equiv.Perm Z)
        (γ : (X'.route j shear).Markings M' U'), Lit ink (X'.route j shear) γ)
    (e₁ : J₁ → ℕ+) (C₁ B₁ : Airy qbar) (n₁ : ℕ) (T₁ : Option Nat.Primes → Finset J₁)
    (hsub :
      let M' := R.sampledWireChart paths frames levels u i h₀ hi
      let U' := R.M.D.coords R.M.line R.M.cusp (BlockFrames.level (frames i) b₀)
      let s' := u₁.plug (L₁.increments U' (π.comp R.coverBase))
      s'.Fits (rootOrders M' U') e₁ none ink (s'.after I₁ ink C₁ B₁ n₁ T₁))
    {ℓ : PrescribedBranch ℂ} (σ₁ : qbar →+* ℂ)
    (hd : (R.sampledWireChart paths frames levels u i h₀ hi).e = ℓ.d)
    (depth : J₁ → ℝ) (hs₁ : depth d₁.sigma = ℓ.S true) (hc₁ : depth d₁.cusp = ℓ.S false)
    (phase : J₁ → Circle) (jets : ℕ) {band : TensorBand}
    (act : ∀ a j, GL (Ix × Ix) (ZMod (2 ^ levels i)) →* Equiv.Perm (band.area a j))
    (sh : ∀ a j, Fin (l + 1) → Equiv.Perm (band.area a j))

local notation "shot₀" => R.sampledWire paths frames levels u i h₀ hi pr g L₁ π u₁
  ink hlit e₁ C₁ B₁ n₁ T₁ hsub σ₁ hd depth hs₁ hc₁ phase jets act sh

variable (v : (⨂[C.P.Cover B.ring] t : Λ₀ × J,
    R.sheet (frames t.1) (levels t.1) t.2) →+* qbar)
    (hv : R.SameReadings paths frames levels u v)
    (π' : C.P.Cover B.ring →+* A₁) (hπ : π.comp R.coverBase = π'.comp R.coverBase)

local notation "M₁" => R.marked (frames i) h₀ hi (RingHom.comp (xb v) R.coverBase)
local notation "new₁" => u₁.plug (L₁.increments U₀ (π'.comp R.coverBase))
local notation "visit₁" sh' => R.sampledRoute paths frames levels v i h₀ hi pr g sh'

variable (page₀ : ℕ → ℕ) (r tone₀ : ℕ)
    (v₀ : R.M.D.R →+* qbar) (q₀ : (R.lineLevel (frames i) (levels i)).A →+* ℂ)

variable [Algebra.Etale (MvPolynomial X₁ k₁) A₁]

-- The analytic graph uses classical decidable equality. The issued
-- wire carries its own instance for its variables.
private theorem run_eq_of_decidable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    (d : DecidableEq J) (s : Subst I J qbar) (f : Puiseux I qbar) :
    @Subst.run I J qbar _ s _ _ (fun a b => Classical.propDecidable (a = b)) _ f =
      @Subst.run I J qbar _ s _ _ d _ f :=
  congrArg (fun h => @Subst.run I J qbar _ s _ _ h _ f) (Subsingleton.elim _ _)

variable [dec : DecidableEq J₁]

include hv hπ in
set_option maxHeartbeats 400000 in
/-- The premise of `Moving.chartTags_ray` at one shot of the issued family.
The belt uses the chosen degree on the actual page and one branch.
The cusp root order is still the order of the level torsor. -/
theorem sampledWire_ray [DecidableEq Λ] {N₀ : ℕ} (τ : qbar →+* ℂ)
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
    (hσ : e iσ = 1) (hκ : (e iκ).val = Nat.card (Γ (levels i)))
    (ψ : J₁ ↪ Λ)
    (hψ : ψ d₁.sigma = iσ) (hψ' : ψ d₁.cusp = iκ)
    (θ : Λ → Circle) (x : J₁ → ℂ) (hx : ∀ j ∈ d₁.free, x j = tint e W θ (ψ j)) :
    let g₀ : Air J₁ qbar (band.box page₀ r tone₀) := (shot₀).full page₀ r tone₀
    ∀ᶠ t : ℂ in 𝓝 0, ∀ a₀ : Fin N₀, ∀ k₀ : Fin 1,
      let y := ordinaryRay d₁ (FourierPump.read iσ iκ 1 (tint e W θ) a₀ k₀ ∘ ψ) t
      ∃ h : AbsoluteGate τ y g₀,
        R.movingSample paths frames levels b i h₀ hi v₀ pr g q₀ τ (act page₀ r)
          tone₀ (jets * tone₀) (sh page₀ r) 1 e W iσ iκ ρ θ (graph (t • x)) a₀ k₀ =
          evalUnit τ y g₀ h := by
  have hlit' : ∀ {l : ℕ} {Z : Type} (j : Fin (l + 1) → J) (shear : Fin (l + 1) → Equiv.Perm Z)
      (γ : ((X₀).route j shear).Markings M₁ U₀), Lit ink ((X₀).route j shear) γ := by
    rw [← hv.1]
    exact hlit
  have read := R.beltAtom_ray (N₀ := N₀) paths frames levels i h₀ hi pr g L₁ u₁ ink
    v π' v₀ q₀ τ graph hstart hD hgraph hp hh b hb hρ hr hs hk
    hs' hk' hf ψ hψ hψ' hσ hκ hlit' (act page₀ r) tone₀ (jets * tone₀)
    (sh page₀ r)
  have eq := R.sampledWire_full paths frames levels u i h₀ hi pr g L₁ π u₁
    ink hlit e₁ C₁ B₁ n₁ T₁ hsub σ₁ hd depth hs₁ hc₁ phase jets act sh v hv π' hπ
    page₀ r tone₀
  refine read ((shot₀).full page₀ r tone₀) (fun γ h => eq γ ?_) θ x hx
  intro j f
  exact (h j f).trans (run_eq_of_decidable dec new₁ (((visit₁ (sh page₀ r)) j).1 f))

end BlockModel
end SectionConjecture.LogBound.TraceCharts
