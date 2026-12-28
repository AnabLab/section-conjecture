import SectionConjecture.LogBound.TraceCharts.SeedWire
import SectionConjecture.LogBound.TateSeeds.Rename

/-!
# An evaluated tag before matching the lists

Trmark 397–425. Record the renamed gate together with convergence on the
unsubstituted vertex maps. This permits a different source of the convergence
bound on each of the two lists.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open VolumeComparison Puiseux Arith LocalSplitting MarkedCharts MovingGates FullRows Specialize

section

variable {S : Bottom} (M : MarkedChart S)
  {A X Y Λ : Type} [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X]
  [Fintype Y] [DecidableEq Y] {l : ℕ}
  (ρ : M.G → Equiv.Perm Y) (D m : ℕ) (sh : Fin (l + 1) → Equiv.Perm Y)
  (ψ : X ↪ Λ) {W : Type} [NormedField W] (ω : qbar →+* W) (z : Λ → W)
  (s : Subst A X qbar) (γ : Fin (l + 1) → M.F.A →+* Puiseux A qbar)
  (T : Air Λ qbar (Y × Bool × Fin D))

/-- Data at one position. The same variable inclusion is used in the
renamed gate and in the convergence estimate. -/
def GateAt : Prop :=
  ∃ hr : ∀ j f, γ j f ∈ s.Rooted,
    T = renameGate ψ (gate (M := M) HahnSeries.C ρ D m sh
      (fun j => substMarking s (γ j) (hr j))) ∧
    ∀ j f, RunConv s ω (z ∘ ψ) (γ j f)

variable {M ρ D m sh ψ ω z s γ T}

/-- Change only the presentation of a gate, with the same formal values at every visit. -/
theorem GateAt.reindex (h : GateAt M ρ D m sh ψ ω z s γ T)
    {s' : Subst A X qbar} {δ : Fin (l + 1) → M.F.A →+* Puiseux A qbar}
    (hs : s' = s) (hw : ∀ j, γ j = δ j) :
    GateAt M ρ D m sh ψ ω z s' δ T := by
  subst s'
  have he := funext hw
  subst δ
  exact h

/-- Read both conclusions on the actual walk with its given rootedness. -/
theorem GateAt.walk (h : GateAt M ρ D m sh ψ ω z s γ T)
    {s' : Subst A X qbar} {δ : Fin (l + 1) → M.F.A →+* Puiseux A qbar}
    (hs : s' = s) (hw : ∀ j, γ j = δ j) (root : ∀ j f, δ j f ∈ s'.Rooted) :
    T = renameGate ψ (gate (M := M) HahnSeries.C ρ D m sh
      (fun j => substMarking s' (δ j) (root j))) ∧
    ∀ j f, RunConv s' ω (z ∘ ψ) (δ j f) := by
  subst s'
  have hδ := funext hw
  subst δ
  exact h.choose_spec

end

open Filter Topology Metric Polynomial InternalSheets MovingGates
open Real (exp)

open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors LegendreBlock
open VolumeComparison Puiseux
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

local notation "levelAt" i => SeedLine.seedLevel (a.line i) (F i) (levels i)

variable {l b₀ : ℕ} (u : AtOrder.joint a F levels e₀ he₀ →+* qbar)
    (i : S) (h₀ : 1 ≤ b₀) (hi : b₀ ≤ levels i)
    (pr : Fin (l + 1) → J i) (g : J i → GL (F i).I (ZMod (2 ^ levels i)))

local notation "U₀" => SeedLine.seedCoords (a.line i) (F i) b₀

open Receiver
open SeedEstimates.ArchSlice (Wire issuedWire roomOrder issuedLaws)
open HodgeBounds.FourierGates (PrescribedBranch)
open HodgeBounds.CompositeHeights (Airy)

variable {k₁ A₁ X₁ I₁ : Type} [CommRing k₁] [CommRing A₁] [Algebra (MvPolynomial X₁ k₁) A₁]
  [Fintype I₁] {p₁ : A₁ →+* qbar}
  {η : X₁ → Option I₁} (L₁ : Receiver.Lift k₁ p₁ η) (π : C.P.Cover B.ring →+* A₁)
  {J₁ : Type} [Fintype J₁] [DecidableEq J₁] {E₁ : IntermediateField ℚ qbar} {d₁ : Axes J₁}
  (u₁ : Axes.Inputs d₁ E₁ I₁)

variable (ink : Ink ((a.line i).M.D.coords (a.line i).M.line (a.line i).M.cusp ((F i).level b₀)).Var)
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

local notation "new₁" => u₁.plug (L₁.increments U₀ (π'.comp (a.coverBase i)))
local notation "visit₁" sh' => a.sampledRoute F levels e₀ he₀ v i h₀ hi pr g sh'

include hv hπ in
set_option maxHeartbeats 400000 in
/-- Apply the test on either the original wire or the ordered ticket.
The chart used for the receiver carries the same level frame. -/
theorem sampledWire_gateAt (page : ℕ → ℕ) (r D : ℕ)
    (q₀ : (a.line i).M.D.R →+* qbar) {Λ W : Type} [NormedField W]
    (ψ : J₁ ↪ Λ) (ω : qbar →+* W) (z₁ : Λ → W)
    (conv :
      (∀ j f, RunConv (shot₀).s ω (z₁ ∘ ψ) (((shot₀).γ j).1 f)) ∨
      (∀ j f, RunConv (new₁) ω (z₁ ∘ ψ) (((visit₁ (sh page r)) j).1 f))) :
    GateAt ((a.line i).seedMarked (he₀ i) h₀ hi q₀) (act page r) D (jets * D)
      (sh page r) ψ ω z₁ (new₁) (fun j => ((visit₁ (sh page r)) j).1)
      (renameGate ψ ((shot₀).full page r D)) := by
  have vals := a.sampledWire_values F levels e₀ he₀ u i h₀ hi pr g L₁ π u₁
    ink hlit e₁ C₁ B₁ n₁ T₁ hsub σ₁ hd depth hs₁ hc₁ phase jets act sh v hv π' hπ page r
  have root (j : Fin (l + 1)) (f : (levelAt i).A) :
      ((visit₁ (sh page r)) j).1 f ∈ (new₁).Rooted := by
    let test := fun (s : Subst (U₀).Var J₁ qbar) (χ : (levelAt i).A →+* Puiseux (U₀).Var qbar) =>
      χ f ∈ s.Rooted
    exact (congrArg₂ test vals.1 (vals.2 j)).mp ((shot₀).rooted j f)
  have h := a.sampledWire_walk F levels e₀ he₀ u i h₀ hi pr g L₁ π u₁
    ink hlit e₁ C₁ B₁ n₁ T₁ hsub σ₁ hd depth hs₁ hc₁ phase jets act sh v hv π' hπ
    page r D q₀ (new₁) rfl (fun j => ((visit₁ (sh page r)) j).1) root (fun _ => rfl)
    ω (z₁ ∘ ψ)
  refine ⟨root, congrArg (renameGate ψ) h.1, ?_⟩
  exact conv.elim (fun hc j f => (h.2 j f).1.mpr (hc j f)) id

end SeedLines

end SectionConjecture.LogBound.TraceCharts
