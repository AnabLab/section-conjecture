import SectionConjecture.LogBound.PriceChange.IssuedCharts
import SectionConjecture.LogBound.PriceChange.ScheduledBranch
import SectionConjecture.LogBound.TraceCharts.ArcTransport
import SectionConjecture.LogBound.MovingGates.LeastSlope
import SectionConjecture.LogBound.SeedEstimates.ChartLimits

/-!
# Issued wires at the two measured lifts

Trchoice 6–28 and trmark 119–141. Fix the chart bounds and the
depth floors before the packet. At a measured lift apply them to
the actual inverse, marking and route. The order of the branch
is the prescribed moving order on both substitutions.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice

noncomputable section

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open HodgeBounds.FourierGates
open HodgeBounds.CompositeHeights (Airy)
open Transport VolumeComparison Puiseux MarkedCharts MovingGates
open TorusCharts TraceCharts SAV AV Vertical
open PriceChange.RoleSlots
open scoped Classical

variable {k₀ : Type} [Field k₀] {G : AbVar k₀} {d₀ N : ℕ} {V : Universal G d₀}
  {U : ScalarOpen V.family} {K K' : Type} [Field K] [Field K']
  [Algebra (MvPolynomial (Fin d₀) U.C.R) K] [Algebra K K']
  {F : Centre U N K K'} {J Y Z : Type} {P : F.Paths J Y Z}
  {σ₀ : k₀ →+* ℂ} {O : OriginChart G} {r : V.family.Normalized O}
  {ι : Type} {z : ι → O.R} {S : Bottom} {W : Coords S} {Q : P.OnCover r z σ₀}
  (X : OverSpread S W Q) {M : MarkedChart S} {l : ℕ}
  (pr : Fin (l + 1) → J) (hr : (X.route pr (fun _ => Equiv.refl Unit)).Fit M)
  (g : J → M.G) (laws : M.frame.Laws) (w : MovingGates.Ink W.Var)
  (lit : ∀ γ : (X.route pr (fun _ => Equiv.refl Unit)).Markings M W,
    Lit w (X.route pr (fun _ => Equiv.refl Unit)) γ)
  {Δ : Type} [Fintype Δ] [DecidableEq Δ] (E : IntermediateField ℚ qbar)
  (q : Orders) (D : Depths) (θ : Arc Δ → Circle)
  (σ : qbar →+* ℂ) (hd : M.e = q.em) (jets : ℕ) {L : TensorBand}
  (ρ : ∀ a i, M.G →* Equiv.Perm (L.area a i))
  (shear : ∀ a i, Fin (l + 1) → Equiv.Perm (L.area a i))

open Arith Radial Ground LocalPrice

variable {p : Nat.Primes} {F₀ : Type} [Field F₀] {φ : F₀ →+* qbar}
    {v : Emb qbar} {b : ℕ} (U₀ : Rule φ v p b)
    (B : Scales.Band) (c N₀ n₀ C₀ : ℕ)
    {L₀ K₀ D₀ M₀ time₀ delta₀ err₀ : ℝ}
    (hL : 0 ≤ L₀) (hK : 0 ≤ K₀) (hD : 0 ≤ D₀) (hM : 0 ≤ M₀)
    (ht : 0 < time₀) (hδ : 0 < delta₀) (he : 0 < err₀)
    {depth j : ℕ} (x : B.ProgramMode depth)
    (ha : D.a = (x.val.val.1 : ℝ)) (htime : D.time.val = time₀)
    (hdelta : delta₀ ≤ D.delta.val) (herr : err₀ ≤ D.error.val)
    {k : ℝ} (hk : 1 ≤ k)
    (cusp : ∃ z ∈ Set.Icc (2 * ((j + 3 : ℕ) : ℝ)) M₀, D.Sm.val = z * k)
    {ζ : ℂ} (root : IsPrimitiveRoot ζ q.em)
    (route : w.s (Emb.ofCompleted none σ) ≤ D₀) (steps : l ≤ n₀) (size : jets ≤ C₀)

local notation "lim₀" => WireLimits.forCharts U₀ B c N₀ n₀ C₀ hL hK hD hM ht hδ he
local notation "dep₀" => WireLimits.both_depths U₀ B c N₀ n₀ C₀ hL hK hD hM ht hδ he
  x D ha htime hdelta herr (zero_lt_one.trans_le hk) cusp
local notation "br₀" => movingBranch q D k x.exponent root
local notation "e₀" => (q.common ∘ (wire (Δ := Δ)))

include ha htime hdelta herr cusp route steps size

/-- The common lift uses the independent powers on the original Δ slots. -/
def measuredCommon (f : Axes.Increments W Δ) (hf : f.Feasible)
    (T : Option Nat.Primes → Finset (Bool ⊕ Δ)) (hT : ∀ l i, Sum.inr i ∉ T l)
    (hN : Fintype.card Δ ≤ N₀) (inv : hf.lowest (Emb.ofCompleted none σ) ≤ K₀) :
    let u := Axes.common E e₀ Sum.inr wire_free
    let hfit := Axes.common_fits E e₀ Sum.inr wire_free f M w hd.symm rfl
      hf.lowest (Airy.arch 0 le_rfl) ⌊k ^ 2⌋₊ T hT hf.bound
    let p := issuedWire X pr hr g laws w lit u f e₀ hf.lowest (Airy.arch 0 le_rfl)
      ⌊k ^ 2⌋₊ T hfit σ (ℓ := br₀) hd (D.common k x.exponent ∘ wire)
      rfl rfl (θ ∘ shared ∘ wire) jets ρ shear
    p.Issued k (lim₀).D (lim₀).H (lim₀).u (lim₀).t (lim₀).C (lim₀).m (lim₀).n₀ (lim₀).C₀ ×
      p.OnAxes wireAxes e₀ (D.common k x.exponent ∘ wire) (θ ∘ shared ∘ wire) := by
  intro u hfit
  obtain ⟨hs, h₁, _, _, h₂, _, _, _, hz⟩ := dep₀
  exact issuedCommonRoles X pr hr g laws w lit q D θ f hf.lowest (Airy.arch 0 le_rfl)
    ⌊k ^ 2⌋₊ σ (ℓ := br₀) hd jets ρ shear (Nat.floor_le (sq_nonneg _)) route
    (common_cost (p := p) (c := c) (τ := σ) 1 hk hN inv (add_nonneg hL U₀.nonneg))
    steps size hs h₁ rfl rfl hz h₂ u T hfit

variable {V₀ Z₀ : Type} [Fintype Z₀] {a₀ : ℕ} {H₀ : ℝ}
    (weight : V₀ → ℕ) (chart : Chart φ V₀ Z₀ a₀ H₀ L₀) (y : Z₀ → Small φ v U₀.t b)
    (slot : Δ → V₀) (hE : ∀ x, φ x ∈ E) (χ : qbar →+* qbar)

local notation "rate₀" => slope p c (U₀.rate_nonneg Z₀ hL) ⌊k ^ 2⌋₊

/-- Use the transported polynomial jet at this same price. Its time
axis may be reserved only at the distinguished finite place. -/
def measuredArc (f : Axes.Increments W (Δ ⊕ Δ)) (hf : f.Feasible)
    (T : Option Nat.Primes → Finset (Option Δ ⊕ Bool ⊕ Δ))
    (hT : ∀ l i, Sum.inl (some i) ∉ T l)
    (ht₀ : ∀ l, Sum.inl none ∈ T l → l = some p) (hΔ : ∀ l i, Sum.inr (.inr i) ∉ T l)
    (small : ∀ o : Emb qbar, o.base = some p → hf.lowest o + w.s o ≤ c * Real.log p.val)
    (hN : Fintype.card (Δ ⊕ Δ) ≤ N₀) (hZ : Fintype.card Z₀ ≤ N₀)
    (inv : hf.lowest (Emb.ofCompleted none σ) ≤ K₀) :
    let u := (Axes.arc U₀ weight c chart y E q.extra e₀ none some ⌊k ^ 2⌋₊ slot
      Sum.inr hE wire_free).transport χ
    let hfit := Axes.transported_arc_fits U₀ weight c chart y E hE q.extra e₀ none some
      ⌊k ^ 2⌋₊ slot Sum.inr wire_free χ f M w hd.symm rfl hf.lowest T hT ht₀ hΔ hL small hf.bound
    let p := issuedWire X pr hr g laws w lit u f (Sum.elim q.extra e₀) hf.lowest rate₀
      ⌊k ^ 2⌋₊ T hfit σ (ℓ := br₀) hd (D.arc k x.exponent ∘ arcWire)
      rfl rfl (θ ∘ arcWire) jets ρ shear
    p.Issued k (lim₀).D (lim₀).H (lim₀).u (lim₀).t (lim₀).C (lim₀).m (lim₀).n₀ (lim₀).C₀ ×
      p.OnAxes (wireAxes.right (Option Δ)) (q.arc ∘ arcWire)
        (D.arc k x.exponent ∘ arcWire) (θ ∘ arcWire) := by
  intro u hfit
  obtain ⟨hs, h₁, _, _, h₂, h₃, h₄, _, hz⟩ := dep₀
  exact issuedArcRoles X pr hr g laws w lit q D θ f hf.lowest rate₀
    ⌊k ^ 2⌋₊ σ (ℓ := br₀) hd jets ρ shear (Nat.floor_le (sq_nonneg _)) route
    (arc_cost_fixed (τ := σ) U₀ c _ 1 hk hN hZ inv hL)
    steps size hs h₁ rfl rfl hz h₂ h₃ h₄ u T hfit

end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice
