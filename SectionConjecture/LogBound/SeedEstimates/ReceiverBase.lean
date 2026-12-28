import SectionConjecture.LogBound.MarkedCharts.Repoint
import SectionConjecture.LogBound.SeedEstimates.ReceiverInputs

/-!
# The final base point of the issued receiver

Use the last comparison in `compare_divisions_at` before restricting to
the list of Kummer units. The two placements can have different initial
lifts. Their final points agree on every function of the shared base.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open HodgeBounds.FourierGates
open HodgeBounds.CompositeHeights (Airy)
open Transport VolumeComparison Puiseux MarkedCharts MovingGates
open TorusCharts TraceCharts SAV AV Vertical

section Issued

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
  {A I : Type} [Fintype A] [DecidableEq A] [Fintype I] {d : Axes A}
  {E : IntermediateField ℚ qbar} (u : Axes.Inputs d E I) (f : Axes.Increments W I)
  (e : A → ℕ+) (C B : Airy qbar) (n : ℕ) (T : Option Nat.Primes → Finset A)
  (hf : (u.plug f).Fits (rootOrders M W) e none w ((u.plug f).after I w C B n T))
  {ℓ : PrescribedBranch ℂ} (σ : qbar →+* ℂ) (hd : M.e = ℓ.d)
  (depth : A → ℝ) (hs : depth d.sigma = ℓ.S true) (hc : depth d.cusp = ℓ.S false)
  (phase : A → Circle) (jets : ℕ) {L : TensorBand}
  (ρ : ∀ a i, M.G →* Equiv.Perm (L.area a i))
  (shear : ∀ a i, Fin (l + 1) → Equiv.Perm (L.area a i))

/-- Read the same Taylor series used for the division comparison. Use
`f = l.increments W π` on each side, with that lift's own centre. -/
theorem issuedWire_base {R : Type} [CommRing R] (φ : R →+* S.A)
    {c : S.A →+* qbar} (hc₀ : M.q = c) (x : R) :
    let p := issuedWire X pr hr g laws w lit u f e C B n T hf σ hd depth hs hc phase jets ρ shear
    let a := issuedWire_onAxes X pr hr g laws w lit u f e C B n T hf σ hd depth hs hc
      phase jets ρ shear
    rename a.index.toEmbedding (p.s.run (p.U.baseSeries p.M.q (φ x))) =
      (u.plug f).run (W.baseSeries c (φ x)) := by
  subst c
  exact rename_refl _

end Issued

namespace Wire.Placed

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems HodgeBounds Transport PeriodCalibration
open DiagramBounds FourierGates VolumeComparison Puiseux Arith MovingGates
open MarkedCharts.LevelFactors PointEndpoint PriceChange.RoleSlots Specialize
open scoped Grid Alphabet Classical

variable {b b' : TensorBand} {ℓ ℓ' : PrescribedBranch ℂ} {σ σ' : qbar →+* ℂ}
    {p : Wire b ℓ σ} {p' : Wire b' ℓ' σ'}
    {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K']
    {ψ : K →+* qbar} {ψ' : K' →+* qbar}
    {D D' : ℕ} {v : Emb qbar} {Δ : Type} [Fintype Δ]
    {j : p.A ↪ (Bool ⊕ Δ)} {j' : p'.A ↪ (Option Δ ⊕ Bool ⊕ Δ)}
    {o : Orders} {g : Common Δ → ℝ} {g' : Arc Δ → ℝ}
    {z : Arc Δ → completedAt v.base}
    {z₀ : (Bool ⊕ Δ) → completedAt v.base} {z₁ : (Option Δ ⊕ Bool ⊕ Δ) → completedAt v.base}
    (a : p.Placed ψ D v j (o.common ∘ wire) (g ∘ wire) z₀ (z ∘ shared ∘ wire))
    (a' : p'.Placed ψ' D' v j' (o.arc ∘ arcWire) (g' ∘ arcWire) z₁ (z ∘ arcWire))
    {R I : Type} [CommRing R] (φ : R →+* p.S.A) (φ' : R →+* p'.S.A) (u : I → Rˣ)
    {N N' : ℕ} (paid : PaidUnits p.U p.M N (fun l => Units.map φ.toMonoidHom (u l)) p.w)
    (paid' : PaidUnits p'.U p'.M N' (fun l => Units.map φ'.toMonoidHom (u l)) p'.w)

local notation "C₀" => a.chart φ u paid
local notation "C₁" => a'.chart φ' u paid'

/-- Pull the full division comparison back to the common diagram before
evaluating the units. The two conclusions are the first two arguments of
`receiver_placed_pair`, with the original chosen lifts. -/
theorem receiver_base {B : Type} [CommRing B] (baseMap : R →+* B)
    {f₀ : B → Puiseux (Bool ⊕ Δ) qbar}
    {f₁ : B → Puiseux (Option Δ ⊕ Bool ⊕ Δ) qbar}
    (read₀ : ∀ x, rename j (p.s.run (p.U.baseSeries p.M.q (φ x))) = f₀ (baseMap x))
    (read₁ : ∀ x, rename j' (p'.s.run (p'.U.baseSeries p'.M.q (φ' x))) = f₁ (baseMap x))
    (compare : ∀ x, spec v.cHom (z ∘ Sum.inl) (f₁ x) = up v.cHom (f₀ x))
    {c₀ c₁ : R →+* qbar} (e₀ : p.M.q.comp φ = c₀) (e₁ : p'.M.q.comp φ' = c₁)
    (τ : completedAt v.base →+* ℂ) :
    ((C₀).atLift e₀).point τ = ((C₁).atLift e₁).point τ ∧
    ∀ l, spec v.cHom (z ∘ Sum.inl)
      (rename j' (p'.s.run (p'.U.baseSeries p'.M.q (φ' (u l))))) =
        up v.cHom (rename j (p.s.run (p.U.baseSeries p.M.q (φ (u l))))) := by
  have h (x : R) : spec v.cHom (z ∘ Sum.inl)
      (rename j' (p'.s.run (p'.U.baseSeries p'.M.q (φ' x)))) =
        up v.cHom (rename j (p.s.run (p.U.baseSeries p.M.q (φ x)))) := by
    rw [read₁ x, read₀ x]
    exact compare _
  refine ⟨?_, fun l => h (u l)⟩
  apply (C₀).same_point (C₁) τ (z ∘ Sum.inl)
  · funext i
    cases i <;> rfl
  intro x
  rw [(a'.chart_read φ' u paid' x 0).1, (a.chart_read φ u paid x 0).1]
  exact h x

end Wire.Placed
end SectionConjecture.LogBound.SeedEstimates.ArchSlice
