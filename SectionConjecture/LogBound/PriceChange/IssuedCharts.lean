import SectionConjecture.LogBound.PriceChange.IssuedRoles

/-!
# Paired certificates for the two issued substitutions

Trchoice 6–10 and trmark 119–141. At the orders from the fit of each
substitution, the very same wire satisfies both the numerical tests
for its price and the coordinate identities for its physical chart.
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
  {Δ I : Type} [Fintype Δ] [DecidableEq Δ] [Fintype I] {E : IntermediateField ℚ qbar}
  (q : Orders) (D : Depths) (θ : Arc Δ → Circle)
  (f : Axes.Increments W I) (C B : Airy qbar) (n : ℕ)
  {ℓ : PrescribedBranch ℂ} (σ : qbar →+* ℂ) (hd : M.e = ℓ.d)
  (jets : ℕ) {L : TensorBand}
  (ρ : ∀ a i, M.G →* Equiv.Perm (L.area a i))
  (shear : ∀ a i, Fin (l + 1) → Equiv.Perm (L.area a i))
  {k D₀ H c t M₀ s : ℝ} {m n₀ C₀ : ℕ}
  (degree : (n : ℝ) ≤ k ^ 2)
  (route : w.s (Transport.Port.arch σ) ≤ D₀)
  (cost : B (Transport.Port.arch σ) + C (Transport.Port.arch σ) +
    geo (fun _ : I => 1) (fun _ => 1) ≤ H * (1 + Real.log k) ^ m)
  (steps : l ≤ n₀) (size : jets ≤ C₀) (sampling : t ≤ s) (htime : t ≤ D.a)
  (sample : ℓ.S true = k ^ s) (hc : ℓ.S false = D.Sm.val)
  (cusp : ∃ b ∈ Set.Icc c M₀, D.Sm.val = b * k)
  (hδ : c ≤ D.delta.val)

/-- Use the orders of `Axes.common_fits` directly. The first output
supplies `Wire.uniform_issued` and the second supplies `Moving.commonChart`. -/
def issuedCommonRoles
    (u : Axes.Inputs (wireAxes (Δ := Δ)) E I)
    (T : Option Nat.Primes → Finset (Bool ⊕ Δ))
    (hf : (u.plug f).Fits (rootOrders M W) (q.common ∘ wire) none w
      ((u.plug f).after I w C B n T)) :
    let p := issuedWire X pr hr g laws w lit u f (q.common ∘ wire) C B n T hf σ hd
      (D.common k s ∘ wire) sample.symm hc.symm (θ ∘ shared ∘ wire) jets ρ shear
    p.Issued k D₀ H c t M₀ m n₀ C₀ ×
      p.OnAxes wireAxes (q.common ∘ wire) (D.common k s ∘ wire) (θ ∘ shared ∘ wire) := by
  intro p
  refine ⟨issuedWire_issued X pr hr g laws w lit u f (q.common ∘ wire) C B n T hf σ hd
    (D.common k s ∘ wire) sample.symm hc.symm (θ ∘ shared ∘ wire) jets ρ shear degree
    route cost steps size sampling htime sample (hc.symm ▸ cusp) (D.common_passive k s hδ T), ?_⟩
  exact issuedWire_onAxes X pr hr g laws w lit u f (q.common ∘ wire) C B n T hf σ hd
    (D.common k s ∘ wire) sample.symm hc.symm (θ ∘ shared ∘ wire) jets ρ shear

/-- The corrected fit writes its orders as a sum. Transport only the
claimed indexing identity, retaining the actual substitution and its fit. -/
def issuedArcRoles
    (he : c ≤ D.error.val) (ht : c ≤ D.time.val)
    (u : Axes.Inputs ((wireAxes (Δ := Δ)).right (Option Δ)) E I)
    (T : Option Nat.Primes → Finset (Option Δ ⊕ Bool ⊕ Δ))
    (hf : (u.plug f).Fits (rootOrders M W) (Sum.elim q.extra (q.common ∘ wire)) none w
      ((u.plug f).after I w C B n T)) :
    let p := issuedWire X pr hr g laws w lit u f (Sum.elim q.extra (q.common ∘ wire))
      C B n T hf σ hd (D.arc k s ∘ arcWire) sample.symm hc.symm (θ ∘ arcWire) jets ρ shear
    p.Issued k D₀ H c t M₀ m n₀ C₀ ×
      p.OnAxes (wireAxes.right (Option Δ)) (q.arc ∘ arcWire) (D.arc k s ∘ arcWire)
        (θ ∘ arcWire) := by
  intro p
  refine ⟨issuedWire_issued X pr hr g laws w lit u f (Sum.elim q.extra (q.common ∘ wire))
    C B n T hf σ hd (D.arc k s ∘ arcWire) sample.symm hc.symm (θ ∘ arcWire) jets ρ shear
    degree route cost steps size sampling htime sample (hc.symm ▸ cusp)
    (D.arc_passive k s hδ he ht T), ?_⟩
  let a := issuedWire_onAxes X pr hr g laws w lit u f (Sum.elim q.extra (q.common ∘ wire))
    C B n T hf σ hd (D.arc k s ∘ arcWire) sample.symm hc.symm (θ ∘ arcWire) jets ρ shear
  exact { a with orders := q.wire_orders }

end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice
