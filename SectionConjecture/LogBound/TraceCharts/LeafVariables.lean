import SectionConjecture.LogBound.TraceCharts.LeafCover

/-!
# The same complex cover in different row variables

Trperiod 981–1013 and trmean 316–323. Arc and common gates use
different variable sets and substitutions. The graph and its windows
use the same complex matrices once the samples agree.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound

open OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds Puiseux
open FullRows

namespace FullRows.PointLeaf

variable {N d : ℕ} {P L L' : Type} (x : PointLeaf N d L P)

/-- Record the two formal gates and their renamings for a different
alphabet, retaining the same registers and the same port bijection. -/
def inVariables {I I' : Type} [Fintype I] [Fintype I']
    (ψ : I ↪ L') (ψ' : I' ↪ L') (M : Air I qbar x.XM) (S : Air I' qbar x.XS) :
    PointLeaf N d L' P where
  I := I
  I' := I'
  XM := x.XM
  XS := x.XS
  A := x.A
  ψM := ψ
  ψS := ψ'
  gM := M
  gS := S
  eM := x.eM
  τ := x.τ

end FullRows.PointLeaf

namespace TraceCharts.GraphData

open Filter Topology Trace TraceRows InternalSheets
open Tensor Schanuel Schanuel.Presentation Schanuel.ThermalPrice Schanuel.Window Schanuel.Pairing
open Schanuel.Circuit Pivot FullRows PriceRows SignedSamples RowLaws
open scoped Classical

variable {g n : ℕ} {Λ : Trace.Basis g} {S : Set (Space g)} (G : GraphData g Λ S n)
  {X : Type} [Fintype X] [DecidableEq X] {B : Scored.Bank X}
  {I J L : Type} {A D : Branch (Atom I J)} {θ : ℝ} {N d : ℕ}
  (leaf : Fin G.w → I → PointLeaf N d L B.Leg)
  (GM : (G.D →+* ℂ) → ∀ i c, Fin N → Fin d →
    (Matrix (leaf i c).XM (leaf i c).XM ℂ)ˣ)
  (GS : ∀ i c, Fin N → Fin d → (Matrix (leaf i c).XS (leaf i c).XS ℂ)ˣ)
  (perm : Fin G.w → J → Equiv.Perm B.Leg) (r : X ≃ B.Leg)
  (present future : Fin G.w → Set B.Leg) (C₁ C₂ : Fin G.w → ℝ) (q : ℝ)

variable (fallback : Fin G.w → Stack.Window B θ A D) (hS : IsOpen S)
  (hgen : Algebra.adjoin G.R (Set.range G.coord) = ⊤)
  (hρ : ∀ f, ∀ z ∈ S, AnalyticAt ℂ (fun z => G.ρ z f) z)
  (hm : ∀ (U : Set (Space g)), IsOpen U → U ⊆ S → ∀ Q : Space g → G.D →+* ℂ,
    (∀ z ∈ U, (∀ f, Q z (algebraMap G.R G.D f) = G.ρ z f) ∧
      ∀ f, AnalyticAt ℂ (fun w => Q w f) z) →
    ∀ i c l b, Holo U fun z => (GM (Q z) i c l b).val)

/-- Swapping in the two formal gates in their own variables leaves the
complex cover unchanged. This applies before selecting endpoints. -/
theorem leafCover_inVariables [NeZero n] {L' : Type}
    {I₁ I₂ : Fin G.w → I → Type} [∀ i c, Fintype (I₁ i c)] [∀ i c, Fintype (I₂ i c)]
    (ψ : ∀ i c, I₁ i c ↪ L') (ψ' : ∀ i c, I₂ i c ↪ L')
    (M : ∀ i c, Air (I₁ i c) qbar (leaf i c).XM)
    (Y : ∀ i c, Air (I₂ i c) qbar (leaf i c).XS) :
    G.leafCover (fun i c => (leaf i c).inVariables (ψ i c) (ψ' i c) (M i c) (Y i c))
      GM GS perm r present future C₁ C₂ q fallback hS hgen hρ hm =
    G.leafCover leaf GM GS perm r present future C₁ C₂ q fallback hS hgen hρ hm := rfl

end TraceCharts.GraphData
end SectionConjecture.LogBound
