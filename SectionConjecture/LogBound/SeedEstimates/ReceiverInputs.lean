import SectionConjecture.LogBound.SeedEstimates.PlacedWire
import SectionConjecture.LogBound.PriceChange.IssuedRoles

/-!
# The two horizontal charts at the issued arguments

Trmark 397–425. Specialize the original horizontal functions before
extracting roots. The common and arc families may have different
indexing, fields of definition and starting lifts. Both evaluate
at the same extension of the place on the algebraic closure.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire.Placed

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
local notation "f" => (fun l => rename j (p.motion φ u ψ l))

/-- The series inputs for the nominated receiver. The comparison on
the right of `compare_divisions_at` suffices, restricted to the named
units. For `issuedWire_onAxes` both renamings there are by the identity. -/
theorem receiver_inputs
    (hs : ∀ l, spec v.cHom (z ∘ Sum.inl)
      (rename j' (p'.s.run (p'.U.baseSeries p'.M.q (φ' (u l))))) =
        up v.cHom (rename j (p.s.run (p.U.baseSeries p.M.q (φ (u l)))))) :
    (∀ l, Based (f l)) ∧
    (∀ l, Bill (o.common ∘ wire) v.base (v.cHom.comp ψ) (g ∘ wire) 0
      (-10 * wild v.base N) (f l)) ∧
    (∀ l, (C₀).g l = up ψ (f l)) ∧
    (∀ l, spec v.cHom (z ∘ Sum.inl) ((C₁).ρ (u l)).val = up v.cHom ((C₀).ρ (u l)).val) ∧
    (∀ (τ : completedAt v.base →+* ℂ) l, (C₁).point τ (u l) = (C₀).point τ (u l)) := by
  have eq : ∀ l, spec v.cHom (z ∘ Sum.inl) ((C₁).ρ (u l)).val =
      up v.cHom ((C₀).ρ (u l)).val := by
    intro l
    rw [(a'.chart_read φ' u paid' (u l) 0).1, (a.chart_read φ u paid (u l) 0).1]
    exact hs l
  refine ⟨fun l => PointRoots.based_rename j
    (p.motion_based φ u ψ a.both.cover a.both.inputs l), a.charge φ u paid,
    fun _ => rfl, eq, fun τ => ?_⟩
  apply (C₀).match_of_spec (C₁) τ (z ∘ Sum.inl) _ eq
  funext x
  cases x <;> rfl

end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire.Placed
