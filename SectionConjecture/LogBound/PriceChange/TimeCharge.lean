import SectionConjecture.LogBound.PriceChange.PointSlope
import SectionConjecture.LogBound.PriceChange.IssuedRoles

/-!
# The moving charge on the corrected time axis

Trchoice 42–60 and Proof-Displacement §§3–4. On the corrected arc
the designated prime may be left out of the time charge on each wire.
On the remaining variables use the full moving majorant.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice

noncomputable section

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Filter
open Presentation CAT Circuit VolumeComparison HodgeBounds Puiseux Arith
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Construction BoundaryCosts Schanuel.ThermalPrice
open LeafGates MovingGates
open scoped Grid Alphabet Classical BigOperators

local instance timeChargeSky : InterpolationSystem := recovery.sky

variable {K : Type} [Field K] [NumberField K]

open PriceChange OperandCosts
open CompositeHeights (Airy)

open RoleSlots

namespace Wire

variable {L : TensorBand} {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
    {p : Wire L ℓ σ} {k D H c t M : ℝ} {m n₀ C₀ : ℕ}
    (e : p.Issued k D H c t M m n₀ C₀)

/-- A reserved slot that is neither of the two retained coordinates
belongs to the actual zero set of the common-field gate fare. -/
theorem Issued.zeroSlot {x : p.A} (hs : x ≠ p.axis true) (hc : x ≠ p.axis false)
    {b : Option Nat.Primes} (hx : x ∈ e.T b) : x ∈ p.zeroSlots b := by
  have hn : ¬ ∃ j, j ∉ p.s.moved ∧ p.s.ι j = x := by
    rintro ⟨j, hj, rfl⟩
    rcases e.kept j hj with rfl | rfl
    · exact hc p.cusp.symm
    · exact hs p.sample.symm
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
  · rwa [← p.cusp]
  · intro v hv
    simp only [e.after, Subst.after, dite_eq_right hn, hv, ite_eq_left hx]

variable {Δ : Type} {a : (Option Δ ⊕ Bool ⊕ Δ) → ℕ+}
    {d : (Option Δ ⊕ Bool ⊕ Δ) → ℝ} {θ : (Option Δ ⊕ Bool ⊕ Δ) → Circle}
    (u : p.OnAxes (wireAxes.right (Option Δ)) a d θ)

/-- The preimage of time is passive, so it can use the zero in the
prescribed local budget. -/
theorem Issued.time_zeroSlot {x : p.A} (ht : u.index x = .inl none)
    {b : Option Nat.Primes} (hx : x ∈ e.T b) : x ∈ p.zeroSlots b := by
  refine e.zeroSlot ?_ ?_ hx
  · intro h
    rw [h, u.active] at ht
    cases ht
  · intro h
    rw [h, u.active] at ht
    cases ht

end Wire

namespace Paired

variable [OriginalSpaceLaws] {k η J α t : ℝ} {w : Regime}
    {U : Ultrafilter ℕ} {τ : ℕ → ℕ} {T : ∀ i, Thermal (VolumeComparison.tick (τ i))}
    {a : ThermalSamples.Sample k U τ T} [a.c.fuel.Policy]
    [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
    {I : a.c.fuel.SynchronizedShift a.c.fuel.A}
    {B : Type} [Fintype B] {ι : B → Type} [∀ j, Finite (ι j)]
    {G : ℝ} {M : ℕ} (p : Paired a ι I w η J α t G M)


/-- A global budget is always valid on a single coordinate. -/
theorem onVariable_of_all {Y : Type} (q : p.moving.Chart Y) (y : Y) (A : Airy qbar)
    (h : ∀ j (v : Emb qbar), (p.moving.r j).v.s v ≤ A v) : p.OnVariable q y A :=
  fun j _ _ v _ => h j v

variable {Δ : Type} {q : Orders} {D : Depths} {s : ℝ} {θ : Arc Δ → Circle}
    (u : p.moving.ArcRoles q D s θ)

/-- Use the smaller bound on the time variable, with the designated
prime removed. The zero sets can differ at the other places. -/
theorem time_of_issued {D₀ H c t₀ M₀ : ℝ} {m n₀ C₀ : ℕ}
    (ev : ∀ j, (p.moving.r j).Issued k D₀ H c t₀ M₀ m n₀ C₀)
    (b : Nat.Primes) (hz : ∀ j, (u j).index.symm (.inl none) ∈ (ev j).T (some b))
    (A : Airy qbar)
    (h : ∀ j (v : Emb qbar), v.base ≠ some b → (p.moving.r j).v.s v ≤ A v) :
    p.OnVariable (p.moving.arcChart q D s θ u) time A := by
  intro j x hx v hv
  apply h j v
  intro hb
  apply hv
  rw [Moving.arcChart_wire, ← arcWire_time] at hx
  have ht := arcWire.injective hx
  rw [hb]
  apply (ev j).time_zeroSlot (u j) ht
  simpa only [← ht, Equiv.symm_apply_apply] using hz j

end Paired

end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice
